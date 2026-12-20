//! Reading `import LIBRARY refer NAME [as LOCAL], ...` through a project's lock file.
//!
//! The libraries come from [`allium_pkg::load`]: the versions `allium.lock` selected, read from
//! the cache and checked against their content hashes. A spec may import only from a library its
//! project's manifest uses directly, and a library only from one its own manifest uses; a name
//! declared in a library the spec does not import is an error, not a silent reach into whatever
//! happens to be loaded. A local name (`as`) is replaced by the library's own name before
//! composition, so the ledger shows the library's names.

use allium_elab::compose::LibraryFile;
use allium_pkg::{Loaded, LoadedLibrary};
use allium_surface::ast::{DeployMember, ExprKind, Import, Item, Member, Span, Spec};
use std::collections::{BTreeMap, HashMap};

thread_local! {
    /// Structural matching of plain data types is off (decided 2026-12-19, C9: provisional and
    /// reversible; `--nominal-data-types` turns it off).
    static NOMINAL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Every place a structural match was relied on, in this thread's last resolution.
    static MATCHES: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Run `f` with structural matching of plain data types off: every type is its library's own, as
/// before 2026-12-19.
pub fn with_nominal_data_types<R>(f: impl FnOnce() -> R) -> R {
    let before = NOMINAL.with(|c| c.replace(true));
    let out = f();
    NOMINAL.with(|c| c.set(before));
    out
}

/// The structural matches the last resolution in this thread relied on, each saying what would
/// break with the switch off. Taking them empties the list.
pub fn take_structural_matches() -> Vec<String> {
    MATCHES.with(|m| std::mem::take(&mut *m.borrow_mut()))
}

/// A type declared in `spec` as plain data (a sum of cases with fields, or a record), printed:
/// two libraries' declarations match structurally when these texts are equal.
fn plain_data(spec: &Spec, name: &str) -> Option<String> {
    spec.items.iter().find_map(|i| match i {
        Item::Member(m @ Member::Type(t)) if t.name.text == name && t.definition.is_some() => Some(allium_surface::printer::member(m)),
        _ => None,
    })
}

/// A plain sum type's cases, each printed with its fields (`refused(n : Natural)`), in order.
fn cases(spec: &Spec, name: &str) -> Option<Vec<String>> {
    spec.items.iter().find_map(|i| match i {
        Item::Member(Member::Type(t)) if t.name.text == name && t.params.is_empty() => match &t.definition {
            Some(allium_surface::ast::TypeDef::Sum(alts)) => Some(
                alts.iter()
                    .map(|a| {
                        let one = Member::Type(allium_surface::ast::TypeDecl { definition: Some(allium_surface::ast::TypeDef::Sum(vec![a.clone()])), ..t.clone() });
                        allium_surface::printer::member(&one)
                    })
                    .collect(),
            ),
            _ => None,
        },
        _ => None,
    })
}

/// Whether every case of `fewer` is a case of `more`, field for field, and `more` has others.
fn fits_inside(fewer: &[String], more: &[String]) -> bool {
    fewer.len() < more.len() && fewer.iter().all(|c| more.contains(c))
}

/// Resolve the spec's imports and return the library files they reach (transitively), each read
/// and checked. Local names in `spec` are replaced by the libraries' own names.
pub fn resolve(spec: &mut Spec, loaded: Option<&Loaded>) -> Result<Vec<LibraryFile>, Vec<String>> {
    let first = imports_of(spec).into_iter().next();
    let Some(first) = first else { return Ok(Vec::new()) };
    let Some(loaded) = loaded else {
        return Err(vec![format!(
            "{}: this spec imports from `{}`, but no project was found: imports are read through the allium.project and allium.lock \
             of the spec's directory or one above it (or `--project DIR`)",
            at(first.library.span),
            first.library.text
        )]);
    };
    MATCHES.with(|m| m.borrow_mut().clear());
    let mut r = Resolver { loaded, specs: BTreeMap::new(), errors: Vec::new() };
    r.unit(spec, Unit::Spec { direct: &loaded.direct });
    let mut done: Vec<String> = Vec::new();
    loop {
        let next = r.specs.keys().find(|k| !done.contains(k)).cloned();
        let Some(name) = next else { break };
        done.push(name.clone());
        let lib = loaded.get(&name).expect("only locked libraries are read");
        let mut s = r.specs.get(&name).cloned().flatten();
        if let Some(s) = s.as_mut() {
            r.unit(s, Unit::Library(lib));
        }
        r.specs.insert(name, s);
    }
    if !r.errors.is_empty() {
        return Err(r.errors);
    }
    Ok(r
        .specs
        .into_iter()
        .filter_map(|(name, s)| {
            let lib = loaded.get(&name)?;
            Some(LibraryFile { path: format!("{name}.allium (library {name}, version {})", lib.version), spec: s? })
        })
        .collect())
}

fn imports_of(spec: &Spec) -> Vec<Import> {
    spec.items
        .iter()
        .filter_map(|i| match i {
            Item::Import(x) if !x.is_core() => Some(x.clone()),
            _ => None,
        })
        .collect()
}

fn at(span: Span) -> String {
    format!("{}:{}", span.line, span.column)
}

/// What is being resolved: the spec itself, or one of its libraries.
enum Unit<'a> {
    Spec { direct: &'a [String] },
    Library(&'a LoadedLibrary),
}

impl Unit<'_> {
    /// Where a message points: `3:1` in the spec, or the library file.
    fn place(&self, span: Span) -> String {
        match self {
            Unit::Spec { .. } => at(span),
            Unit::Library(l) => format!("in library `{}` version {} ({}:{})", l.name, l.version, l.file.display(), at(span)),
        }
    }
}

struct Resolver<'a> {
    loaded: &'a Loaded,
    /// Every library reached, read (or `None` when it does not read: already reported).
    specs: BTreeMap<String, Option<Spec>>,
    errors: Vec<String>,
}

/// The components and contracts a file declares itself: what a deployment, a header or
/// `satisfies` names, and so what must be imported where it is used.
fn declared(spec: &Spec) -> Vec<String> {
    spec.items
        .iter()
        .filter_map(|i| match i {
            Item::Component(c) => Some(c.name.text.clone()),
            _ => None,
        })
        .collect()
}

/// Every top-level name a file declares itself, which an import may take: its components and
/// contracts, and the declarations of the world outside any component (types with their
/// constructors, dimensions, entities, givens and definitions; `import network refer Site`,
/// `import lease refer Grant, grant`; 2026-12-13).
fn exports(spec: &Spec) -> Vec<String> {
    let mut out = Vec::new();
    for i in &spec.items {
        match i {
            Item::Component(c) => out.push(c.name.text.clone()),
            Item::Member(Member::Type(t)) => {
                out.push(t.name.text.clone());
                if let Some(allium_surface::ast::TypeDef::Sum(alts)) = &t.definition {
                    out.extend(alts.iter().map(|a| a.name.text.clone()));
                }
            }
            Item::Member(Member::Dimension(d)) => out.push(d.name.text.clone()),
            Item::Member(Member::Entity(e)) => out.push(e.name.text.clone()),
            Item::Member(Member::Given(g)) => out.push(g.name.text.clone()),
            Item::Member(Member::Definition(d)) => out.push(d.name.text.clone()),
            _ => {}
        }
    }
    out
}

impl Resolver<'_> {
    /// The library's file, read once.
    fn library(&mut self, lib: &LoadedLibrary) -> Option<Spec> {
        if let Some(s) = self.specs.get(&lib.name) {
            return s.clone();
        }
        let s = match allium_surface::parse(&lib.text) {
            Ok(s) => Some(s),
            Err(es) => {
                self.errors.push(format!(
                    "library `{}` version {} ({}) does not read: {}",
                    lib.name,
                    lib.version,
                    lib.file.display(),
                    es.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("; ")
                ));
                None
            }
        };
        self.specs.insert(lib.name.clone(), s.clone());
        s
    }

    /// The library in the lock that declares `name`, if any (for the "not imported" message).
    fn declaring(&self, name: &str) -> Option<String> {
        self.loaded.libraries.iter().find_map(|l| {
            let s = allium_surface::parse(&l.text).ok()?;
            declared(&s).iter().any(|d| d == name).then(|| l.name.clone())
        })
    }

    fn unit(&mut self, spec: &mut Spec, unit: Unit) {
        if let Unit::Library(lib) = &unit {
            self.library_line(spec, lib);
        }
        let own = exports(spec);
        // local name → (library, the library's name for it, where it was imported)
        let mut bound: HashMap<String, (String, String, Span)> = HashMap::new();
        // Names of imports already reported as errors: not reported again where they are used.
        let mut reported: Vec<String> = Vec::new();
        // A name a structural match makes the same as one already imported: (library, name), its
        // second import dropped, so the file sees one name.
        let mut merged: Vec<(String, String)> = Vec::new();
        for imp in imports_of(spec) {
            let from = imp.library.text.clone();
            let place = unit.place(imp.library.span);
            let allowed = match &unit {
                Unit::Spec { direct } => direct.contains(&from),
                Unit::Library(l) => l.uses.contains(&from),
            };
            if !allowed {
                reported.extend(imp.names.iter().map(|r| r.local_name().text.clone()));
                self.errors.push(match (&unit, self.loaded.get(&from)) {
                    (Unit::Spec { .. }, Some(_)) => format!(
                        "{place}: `{from}` is locked only because another library uses it; add it to allium.project \
                         (`allium-pkg add {from}`, then `allium-pkg lock`) to import from it"
                    ),
                    (Unit::Spec { .. }, None) => format!(
                        "{place}: this project does not use the library `{from}`: add it (`allium-pkg add {from}`, then `allium-pkg lock`)"
                    ),
                    (Unit::Library(l), _) => {
                        format!("{place}: library `{}` imports from `{from}`, which its allium.library does not use", l.name)
                    }
                });
                continue;
            }
            let Some(lib) = self.loaded.get(&from) else {
                reported.extend(imp.names.iter().map(|r| r.local_name().text.clone()));
                self.errors.push(format!("{place}: `{from}` is not in allium.lock; run `allium-pkg lock`"));
                continue;
            };
            let Some(lspec) = self.library(lib) else {
                reported.extend(imp.names.iter().map(|r| r.local_name().text.clone()));
                continue;
            };
            let exports = exports(&lspec);
            for r in &imp.names {
                let name = &r.name.text;
                let local = r.local_name();
                let place = unit.place(r.name.span);
                if !exports.contains(name) {
                    reported.push(local.text.clone());
                    self.errors.push(format!(
                        "{place}: library `{from}` (version {}) has no `{name}`; it declares {}",
                        lib.version,
                        exports.iter().map(|e| format!("`{e}`")).collect::<Vec<_>>().join(", ")
                    ));
                    continue;
                }
                if let Some((other, other_name, span)) = bound.get(&local.text) {
                    // The same plain data type from two libraries (decided 2026-12-19, C9,
                    // provisional and reversible): one type, when the cases and fields are the
                    // same. Recorded, so turning the switch off lists exactly what would break.
                    let same = !NOMINAL.with(|c| c.get())
                        && other_name == name
                        && local.text == *name
                        && match (self.specs.get(other).cloned().flatten(), plain_data(&lspec, name)) {
                            (Some(o), Some(mine)) => plain_data(&o, name).is_some_and(|theirs| theirs == mine),
                            _ => false,
                        };
                    // A type with fewer cases fits inside one with more (C9): the two are the
                    // type with more, so a receiver written for fewer must handle the rest
                    // (its coverage is checked against the larger type).
                    let wider = (!same && !NOMINAL.with(|c| c.get()) && other_name == name && local.text == *name)
                        .then(|| match (self.specs.get(other).cloned().flatten(), cases(&lspec, name)) {
                            (Some(o), Some(mine)) => cases(&o, name).and_then(|theirs| {
                                if fits_inside(&theirs, &mine) {
                                    Some((from.clone(), other.clone(), mine.iter().filter(|c| !theirs.contains(c)).cloned().collect::<Vec<_>>()))
                                } else if fits_inside(&mine, &theirs) {
                                    Some((other.clone(), from.clone(), theirs.iter().filter(|c| !mine.contains(c)).cloned().collect::<Vec<_>>()))
                                } else {
                                    None
                                }
                            }),
                            _ => None,
                        })
                        .flatten();
                    if let Some((kept, dropped, extra)) = wider {
                        let extra = extra.iter().map(|c| format!("`{}`", c.trim_start_matches(&format!("type {name} = ")))).collect::<Vec<_>>().join(", ");
                        MATCHES.with(|m| {
                            m.borrow_mut().push(format!(
                                "{}: `{name}` from `{dropped}` fits inside `{name}` from `{kept}`, which also has {extra}: read as `{kept}`'s type (structural matching, decided 2026-12-19, C9, provisional; with `--nominal-data-types` this is the error \"`{name}` is imported twice\")",
                                unit.place(local.span)
                            ))
                        });
                        merged.push((dropped.clone(), name.clone()));
                        if kept == from {
                            bound.insert(local.text.clone(), (from.clone(), name.clone(), local.span));
                        }
                        continue;
                    }
                    if same {
                        MATCHES.with(|m| {
                            m.borrow_mut().push(format!(
                                "{}: `{name}` from `{other}` and from `{from}` read as one type: the same plain data, case for case and field for field (structural matching, decided 2026-12-19, C9, provisional; with `--nominal-data-types` this is the error \"`{name}` is imported twice\")",
                                unit.place(local.span)
                            ))
                        });
                        merged.push((from.clone(), name.clone()));
                        continue;
                    }
                    self.errors.push(format!(
                        "{}: `{}` is imported twice: from `{other}` at {} and from `{from}` here; give one a local name with `as`",
                        unit.place(local.span),
                        local.text,
                        at(*span)
                    ));
                    continue;
                }
                if own.contains(&local.text) {
                    self.errors.push(format!(
                        "{}: `{}` is imported from `{from}` and also declared here; give the import a local name with `as`",
                        unit.place(local.span),
                        local.text
                    ));
                    continue;
                }
                bound.insert(local.text.clone(), (from.clone(), name.clone(), local.span));
            }
        }
        if !merged.is_empty() {
            for item in spec.items.iter_mut() {
                if let Item::Import(imp) = item {
                    let lib = imp.library.text.clone();
                    imp.names.retain(|r| !merged.contains(&(lib.clone(), r.name.text.clone())));
                }
            }
        }
        // Every name a declaration or the deployment uses must be the file's own or imported, and
        // a local name becomes the library's name.
        let mut refs: Vec<(String, Span)> = Vec::new();
        for_each_reference(spec, &mut |name, span| {
            if let Some((_, canonical, _)) = bound.get(name.as_str()) {
                *name = canonical.clone();
            } else if !own.contains(name) && !reported.contains(name) {
                refs.push((name.clone(), span));
            }
        });
        for (name, span) in refs {
            if let Some(lib) = self.declaring(&name) {
                self.errors.push(format!(
                    "{}: `{name}` is declared in library `{lib}`, which is not imported here: add `import {lib} refer [{name}]`",
                    unit.place(span)
                ));
            }
        }
    }

    /// A library's file must say `library NAME`, without a version; the lock's version is filled in.
    fn library_line(&mut self, spec: &mut Spec, lib: &LoadedLibrary) {
        let line = spec.items.iter_mut().find_map(|i| match i {
            Item::Library(l) => Some(l),
            _ => None,
        });
        let file = lib.file.display();
        match line {
            None => self.errors.push(format!("library `{}`: {file} must declare which library it belongs to: `library {}`", lib.name, lib.name)),
            Some(l) if l.name.text != lib.name => {
                self.errors.push(format!("library `{}`: {file} says `library {}`", lib.name, l.name.text))
            }
            Some(l) if l.version.is_some() => self.errors.push(format!(
                "library `{}`: {file} writes a version on its `library` line; a library's version lives only in its allium.library",
                lib.name
            )),
            Some(l) => l.version = Some(lib.version),
        }
    }
}

/// Every place a file names a component or contract: `satisfies X`, `requires b : X`, a header
/// parameter's type (`source : DurableLog`), `extends X`, the head of a deployment's alternative
/// (`Kafka-3-7-1(...)`) and of every call inside it (`PaymentIntake(source: Kafka-3-7-1(...))`),
/// `reopen X`.
fn for_each_reference(spec: &mut Spec, f: &mut dyn FnMut(&mut String, Span)) {
    for item in &mut spec.items {
        match item {
            Item::Component(c) => {
                for s in &mut c.satisfies {
                    f(&mut s.name.text, s.name.span);
                }
                for p in c.params.iter_mut().flatten() {
                    if let Some(t) = &mut p.ty {
                        if !t.name.text.contains('.') {
                            f(&mut t.name.text, t.name.span);
                        }
                    }
                }
                for e in &mut c.extends {
                    f(&mut e.text, e.span);
                }
                for m in &mut c.members {
                    if let Member::Requires(r) = m {
                        if !r.contract.name.text.contains('.') {
                            f(&mut r.contract.name.text, r.contract.name.span);
                        }
                    }
                }
            }
            Item::Deploy(d) => {
                for m in &mut d.members {
                    let DeployMember::Binding(b) = m else { continue };
                    for alt in &mut b.alternatives {
                        call_heads(alt, f);
                    }
                }
            }
            Item::Reopen(r) => f(&mut r.provider.text, r.provider.span),
            _ => {}
        }
    }
}

/// The head of a deployment's value and of every call and alternative inside it.
fn call_heads(e: &mut allium_surface::ast::Expr, f: &mut dyn FnMut(&mut String, Span)) {
    let span = e.span;
    match &mut e.kind {
        ExprKind::Name(n) => f(n, span),
        ExprKind::Apply { function, args } => {
            if let ExprKind::Name(n) = &mut function.kind {
                f(n, span);
            }
            for a in args {
                call_heads(&mut a.value, f);
            }
        }
        ExprKind::Choice(alts) => {
            for a in alts {
                call_heads(a, f);
            }
        }
        _ => {}
    }
}
