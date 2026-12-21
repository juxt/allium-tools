//! Semantic analysis pass over the parsed AST.
//!
//! The parser produces a syntactic AST and catches structural errors.
//! This module walks the AST to find semantic issues: undefined
//! references, unused bindings, state-machine gaps, and migration
//! hints.

use std::collections::{HashMap, HashSet};

use crate::ast::*;
use crate::diagnostic::{Diagnostic, Finding};
use crate::lexer::SourceMap;
use crate::relationship::{entity_collection_names, relationship_type, type_name, Cardinality, RelationshipType};
use crate::Span;

/// Run structural checks on a parsed module (`allium check`).
/// Returns line-level diagnostics only.
pub fn analyze(module: &Module, source: &str) -> Vec<Diagnostic> {
    let empty = HashSet::new();
    analyze_with_external_refs(module, source, &empty)
}

/// Run structural checks, accounting for cross-module references.
///
/// `external_refs` contains declaration names from this module that are
/// referenced by other modules via qualified names (e.g. `core/InputEvent`).
/// These names are excluded from unused-declaration warnings.
pub fn analyze_with_external_refs(
    module: &Module,
    source: &str,
    external_refs: &HashSet<String>,
) -> Vec<Diagnostic> {
    run_checks(Ctx::new(module, external_refs, None, None, None), source)
}

/// Names declared, and triggers provided or emitted, by more than one of a
/// file's imported modules. Computed by multi-file checking; an unqualified
/// reference to one of these names cannot be attributed to a single import
/// (issue #15). Each entry maps the ambiguous name to the sorted `use`
/// aliases it could resolve to — one alias per distinct target file, so two
/// aliases for the same file are not ambiguous.
#[derive(Debug, Default)]
pub struct AmbiguousImports {
    /// Declaration name → aliases of the (≥2) modules declaring it.
    pub names: HashMap<String, Vec<String>>,
    /// Trigger name → aliases of the (≥2) modules providing or emitting it.
    pub triggers: HashMap<String, Vec<String>>,
}

/// Contributions an importing module makes, by qualified reference, to an
/// imported module's entities and triggers. Analysis runs per file, so an
/// imported module never sees the importers that drive its entities. These
/// contributions are aggregated across every importer in the check set and fed
/// back into the imported module's analysis, so a modular spec is analysed as
/// the equivalent merged single file would be. Empty in single-file mode and
/// whenever no `use` edge links the modules — crediting requires a real import
/// edge, never arbitrary co-supply.
#[derive(Debug, Default, Clone)]
pub struct ReverseContributions {
    /// Trigger names an importer provides via `provides: alias/Trigger(...)`.
    /// Makes the imported module's rules that listen for them reachable (#63).
    pub provided_triggers: HashSet<String>,
    /// Trigger names an importer's rules emit via `ensures: alias/Trigger(...)`.
    /// Makes the imported module's rules that listen for them reachable, as a
    /// local emission would (#109).
    pub emitted_triggers: HashSet<String>,
    /// Imported entity name → status values an importer assigns, whether via
    /// `alias/Entity.created(status: X)` (#62) or as the target of a witnessed
    /// transition (#64).
    pub assigned_statuses: HashMap<String, HashSet<String>>,
    /// Imported entity name → transition edges `(from, to)` an importer
    /// witnesses by guarding on `from` and assigning `to` on a binding typed to
    /// that entity by the imported module's surface `provides:` (#64).
    pub witnessed_transitions: HashMap<String, HashSet<(String, String)>>,
    /// Field names of imported entities that an importer references via a
    /// qualified access (`alias/Entity.field`). Such a field is used even though
    /// its only reference lives in another module, so the imported module must
    /// not report it as unused.
    pub referenced_fields: HashSet<String>,
}

impl ReverseContributions {
    /// True when there is nothing to contribute.
    pub fn is_empty(&self) -> bool {
        self.provided_triggers.is_empty()
            && self.emitted_triggers.is_empty()
            && self.assigned_statuses.is_empty()
            && self.witnessed_transitions.is_empty()
            && self.referenced_fields.is_empty()
    }

    /// Fold another importer's contributions into this aggregate.
    pub fn merge(&mut self, other: ReverseContributions) {
        self.provided_triggers.extend(other.provided_triggers);
        self.emitted_triggers.extend(other.emitted_triggers);
        for (entity, statuses) in other.assigned_statuses {
            self.assigned_statuses.entry(entity).or_default().extend(statuses);
        }
        for (entity, edges) in other.witnessed_transitions {
            self.witnessed_transitions.entry(entity).or_default().extend(edges);
        }
        self.referenced_fields.extend(other.referenced_fields);
    }
}

/// Run structural checks with full cross-module context.
///
/// `external_refs` — declaration names referenced by other modules (suppresses
/// unused warnings). `resolved_use_paths` — use path strings that resolved to
/// files in the check set (enables unresolved-path warnings).
/// `imported_triggers` — per `use` alias, the trigger names the aliased module
/// provides or emits; aliases whose targets are outside the check set are
/// absent (enables cross-spec trigger reachability).
/// `ambiguous_imports` — names and triggers more than one imported module
/// could resolve (enables ambiguous-reference warnings).
/// `reverse` — contributions importers make back to this module's entities and
/// triggers (enables cross-module status, provides and transition crediting).
#[allow(clippy::too_many_arguments)] // each argument is a distinct cross-module map
pub fn analyze_with_cross_module(
    module: &Module,
    source: &str,
    external_refs: &HashSet<String>,
    resolved_use_paths: &HashSet<String>,
    imported_triggers: &HashMap<String, HashSet<String>>,
    imported_entity_fields: &HashMap<String, HashMap<String, HashSet<String>>>,
    ambiguous_imports: &AmbiguousImports,
    reverse: &ReverseContributions,
    imported_referenced_triggers: &HashMap<String, HashSet<String>>,
    missing_use_paths: &HashSet<String>,
) -> Vec<Diagnostic> {
    let mut ctx = Ctx::new(
        module,
        external_refs,
        Some(resolved_use_paths),
        Some(imported_triggers),
        Some(ambiguous_imports),
    );
    ctx.imported_entity_fields = Some(imported_entity_fields);
    ctx.reverse_contributions = Some(reverse);
    ctx.imported_referenced_triggers = Some(imported_referenced_triggers);
    ctx.missing_use_paths = Some(missing_use_paths);
    run_checks(ctx, source)
}

fn run_checks(mut ctx: Ctx<'_>, source: &str) -> Vec<Diagnostic> {
    ctx.check_related_surface_references();
    ctx.check_discriminator_variants();
    ctx.check_surface_binding_usage();
    ctx.check_status_state_machine();
    ctx.check_external_entity_source_hints();
    ctx.check_type_references();
    ctx.check_unreachable_triggers();
    ctx.check_unused_fields();
    ctx.check_unused_entities();
    ctx.check_unused_definitions();
    ctx.check_unresolved_use_paths();
    ctx.check_ambiguous_imported_names();
    ctx.check_deferred_location_hints(source);
    ctx.check_rule_invalid_triggers();
    ctx.check_rule_undefined_bindings();
    ctx.check_duplicate_let_bindings();
    ctx.check_config_undefined_references();
    ctx.check_list_literal_homogeneity();
    ctx.check_undefined_import_aliases();
    ctx.check_default_field_schemas();
    ctx.check_created_field_names();
    ctx.check_field_navigation();
    ctx.check_relationship_types();
    ctx.check_plural_collections();

    let mut diagnostics = apply_suppressions(ctx.diagnostics, source);
    // Deterministic ordering: the analysis passes iterate `HashMap`s, whose
    // iteration order the Rust std library randomises per process. Sort by
    // source position, then code, then message so identical input yields
    // identical output on every run (#71).
    diagnostics.sort_by(|a, b| {
        (a.span.start, a.span.end, a.code.unwrap_or(""), a.message.as_str()).cmp(&(
            b.span.start,
            b.span.end,
            b.code.unwrap_or(""),
            b.message.as_str(),
        ))
    });
    diagnostics
}

/// Run structural checks plus process-level analysis (`allium analyse`).
/// Returns diagnostics and typed findings with evidence.
pub fn analyse(module: &Module, source: &str) -> crate::diagnostic::AnalyseResult {
    let empty = HashSet::new();
    analyse_with_external_refs(module, source, &empty)
}

/// Run structural checks plus process-level analysis, accounting for
/// cross-module references.
pub fn analyse_with_external_refs(
    module: &Module,
    source: &str,
    external_refs: &HashSet<String>,
) -> crate::diagnostic::AnalyseResult {
    let diagnostics = analyze_with_external_refs(module, source, external_refs);
    let findings = find_process_issues(module, None, None, None);
    crate::diagnostic::AnalyseResult {
        diagnostics,
        findings,
    }
}

/// Run structural checks plus process-level analysis with full cross-module
/// context.
#[allow(clippy::too_many_arguments)] // each argument is a distinct cross-module map
pub fn analyse_with_cross_module(
    module: &Module,
    source: &str,
    external_refs: &HashSet<String>,
    resolved_use_paths: &HashSet<String>,
    imported_triggers: &HashMap<String, HashSet<String>>,
    imported_entity_fields: &HashMap<String, HashMap<String, HashSet<String>>>,
    ambiguous_imports: &AmbiguousImports,
    reverse: &ReverseContributions,
    imported_referenced_triggers: &HashMap<String, HashSet<String>>,
    imported_entity_statuses: &HashMap<String, HashSet<String>>,
    missing_use_paths: &HashSet<String>,
) -> crate::diagnostic::AnalyseResult {
    let diagnostics = analyze_with_cross_module(
        module,
        source,
        external_refs,
        resolved_use_paths,
        imported_triggers,
        imported_entity_fields,
        ambiguous_imports,
        reverse,
        imported_referenced_triggers,
        missing_use_paths,
    );
    let findings = find_process_issues(
        module,
        Some(imported_triggers),
        Some(reverse),
        Some(imported_entity_statuses),
    );
    crate::diagnostic::AnalyseResult {
        diagnostics,
        findings,
    }
}

/// Shared entity data collected once and used by all finding methods.
struct EntityInfo<'a> {
    /// entity name → (status values set, status value idents)
    status_values: HashMap<&'a str, (HashSet<&'a str>, Vec<&'a Ident>)>,
    /// entity name → (field name → referenced entity type name)
    field_types: HashMap<&'a str, HashMap<&'a str, &'a str>>,
    /// entity name → transition edge list [(from, to)]
    graph_edges: HashMap<&'a str, Vec<(&'a str, &'a str)>>,
    /// entity name → terminal state set
    terminals: HashMap<&'a str, HashSet<&'a str>>,
}

impl<'a> EntityInfo<'a> {
    fn from_module(module: &'a Module) -> Self {
        let mut status_values: HashMap<&str, (HashSet<&str>, Vec<&Ident>)> = HashMap::new();
        let mut field_types: HashMap<&str, HashMap<&str, &str>> = HashMap::new();
        let mut graph_edges: HashMap<&str, Vec<(&str, &str)>> = HashMap::new();
        let mut terminals: HashMap<&str, HashSet<&str>> = HashMap::new();

        let entities = module.declarations.iter().filter_map(|d| match d {
            Decl::Block(b) if b.kind == BlockKind::Entity => Some(b),
            _ => None,
        });
        for entity in entities {
            let name = match &entity.name {
                Some(n) => n.name.as_str(),
                None => continue,
            };
            for item in &entity.items {
                match &item.kind {
                    BlockItemKind::Assignment { name: f, value } if f.name == "status" => {
                        let mut idents = Vec::new();
                        collect_pipe_idents(value, &mut idents);
                        if idents.len() >= 2
                            && !idents.iter().any(|id| starts_uppercase(&id.name))
                        {
                            let set: HashSet<&str> =
                                idents.iter().map(|id| id.name.as_str()).collect();
                            status_values.insert(name, (set, idents));
                        }
                    }
                    BlockItemKind::Assignment { name: f, value } => {
                        if let Some(t) = extract_field_entity_type(value) {
                            field_types.entry(name).or_default().insert(f.name.as_str(), t);
                        }
                    }
                    BlockItemKind::TransitionsBlock(graph) => {
                        let edges: Vec<(&str, &str)> = graph
                            .edges
                            .iter()
                            .map(|e| (e.from.name.as_str(), e.to.name.as_str()))
                            .collect();
                        graph_edges.insert(name, edges);
                        let terms: HashSet<&str> =
                            graph.terminal.iter().map(|t| t.name.as_str()).collect();
                        if !terms.is_empty() {
                            terminals.insert(name, terms);
                        }
                    }
                    _ => {}
                }
            }
        }

        Self { status_values, field_types, graph_edges, terminals }
    }

    /// Status values as a simple entity → set map (without idents).
    fn status_by_entity(&self) -> HashMap<&'a str, HashSet<&'a str>> {
        self.status_values
            .iter()
            .map(|(k, (set, _))| (*k, set.clone()))
            .collect()
    }
}

/// Compute process-level findings: data flow, reachability, conflicts, invariants.
fn find_process_issues(
    module: &Module,
    imported_triggers: Option<&HashMap<String, HashSet<String>>>,
    reverse: Option<&ReverseContributions>,
    imported_statuses: Option<&HashMap<String, HashSet<String>>>,
) -> Vec<crate::diagnostic::Finding> {
    let empty = HashSet::new();
    let no_statuses = HashMap::new();
    let mut ctx = Ctx::new(module, &empty, None, imported_triggers, None);
    ctx.reverse_contributions = reverse;
    let info = EntityInfo::from_module(module);
    ctx.collect_process_findings(&info);
    ctx.collect_conflict_findings(&info, imported_statuses.unwrap_or(&no_statuses));
    ctx.collect_invariant_findings(&info);
    let mut findings = std::mem::take(&mut ctx.findings);
    // Deterministic ordering (#71): findings carry no source span, so order by
    // type, then summary, then the full serialised object as a total tiebreak.
    findings.sort_by_cached_key(|f| {
        (
            f["type"].as_str().unwrap_or("").to_string(),
            f["summary"].as_str().unwrap_or("").to_string(),
            f.to_string(),
        )
    });
    findings
}

// ---------------------------------------------------------------------------
// Suppression: -- allium-ignore <code>[, <code>...]
// ---------------------------------------------------------------------------

fn apply_suppressions(diagnostics: Vec<Diagnostic>, source: &str) -> Vec<Diagnostic> {
    if diagnostics.is_empty() {
        return diagnostics;
    }
    let sm = SourceMap::new(source);
    let directives = collect_suppression_directives(source, &sm);
    if directives.is_empty() {
        return diagnostics;
    }
    diagnostics
        .into_iter()
        .filter(|d| {
            let (line, _) = sm.line_col(d.span.start);
            let line = line as i64;
            let active = directives
                .get(&(line as u32))
                .or_else(|| directives.get(&((line - 1).max(0) as u32)));
            match (active, d.code) {
                (Some(codes), Some(code)) => !(codes.contains("all") || codes.contains(&code)),
                (Some(codes), None) => !codes.contains("all"),
                _ => true,
            }
        })
        .collect()
}

fn collect_suppression_directives<'a>(source: &'a str, sm: &SourceMap) -> HashMap<u32, HashSet<&'a str>> {
    let mut directives = HashMap::new();
    let pattern = regex_lite::Regex::new(r"(?m)^[^\S\n]*--\s*allium-ignore\s+([A-Za-z0-9._,\- \t]+)$").unwrap();
    for m in pattern.find_iter(source) {
        let text = m.as_str();
        let (line, _) = sm.line_col(m.start());
        // Extract the codes portion after "allium-ignore "
        if let Some(idx) = text.find("allium-ignore") {
            let offset = m.start() + idx + "allium-ignore".len();
            let source_after = &source[offset..m.end()];
            let codes: HashSet<&'a str> = source_after
                .split(',')
                .map(|c| c.trim())
                .filter(|c| !c.is_empty())
                .collect();
            directives.insert(line, codes);
        }
    }
    directives
}

// ---------------------------------------------------------------------------
// Analysis context
// ---------------------------------------------------------------------------

struct Ctx<'a> {
    module: &'a Module,
    external_refs: &'a HashSet<String>,
    /// `None` = single-file mode (skip unresolved-path check).
    /// `Some(set)` = multi-file mode; `set` contains use path strings that
    /// resolved to files in the check set.
    resolved_use_paths: Option<&'a HashSet<String>>,
    /// `None` = single-file mode (qualified trigger reachability unknowable).
    /// `Some(map)` = multi-file mode; per `use` alias, the trigger names the
    /// aliased module provides or emits. Aliases whose targets fall outside
    /// the check set are absent from the map.
    imported_triggers: Option<&'a HashMap<String, HashSet<String>>>,
    /// `None` = single-file mode (import ambiguity unknowable).
    /// `Some(map)` = multi-file mode; names and triggers that more than one
    /// imported module could resolve.
    ambiguous_imports: Option<&'a AmbiguousImports>,
    /// Multi-file mode only: per `use` alias, the imported module's entity/value
    /// type → declared field names. Lets a qualified `default alias/Type` literal
    /// be validated against the imported schema. Aliases whose targets fall
    /// outside the check set are absent. `None` in single-file mode.
    imported_entity_fields: Option<&'a HashMap<String, HashMap<String, HashSet<String>>>>,
    /// Multi-file mode only: per `use` alias, every trigger name the aliased
    /// module references (provides, emits or listens for). Lets a qualified
    /// `provides: alias/Trigger` entry be validated against the imported module.
    /// Aliases whose targets fall outside the check set are absent. `None` in
    /// single-file mode.
    imported_referenced_triggers: Option<&'a HashMap<String, HashSet<String>>>,
    /// Multi-file mode only: contributions importers make back to this module's
    /// entities and triggers. `None` in single-file mode (and effectively empty
    /// when no importer references this module).
    reverse_contributions: Option<&'a ReverseContributions>,
    /// Multi-file mode only: `use` path strings that resolve neither to a file
    /// in the check set nor to a file on disk — a broken import, as opposed to
    /// an out-of-set one. References through an alias bound to such a path are
    /// diagnosed rather than left unknowable. `None` in single-file mode and
    /// for callers without filesystem access (they behave as before).
    missing_use_paths: Option<&'a HashSet<String>>,
    diagnostics: Vec<Diagnostic>,
    findings: Vec<crate::diagnostic::Finding>,
}

impl<'a> Ctx<'a> {
    fn new(
        module: &'a Module,
        external_refs: &'a HashSet<String>,
        resolved_use_paths: Option<&'a HashSet<String>>,
        imported_triggers: Option<&'a HashMap<String, HashSet<String>>>,
        ambiguous_imports: Option<&'a AmbiguousImports>,
    ) -> Self {
        Self {
            module,
            external_refs,
            resolved_use_paths,
            imported_triggers,
            ambiguous_imports,
            imported_entity_fields: None,
            imported_referenced_triggers: None,
            reverse_contributions: None,
            missing_use_paths: None,
            diagnostics: Vec::new(),
            findings: Vec::new(),
        }
    }

    fn blocks(&self, kind: BlockKind) -> impl Iterator<Item = &'a BlockDecl> {
        self.module.declarations.iter().filter_map(move |d| match d {
            Decl::Block(b) if b.kind == kind => Some(b),
            _ => None,
        })
    }

    fn variants(&self) -> impl Iterator<Item = &'a VariantDecl> {
        self.module
            .declarations
            .iter()
            .filter_map(|d| match d {
                Decl::Variant(v) => Some(v),
                _ => None,
            })
    }

    fn has_use_imports(&self) -> bool {
        self.module
            .declarations
            .iter()
            .any(|d| matches!(d, Decl::Use(_)))
    }

    fn push(&mut self, d: Diagnostic) {
        self.diagnostics.push(d);
    }

    fn push_finding(&mut self, finding: Finding) {
        self.findings.push(finding);
    }

    /// All declared type names (entities, values, enums, actors, variants, externals)
    /// plus built-in types.
    fn declared_type_names(&self) -> HashSet<&'a str> {
        let mut names = HashSet::new();
        for d in &self.module.declarations {
            match d {
                Decl::Block(b) => {
                    if matches!(
                        b.kind,
                        BlockKind::Entity
                            | BlockKind::ExternalEntity
                            | BlockKind::Value
                            | BlockKind::Enum
                            | BlockKind::Actor
                    ) {
                        if let Some(n) = &b.name {
                            names.insert(n.name.as_str());
                        }
                    }
                }
                Decl::Variant(v) => {
                    names.insert(v.name.name.as_str());
                }
                _ => {}
            }
        }
        // Built-in types
        for t in &[
            "String", "Integer", "Decimal", "Boolean", "Timestamp", "Duration",
            "List", "Set", "Map", "Any", "Void",
        ] {
            names.insert(t);
        }
        // Use aliases
        for d in &self.module.declarations {
            if let Decl::Use(u) = d {
                if let Some(alias) = &u.alias {
                    names.insert(alias.name.as_str());
                }
            }
        }
        names
    }

    /// Collect all field names accessed via member access across the module.
    fn collect_all_accessed_field_names(&self) -> HashSet<&'a str> {
        let mut names = HashSet::new();
        for d in &self.module.declarations {
            match d {
                Decl::Block(b) => {
                    for item in &b.items {
                        collect_accessed_fields_from_item(&item.kind, &mut names);
                    }
                    // Within an entity, a derived field may reference a sibling
                    // field by bare name (`is_positive: count > 0`), which is a
                    // use of that field (#59). Credit bare identifiers only where
                    // they name one of this entity's own declared fields, so a
                    // like-named binding elsewhere can't mask a genuine unused.
                    if matches!(b.kind, BlockKind::Entity | BlockKind::ExternalEntity) {
                        let field_names: HashSet<&str> = b
                            .items
                            .iter()
                            .filter_map(|it| match &it.kind {
                                BlockItemKind::Assignment { name, .. }
                                | BlockItemKind::FieldWithWhen { name, .. } => {
                                    Some(name.name.as_str())
                                }
                                _ => None,
                            })
                            .collect();
                        let mut idents = HashSet::new();
                        for item in &b.items {
                            collect_idents_from_item(&item.kind, &mut idents);
                        }
                        names.extend(idents.intersection(&field_names).copied());
                    }
                }
                Decl::Invariant(inv) => {
                    collect_accessed_fields_from_expr(&inv.body, &mut names);
                }
                _ => {}
            }
        }
        names
    }
}

// ---------------------------------------------------------------------------
// 1. Related surface references
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    fn check_related_surface_references(&mut self) {
        let surface_names: HashSet<&str> = self
            .blocks(BlockKind::Surface)
            .filter_map(|b| b.name.as_ref().map(|n| n.name.as_str()))
            .collect();

        for surface in self.blocks(BlockKind::Surface) {
            let surface_name = match &surface.name {
                Some(n) => &n.name,
                None => continue,
            };

            for item in &surface.items {
                let BlockItemKind::Clause { keyword, value } = &item.kind else {
                    continue;
                };
                if keyword != "related" {
                    continue;
                }

                let refs = extract_related_surface_names(value);
                for ident in refs {
                    if !surface_names.contains(ident.name.as_str()) {
                        self.push(
                            Diagnostic::error(
                                ident.span,
                                format!(
                                    "Surface '{surface_name}' references unknown related surface '{}'.",
                                    ident.name
                                ),
                            )
                            .with_code("allium.surface.relatedUndefined"),
                        );
                    }
                }
            }
        }
    }
}

fn extract_related_surface_names(expr: &Expr) -> Vec<&Ident> {
    match expr {
        Expr::Ident(id) => vec![id],
        Expr::Call { function, .. } => extract_leading_ident(function).into_iter().collect(),
        Expr::WhenGuard { action, .. } => extract_related_surface_names(action),
        Expr::Block { items, .. } => items
            .iter()
            .flat_map(extract_related_surface_names)
            .collect(),
        _ => vec![],
    }
}

fn extract_leading_ident(expr: &Expr) -> Option<&Ident> {
    match expr {
        Expr::Ident(id) => Some(id),
        Expr::MemberAccess { object, .. } => extract_leading_ident(object),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// 2. Discriminator / variant checks
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    fn check_discriminator_variants(&mut self) {
        let mut variants_by_base: HashMap<&str, HashSet<&str>> = HashMap::new();
        for v in self.variants() {
            let base_name = expr_as_ident(&v.base).or_else(|| {
                // Parser may represent `variant X : Base { ... }` as JoinLookup
                if let Expr::JoinLookup { entity, .. } = &v.base {
                    expr_as_ident(entity)
                } else {
                    None
                }
            });
            if let Some(base_name) = base_name {
                variants_by_base
                    .entry(base_name)
                    .or_default()
                    .insert(&v.name.name);
            }
        }

        for entity in self.blocks(BlockKind::Entity) {
            let entity_name = match &entity.name {
                Some(n) => &n.name,
                None => continue,
            };

            for item in &entity.items {
                let BlockItemKind::Assignment { name: field_name, value } = &item.kind else {
                    continue;
                };

                let mut pipe_idents = Vec::new();
                collect_pipe_idents(value, &mut pipe_idents);
                if pipe_idents.len() < 2 {
                    continue;
                }

                let has_capitalised = pipe_idents.iter().any(|id| starts_uppercase(&id.name));
                if !has_capitalised {
                    continue;
                }

                let all_capitalised = pipe_idents.iter().all(|id| starts_uppercase(&id.name));
                if !all_capitalised {
                    self.push(
                        Diagnostic::error(
                            value.span(),
                            format!(
                                "Entity '{entity_name}' discriminator '{}' must use only capitalised variant names.",
                                field_name.name
                            ),
                        )
                        .with_code("allium.sum.invalidDiscriminator"),
                    );
                    continue;
                }

                let declared = variants_by_base
                    .get(entity_name.as_str())
                    .cloned()
                    .unwrap_or_default();

                let missing: Vec<&&Ident> = pipe_idents
                    .iter()
                    .filter(|id| !declared.contains(id.name.as_str()))
                    .collect();

                if missing.len() == pipe_idents.len() && declared.is_empty() {
                    self.push(
                        Diagnostic::error(
                            value.span(),
                            format!(
                                "Entity '{entity_name}' field '{}' uses capitalised pipe values with no variant declarations. \
                                 In v3, capitalised values are variant references requiring 'variant X : {entity_name}' \
                                 declarations. Use lowercase values for a plain enum.",
                                field_name.name
                            ),
                        )
                        .with_code("allium.sum.v1InlineEnum"),
                    );
                } else {
                    for id in missing {
                        self.push(
                            Diagnostic::error(
                                id.span,
                                format!(
                                    "Entity '{entity_name}' discriminator references '{}' without matching \
                                     'variant {} : {entity_name}'.",
                                    id.name, id.name
                                ),
                            )
                            .with_code("allium.sum.discriminatorUnknownVariant"),
                        );
                    }
                }
            }
        }
    }
}

fn starts_uppercase(s: &str) -> bool {
    s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
}

fn collect_pipe_idents<'a>(expr: &'a Expr, out: &mut Vec<&'a Ident>) {
    match expr {
        Expr::Ident(id) => out.push(id),
        Expr::Pipe { left, right, .. } => {
            collect_pipe_idents(left, out);
            collect_pipe_idents(right, out);
        }
        _ => {}
    }
}

fn expr_as_ident(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Ident(id) => Some(&id.name),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// 3. Unused surface bindings (skip _ discard binding)
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    fn check_surface_binding_usage(&mut self) {
        for surface in self.blocks(BlockKind::Surface) {
            let surface_name = match &surface.name {
                Some(n) => &n.name,
                None => continue,
            };

            // Only check facing bindings for unused if surface has provides
            let has_provides = surface
                .items
                .iter()
                .any(|i| matches!(&i.kind, BlockItemKind::Clause { keyword, .. } if keyword == "provides"));

            let mut bindings: Vec<(&str, Span, bool)> = Vec::new(); // name, span, is_facing
            for item in &surface.items {
                let BlockItemKind::Clause { keyword, value } = &item.kind else {
                    continue;
                };
                if keyword != "facing" && keyword != "context" {
                    continue;
                }
                if let Expr::Binding { name, .. } = value {
                    bindings.push((&name.name, name.span, keyword == "facing"));
                }
            }

            for (name, span, is_facing) in &bindings {
                if *name == "_" {
                    continue;
                }
                // Facing bindings are only meaningful in surfaces with provides
                if *is_facing && !has_provides {
                    continue;
                }
                let used = surface.items.iter().any(|item| {
                    let BlockItemKind::Clause { keyword, value } = &item.kind else {
                        return item_contains_ident(&item.kind, name);
                    };
                    if keyword == "facing" || keyword == "context" {
                        if let Expr::Binding {
                            name: binding_name, ..
                        } = value
                        {
                            if binding_name.name == *name {
                                return false;
                            }
                        }
                    }
                    expr_contains_ident(value, name)
                });

                if !used {
                    self.push(
                        Diagnostic::warning(
                            *span,
                            format!(
                                "Surface '{surface_name}' binding '{name}' is not used in the surface body.",
                            ),
                        )
                        .with_code("allium.surface.unusedBinding"),
                    );
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 4. Status state machine (unreachable / noExit)
// ---------------------------------------------------------------------------

/// Visit every `keyword: value` clause in a rule body, descending into the
/// bodies of `if`/`else` and `for` blocks so that clauses nested in a
/// conditional or iterated branch are seen, not just top-level ones (#58).
fn for_each_rule_clause<'a>(items: &'a [BlockItem], f: &mut impl FnMut(&'a str, &'a Expr)) {
    for item in items {
        match &item.kind {
            BlockItemKind::Clause { keyword, value } => f(keyword, value),
            BlockItemKind::IfBlock { branches, else_items } => {
                for b in branches {
                    for_each_rule_clause(&b.items, f);
                }
                if let Some(else_items) = else_items {
                    for_each_rule_clause(else_items, f);
                }
            }
            BlockItemKind::ForBlock { items, .. } => {
                for_each_rule_clause(items, f);
            }
            _ => {}
        }
    }
}

impl Ctx<'_> {
    fn check_status_state_machine(&mut self) {
        let mut status_by_entity: HashMap<&str, (Vec<&Ident>, HashSet<&str>)> = HashMap::new();
        let mut terminal_by_entity: HashMap<&str, HashSet<&str>> = HashMap::new();
        let mut has_transitions: HashSet<&str> = HashSet::new();
        let mut declared_edges: HashMap<&str, HashSet<(&str, &str)>> = HashMap::new();
        // The edges of a graph on `status`, the field whose transitions rules
        // are tracked for, kept with their spans to anchor unwitnessed edges.
        let mut status_graph_edges: HashMap<&str, &[TransitionEdge]> = HashMap::new();
        let mut field_entity_types: HashMap<&str, HashMap<&str, &str>> = HashMap::new();
        for entity in self.blocks(BlockKind::Entity) {
            let entity_name = match &entity.name {
                Some(n) => n.name.as_str(),
                None => continue,
            };
            for item in &entity.items {
                match &item.kind {
                    BlockItemKind::Assignment { name, value } if name.name == "status" => {
                        let mut idents = Vec::new();
                        collect_pipe_idents(value, &mut idents);
                        if idents.len() < 2 {
                            continue;
                        }
                        if idents.iter().any(|id| starts_uppercase(&id.name)) {
                            continue;
                        }
                        let set: HashSet<&str> =
                            idents.iter().map(|id| id.name.as_str()).collect();
                        status_by_entity.insert(entity_name, (idents, set));
                    }
                    BlockItemKind::Assignment { name, value } => {
                        // Collect field → entity type mappings for nested access
                        if let Some(type_name) = extract_field_entity_type(value) {
                            field_entity_types
                                .entry(entity_name)
                                .or_default()
                                .insert(name.name.as_str(), type_name);
                        }
                    }
                    BlockItemKind::TransitionsBlock(graph) => {
                        has_transitions.insert(entity_name);
                        let terminals: HashSet<&str> =
                            graph.terminal.iter().map(|t| t.name.as_str()).collect();
                        if !terminals.is_empty() {
                            terminal_by_entity.insert(entity_name, terminals);
                        }
                        let edges: HashSet<(&str, &str)> = graph
                            .edges
                            .iter()
                            .map(|e| (e.from.name.as_str(), e.to.name.as_str()))
                            .collect();
                        declared_edges.insert(entity_name, edges);
                        if graph.field.name == "status" {
                            status_graph_edges.insert(entity_name, &graph.edges);
                        }
                    }
                    _ => {}
                }
            }
        }
        // Prune field_entity_types to only include fields whose type has a status enum
        for fields in field_entity_types.values_mut() {
            fields.retain(|_, type_name| status_by_entity.contains_key(type_name));
        }

        if status_by_entity.is_empty() {
            return;
        }

        // Command name → positional parameter entity types, from surface
        // `provides:` declarations like `Cancel(admin, sub: Subscription)`.
        // Rule `when:` parameters are positional-only, so this is the only
        // place a binding's entity type is declared explicitly.
        let mut command_param_types: HashMap<&str, Vec<Option<&str>>> = HashMap::new();
        for surface in self.blocks(BlockKind::Surface) {
            for item in &surface.items {
                let BlockItemKind::Clause { keyword, value } = &item.kind else {
                    continue;
                };
                if keyword == "provides" {
                    collect_command_param_types(value, &status_by_entity, &mut command_param_types);
                }
            }
        }

        let mut assigned_by_entity: HashMap<&str, HashSet<&str>> = HashMap::new();
        // Targets a rule assigns with no known start state: such a rule can
        // move the entity from any state, so it witnesses every edge into them.
        let mut unguarded_targets: HashMap<&str, HashSet<&str>> = HashMap::new();
        let mut transitions_by_entity: HashMap<&str, HashMap<&str, HashSet<&str>>> =
            HashMap::new();
        let mut created_issues: Vec<Diagnostic> = Vec::new();
        let mut undefined_value_issues: Vec<Diagnostic> = Vec::new();

        for rule in self.blocks(BlockKind::Rule) {
            let mut binding_types = collect_rule_binding_types(rule, &status_by_entity);
            augment_binding_types_from_commands(rule, &command_param_types, &mut binding_types);
            let mut requires_by_binding: HashMap<&str, HashSet<&str>> = HashMap::new();

            for_each_rule_clause(&rule.items, &mut |keyword, value| {
                if keyword != "requires" {
                    return;
                }
                visit_status_comparisons(
                    value,
                    &binding_types,
                    &status_by_entity,
                    &field_entity_types,
                    &mut |binding, status| {
                        requires_by_binding
                            .entry(binding)
                            .or_default()
                            .insert(status);
                    },
                );
            });

            // A `becomes`/`transitions_to` trigger fires with the entity already
            // in its target state, so that state is the start state of the
            // transition the rule then performs — exactly the start state a
            // `requires` guard would establish (#70).
            for_each_rule_clause(&rule.items, &mut |keyword, value| {
                if keyword != "when" {
                    return;
                }
                if let Some((binding, entity, source)) = local_transition_trigger_source(value) {
                    if status_by_entity
                        .get(entity)
                        .is_some_and(|(_, values)| values.contains(source))
                    {
                        requires_by_binding.entry(binding).or_default().insert(source);
                    }
                }
            });

            for_each_rule_clause(&rule.items, &mut |keyword, value| {
                if keyword != "ensures" {
                    return;
                }
                visit_status_assignments(
                    value,
                    &binding_types,
                    &status_by_entity,
                    &field_entity_types,
                    &mut |binding, target, entity, target_span| {
                        if status_by_entity
                            .get(entity)
                            .is_some_and(|(_, values)| !values.contains(target))
                        {
                            undefined_value_issues.push(
                                Diagnostic::error(
                                    target_span,
                                    format!(
                                        "Status value '{target}' is not declared in {entity}.status enum.",
                                    ),
                                )
                                .with_code("allium.status.undefinedValue"),
                            );
                        }
                        assigned_by_entity
                            .entry(entity)
                            .or_default()
                            .insert(target);

                        match requires_by_binding.get(binding) {
                            Some(sources) if !sources.is_empty() => {
                                let entity_transitions =
                                    transitions_by_entity.entry(entity).or_default();
                                for source in sources {
                                    entity_transitions
                                        .entry(source)
                                        .or_default()
                                        .insert(target);
                                }
                            }
                            _ => {
                                unguarded_targets.entry(entity).or_default().insert(target);
                            }
                        }
                    },
                );
                visit_created_calls(
                    value,
                    &status_by_entity,
                    &has_transitions,
                    &mut |entity, status| {
                        assigned_by_entity
                            .entry(entity)
                            .or_default()
                            .insert(status);
                    },
                    &mut created_issues,
                );
            });
        }

        // Fold in contributions from importers: an importer's qualified
        // creation, or a transition it witnesses on a binding typed to one of
        // this module's entities. Filtered to declared status values so an
        // external write to an unknown value can't distort the analysis.
        if let Some(rev) = self.reverse_contributions {
            for (entity, statuses) in &rev.assigned_statuses {
                if let Some((key, (_, values))) = status_by_entity.get_key_value(entity.as_str()) {
                    let set = assigned_by_entity.entry(*key).or_default();
                    for s in statuses {
                        if values.contains(s.as_str()) {
                            set.insert(s.as_str());
                        }
                    }
                }
            }
            for (entity, edges) in &rev.witnessed_transitions {
                if let Some((key, (_, values))) = status_by_entity.get_key_value(entity.as_str()) {
                    for (from, to) in edges {
                        if values.contains(from.as_str()) && values.contains(to.as_str()) {
                            transitions_by_entity
                                .entry(*key)
                                .or_default()
                                .entry(from.as_str())
                                .or_default()
                                .insert(to.as_str());
                            assigned_by_entity.entry(*key).or_default().insert(to.as_str());
                        }
                    }
                }
            }
        }

        for (entity_name, (idents, values)) in &status_by_entity {
            let assigned = assigned_by_entity.get(entity_name);
            let transitions = transitions_by_entity.get(entity_name);

            if let Some(assigned) = assigned {
                if assigned.iter().any(|v| !values.contains(v)) {
                    continue;
                }
            }

            let assigned_set = assigned.cloned().unwrap_or_default();
            let transition_map = transitions.cloned().unwrap_or_default();

            for id in idents {
                if !assigned_set.contains(id.name.as_str()) {
                    self.push(
                        Diagnostic::warning(
                            id.span,
                            format!(
                                "Status '{}' in entity '{entity_name}' is never assigned by any rule ensures clause.",
                                id.name
                            ),
                        )
                        .with_code("allium.status.unreachableValue"),
                    );
                }

                let is_terminal = terminal_by_entity
                    .get(entity_name)
                    .map_or_else(
                        || is_likely_terminal(&id.name),
                        |terminals| terminals.contains(id.name.as_str()),
                    );
                if is_terminal {
                    continue;
                }
                let exits = transition_map.get(id.name.as_str());
                if exits.is_some_and(|e| !e.is_empty()) {
                    continue;
                }
                self.push(
                    Diagnostic::warning(
                        id.span,
                        format!(
                            "Status '{}' in entity '{entity_name}' has no observed transition to a different status.",
                            id.name
                        ),
                    )
                    .with_code("allium.status.noExit"),
                );
            }
        }

        // Rule 7c: every declared edge must be witnessed by a rule that can
        // produce it (#105). Skipped for an entity that some rule assigns a
        // non-literal status, since that rule could produce any edge.
        let mut entities: Vec<&&str> = status_graph_edges.keys().collect();
        entities.sort();
        for entity_name in entities {
            let Some((_, values)) = status_by_entity.get(*entity_name) else {
                continue;
            };
            if assigned_by_entity
                .get(*entity_name)
                .is_some_and(|a| a.iter().any(|v| !values.contains(v)))
            {
                continue;
            }
            let produced = transitions_by_entity.get(*entity_name);
            let unguarded = unguarded_targets.get(*entity_name);
            for edge in status_graph_edges[*entity_name] {
                let (from, to) = (edge.from.name.as_str(), edge.to.name.as_str());
                let witnessed = produced
                    .and_then(|m| m.get(from))
                    .is_some_and(|targets| targets.contains(to))
                    || unguarded.is_some_and(|t| t.contains(to));
                if !witnessed {
                    self.push(
                        Diagnostic::warning(
                            edge.span,
                            format!(
                                "Declared transition '{from}' → '{to}' on entity '{entity_name}' is not produced by any rule.",
                            ),
                        )
                        .with_code("allium.status.unwitnessedTransition"),
                    );
                }
            }
        }

        // Check rule-produced transitions against declared graph edges
        for (entity_name, transition_map) in &transitions_by_entity {
            if let Some(edges) = declared_edges.get(entity_name) {
                if let Some((idents, _)) = status_by_entity.get(entity_name) {
                    for (from, targets) in transition_map {
                        for to in targets {
                            if from != to && !edges.contains(&(*from, *to)) {
                                // Find the span for the source status in the declaration
                                let span = idents
                                    .iter()
                                    .find(|id| id.name == *from)
                                    .map(|id| id.span)
                                    .unwrap_or(idents[0].span);
                                self.push(
                                    Diagnostic::warning(
                                        span,
                                        format!(
                                            "Rule produces transition '{from}' → '{to}' on entity '{entity_name}', but this edge is not in the declared transition graph.",
                                        ),
                                    )
                                    .with_code("allium.status.undeclaredTransition"),
                                );
                            }
                        }
                    }
                }
            }
        }

        for issue in created_issues.into_iter().chain(undefined_value_issues) {
            self.push(issue);
        }
    }
}

// ---------------------------------------------------------------------------
// Finding-producing methods (parallel to the check_* methods above)
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    fn collect_process_findings(&mut self, info: &EntityInfo<'_>) {
        let status_values = &info.status_values;
        let field_types = &info.field_types;
        let graph_edges = &info.graph_edges;
        let terminals = &info.terminals;

        if status_values.is_empty() {
            return;
        }

        // 2. Collect triggers provided by surfaces (and surface names)
        let mut surface_triggers: HashSet<&str> = HashSet::new();
        let mut surface_names: Vec<String> = Vec::new();
        for surface in self.blocks(BlockKind::Surface) {
            if let Some(n) = &surface.name {
                surface_names.push(n.name.clone());
            }
            for item in &surface.items {
                let BlockItemKind::Clause { keyword, value } = &item.kind else {
                    continue;
                };
                if keyword == "provides" {
                    collect_call_names(value, &mut surface_triggers);
                }
            }
        }
        // Triggers an importer provides by qualified name count as provided
        // here, so a rule listening for them is not reported unreachable (#63).
        if let Some(rev) = self.reverse_contributions {
            for t in &rev.provided_triggers {
                surface_triggers.insert(t.as_str());
            }
        }

        // 3. Collect emitted triggers from rule ensures
        let mut emitted_triggers: HashSet<&str> = HashSet::new();
        for rule in self.blocks(BlockKind::Rule) {
            for item in &rule.items {
                collect_emitted_trigger_from_item(&item.kind, &mut emitted_triggers);
            }
        }
        // Triggers an importer emits by qualified name count as emitted here (#109).
        if let Some(rev) = self.reverse_contributions {
            for t in &rev.emitted_triggers {
                emitted_triggers.insert(t.as_str());
            }
        }

        // 4. Collect per-rule info (with per-rule field assignments for searched evidence)
        let mut assigned_fields: HashSet<String> = HashSet::new();
        // Statuses an importer assigns (by qualified creation or a witnessed
        // transition's target) make the corresponding edges achievable, so a
        // state an importer drives is not reported as a deadlock (#62, #64).
        if let Some(rev) = self.reverse_contributions {
            for (entity, statuses) in &rev.assigned_statuses {
                for s in statuses {
                    assigned_fields.insert(format!("{entity}.status.{s}"));
                }
            }
            for (entity, edges) in &rev.witnessed_transitions {
                for (_from, to) in edges {
                    assigned_fields.insert(format!("{entity}.status.{to}"));
                }
            }
        }

        struct RuleData<'b> {
            name: &'b str,
            trigger_reachable: bool,
            requires_fields: Vec<(String, String, String)>,
            transitions: Vec<(String, String, String)>,
            field_assignments: HashSet<String>,
            entity_bindings: Vec<String>,
        }
        let mut rules: Vec<RuleData> = Vec::new();

        for rule in self.blocks(BlockKind::Rule) {
            let rule_name = match &rule.name {
                Some(n) => n.name.as_str(),
                None => continue,
            };
            let mut trigger_ref: Option<TriggerRef<'_>> = None;
            let mut requires_statuses: HashMap<&str, HashSet<&str>> = HashMap::new();
            let mut requires_fields: Vec<(String, String, String)> = Vec::new();
            let mut ensures_statuses: Vec<(&str, &str)> = Vec::new();
            let mut rule_assigned: HashSet<String> = HashSet::new();

            for item in &rule.items {
                let BlockItemKind::Clause { keyword, value } = &item.kind else {
                    continue;
                };
                if keyword == "when" {
                    let mut refs = extract_trigger_refs(value);
                    if !refs.is_empty() {
                        trigger_ref = Some(refs.remove(0));
                    }
                }
            }

            // Indeterminate reachability (qualified trigger with no
            // cross-module context) counts as reachable: never penalise
            // what we cannot see.
            let trigger_reachable = trigger_ref.as_ref().map_or(true, |t| {
                self.trigger_reachability(t, &surface_triggers, &emitted_triggers)
                    .unwrap_or(true)
            });

            let binding_types = collect_rule_binding_types(rule, &status_values_for_binding(&status_values));

            // Collect entity bindings for unreachable_trigger affected_entities
            let entity_bindings: Vec<String> = binding_types
                .values()
                .map(|v| v.to_string())
                .collect::<HashSet<_>>()
                .into_iter()
                .collect();

            for_each_rule_clause(&rule.items, &mut |keyword, value| {
                if keyword != "requires" {
                    return;
                }
                collect_requires_conditions(
                    value,
                    &binding_types,
                    status_values,
                    &mut |binding, field, val| {
                        if field == "status" {
                            requires_statuses
                                .entry(binding)
                                .or_default()
                                .insert(val);
                        } else {
                            let entity = resolve_binding_entity_from_status(
                                binding, None, &binding_types, &status_values,
                            );
                            if let Some(e) = entity {
                                requires_fields.push((
                                    e.to_string(),
                                    field.to_string(),
                                    val.to_string(),
                                ));
                            }
                        }
                    },
                );
            });

            for_each_rule_clause(&rule.items, &mut |keyword, value| {
                if keyword != "ensures" {
                    return;
                }
                collect_field_assignments(
                    value,
                    &binding_types,
                    &status_values,
                    &field_types,
                    &mut |entity, field, value| {
                        let key = format!("{entity}.{field}");
                        assigned_fields.insert(key.clone());
                        rule_assigned.insert(key);
                        if field == "status" && value != "_variable_" {
                            assigned_fields.insert(format!("{entity}.status.{value}"));
                        }
                    },
                );
                collect_ensures_status(
                    value,
                    &binding_types,
                    &status_values,
                    &field_types,
                    &mut |binding, target| {
                        ensures_statuses.push((binding, target));
                    },
                );
            });

            let mut transitions = Vec::new();
            for (binding, target) in &ensures_statuses {
                let entity = resolve_binding_entity_from_status(
                    binding,
                    Some(target),
                    &binding_types,
                    &status_values,
                );
                if let Some(e) = entity {
                    if let Some(sources) = requires_statuses.get(binding) {
                        for source in sources {
                            transitions.push((
                                e.to_string(),
                                source.to_string(),
                                target.to_string(),
                            ));
                        }
                    }
                }
            }

            rules.push(RuleData {
                name: rule_name,
                trigger_reachable,
                requires_fields,
                transitions,
                field_assignments: rule_assigned,
                entity_bindings,
            });
        }

        // Track .created() status fields as assigned (and per-rule created tracking)
        let mut created_fields: HashSet<String> = HashSet::new();
        for rule in self.blocks(BlockKind::Rule) {
            for_each_rule_clause(&rule.items, &mut |keyword, value| {
                if keyword != "ensures" {
                    return;
                }
                collect_created_field_assignments(value, &status_values, &mut assigned_fields);
                collect_created_field_assignments(value, &status_values, &mut created_fields);
            });
        }

        // Collect surface-provided fields
        let mut surface_provided_fields: HashSet<String> = HashSet::new();
        for surface in self.blocks(BlockKind::Surface) {
            for item in &surface.items {
                let BlockItemKind::Clause { keyword, value } = &item.kind else {
                    continue;
                };
                if keyword == "provides" {
                    collect_surface_provided_fields(value, &status_values, &mut surface_provided_fields);
                }
            }
        }

        // Helper: build searched evidence for a given entity.field
        let build_searched = |entity: &str, field: &str| -> Vec<serde_json::Value> {
            let key = format!("{entity}.{field}");
            let mut searched = Vec::new();

            // Check rule_ensures
            let matching_rule: Option<&RuleData> = rules.iter().find(|r| {
                r.field_assignments.contains(&key)
            });
            if let Some(r) = matching_rule {
                if !r.trigger_reachable {
                    searched.push(serde_json::json!({
                        "kind": "rule_ensures",
                        "found": r.name,
                        "but": "trigger has no providing surface"
                    }));
                } else {
                    searched.push(serde_json::json!({
                        "kind": "rule_ensures",
                        "found": r.name
                    }));
                }
            } else {
                searched.push(serde_json::json!({
                    "kind": "rule_ensures",
                    "found": false
                }));
            }

            // Check surface_provides
            searched.push(serde_json::json!({
                "kind": "surface_provides",
                "found": surface_provided_fields.contains(&key)
            }));

            // Check created_calls
            searched.push(serde_json::json!({
                "kind": "created_calls",
                "found": created_fields.contains(&key)
            }));

            searched
        };

        // Dead transition findings
        for (entity, edges) in graph_edges {
            let _statuses = match status_values.get(entity) {
                Some(v) => v,
                None => continue,
            };

            for (from, to) in edges {
                let witnesses: Vec<&RuleData> = rules
                    .iter()
                    .filter(|r| {
                        r.transitions
                            .iter()
                            .any(|(e, f, t)| e == *entity && f == *from && t == *to)
                    })
                    .collect();

                if witnesses.is_empty() {
                    continue;
                }

                let any_achievable = witnesses.iter().any(|r| {
                    r.requires_fields.iter().all(|(e, f, _v)| {
                        assigned_fields.contains(&format!("{e}.{f}"))
                    })
                });

                if !any_achievable {
                    let witness_names: Vec<String> =
                        witnesses.iter().map(|r| r.name.to_string()).collect();
                    let unsatisfiable: Vec<serde_json::Value> = witnesses
                        .iter()
                        .flat_map(|r| {
                            r.requires_fields.iter().filter(|(e, f, _)| {
                                !assigned_fields.contains(&format!("{e}.{f}"))
                            })
                        })
                        .map(|(e, f, v)| {
                            serde_json::json!({
                                "entity": e,
                                "field": f,
                                "value": v,
                                "searched": build_searched(e, f),
                            })
                        })
                        .collect();

                    self.push_finding(serde_json::json!({
                        "type": "dead_transition",
                        "summary": format!(
                            "Transition '{from}' → '{to}' on entity '{entity}' is declared but unachievable"
                        ),
                        "edge": {"entity": entity, "from": from, "to": to},
                        "witnessing_rules": witness_names,
                        "unsatisfiable_requires": unsatisfiable,
                        "affected_entities": [entity],
                    }));
                }
            }
        }

        // Missing producer findings
        for r in &rules {
            for (entity, field, value) in &r.requires_fields {
                let key = format!("{entity}.{field}");
                if !assigned_fields.contains(&key) {
                    self.push_finding(serde_json::json!({
                        "type": "missing_producer",
                        "summary": format!("Nothing establishes {entity}.{field} = {value}"),
                        "requires": {"rule": r.name, "field": field, "value": value},
                        "searched": build_searched(entity, field),
                        "affected_entities": [entity],
                    }));
                }
            }
        }

        // Deadlock findings
        for (entity, edges) in graph_edges {
            let entity_terminals = match terminals.get(entity) {
                Some(t) => t,
                None => continue,
            };
            let (statuses, _idents) = match status_values.get(entity) {
                Some(v) => v,
                None => continue,
            };

            let achievable_edges: HashSet<(&str, &str)> = edges
                .iter()
                .filter(|(_from, to)| {
                    let producers: Vec<&RuleData> = rules
                        .iter()
                        .filter(|r| {
                            r.transitions
                                .iter()
                                .any(|(e, _f, t)| e == *entity && t == *to)
                        })
                        .collect();
                    if producers.is_empty() {
                        return assigned_fields.contains(&format!("{entity}.status.{to}"));
                    }
                    producers.iter().any(|r| {
                        r.requires_fields.iter().all(|(e, f, _v)| {
                            assigned_fields.contains(&format!("{e}.{f}"))
                        })
                    })
                })
                .copied()
                .collect();

            for status in statuses {
                if entity_terminals.contains(status) {
                    continue;
                }
                let mut visited = HashSet::new();
                let mut queue = vec![*status];
                let mut found_terminal = false;
                while let Some(current) = queue.pop() {
                    if !visited.insert(current) {
                        continue;
                    }
                    if entity_terminals.contains(current) {
                        found_terminal = true;
                        break;
                    }
                    for (from, to) in &achievable_edges {
                        if *from == current {
                            queue.push(to);
                        }
                    }
                }
                if !found_terminal {
                    let has_inbound = achievable_edges
                        .iter()
                        .any(|(_, to)| *to == *status);

                    if has_inbound || statuses.len() <= 6 {
                        // Build outbound edges with per-edge reasons
                        let outbound: Vec<serde_json::Value> = edges
                            .iter()
                            .filter(|(f, _)| *f == *status)
                            .map(|(f, t)| {
                                let witness_rules: Vec<(&str, &[(String, String, String)])> =
                                    rules
                                        .iter()
                                        .filter(|r| {
                                            r.transitions.iter().any(|(e, _ef, et)| {
                                                e == *entity && et == *t
                                            })
                                        })
                                        .map(|r| {
                                            (r.name, r.requires_fields.as_slice())
                                        })
                                        .collect();
                                let reason = edge_blocked_reason(
                                    &witness_rules, &assigned_fields,
                                );
                                serde_json::json!({
                                    "from": f,
                                    "to": t,
                                    "reason": reason,
                                })
                            })
                            .collect();

                        // Detect cycles via DFS through achievable edges
                        let cycle = detect_cycle(*status, &achievable_edges);

                        self.push_finding(serde_json::json!({
                            "type": "deadlock",
                            "summary": format!(
                                "Entity '{entity}' can reach state '{status}' but has no achievable path to any terminal state"
                            ),
                            "state": status,
                            "outbound_edges": outbound,
                            "cycle": cycle,
                            "affected_entities": [entity],
                        }));
                    }
                }
            }
        }

        // Unreachable trigger findings — aggregate per trigger
        let mut unreachable_by_trigger: HashMap<String, Vec<(&str, Vec<String>)>> = HashMap::new();
        for rule in self.blocks(BlockKind::Rule) {
            let rule_name = match &rule.name {
                Some(n) => n.name.as_str(),
                None => continue,
            };
            for item in &rule.items {
                let BlockItemKind::Clause { keyword, value } = &item.kind else {
                    continue;
                };
                if keyword != "when" {
                    continue;
                }
                for tref in extract_trigger_refs(value) {
                    if self.trigger_reachability(&tref, &surface_triggers, &emitted_triggers)
                        == Some(false)
                    {
                        // Find entity bindings for this rule
                        let rule_data = rules.iter().find(|r| r.name == rule_name);
                        let bindings = rule_data
                            .map(|r| r.entity_bindings.clone())
                            .unwrap_or_default();
                        unreachable_by_trigger
                            .entry(tref.display())
                            .or_default()
                            .push((rule_name, bindings));
                    }
                }
            }
        }
        for (trigger, rule_entries) in &unreachable_by_trigger {
            let listening_rules: Vec<&str> = rule_entries.iter().map(|(n, _)| *n).collect();
            let affected_entities: Vec<String> = rule_entries
                .iter()
                .flat_map(|(_, bindings)| bindings.iter().cloned())
                .collect::<HashSet<_>>()
                .into_iter()
                .collect();
            self.push_finding(serde_json::json!({
                "type": "unreachable_trigger",
                "summary": format!(
                    "Trigger '{trigger}' is not provided by any surface"
                ),
                "trigger": trigger,
                "listening_rules": listening_rules,
                "surfaces_checked": surface_names,
                "affected_entities": affected_entities,
            }));
        }
    }

    fn collect_conflict_findings(
        &mut self,
        info: &EntityInfo<'_>,
        imported_statuses: &HashMap<String, HashSet<String>>,
    ) {
        // Conflict attribution resolves a rule's entity from the status values it
        // reads and writes, so an importer rule acting on an imported entity needs
        // that entity's status vocabulary in scope. Merge the imported statuses in
        // for *this* pass only — the lifecycle checks stay local, so imported
        // entities are not re-analysed in the importer. A local declaration wins on
        // a name clash.
        let local = info.status_by_entity();
        let mut status_by_entity: HashMap<&str, HashSet<&str>> = HashMap::new();
        for (k, v) in &local {
            status_by_entity.insert(*k, v.iter().copied().collect());
        }
        for (ent, statuses) in imported_statuses {
            status_by_entity
                .entry(ent.as_str())
                .or_insert_with(|| statuses.iter().map(String::as_str).collect());
        }

        if status_by_entity.is_empty() {
            return;
        }

        struct ConflictRule<'b> {
            name: &'b str,
            trigger_kind: ConflictTriggerKind<'b>,
            requires_statuses: HashMap<String, HashSet<String>>,
            ensures_statuses: HashMap<String, String>,
        }

        let mut conflict_rules: Vec<ConflictRule> = Vec::new();

        for rule in self.blocks(BlockKind::Rule) {
            let rule_name = match &rule.name {
                Some(n) => n.name.as_str(),
                None => continue,
            };
            // Conflict detection resolves entities by name matching against
            // status_by_entity, not through binding types from when clauses.
            let binding_types = collect_rule_binding_types(rule, &HashMap::<&str, ()>::new());

            let mut trigger_kind = ConflictTriggerKind::Unknown;
            let mut requires_statuses: HashMap<String, HashSet<String>> = HashMap::new();
            let mut ensures_statuses: HashMap<String, String> = HashMap::new();

            // Descend into `if`/`else` and `for` bodies so a conditional effect
            // nested in a branch still counts toward conflict detection; a
            // top-level-only walk let a branch-nested `ensures` hide a conflict.
            for_each_rule_clause(&rule.items, &mut |keyword, value| match keyword {
                "when" => {
                    trigger_kind = classify_trigger(value);
                }
                "requires" => {
                    collect_requires_statuses_for_conflict(
                        value,
                        &binding_types,
                        &status_by_entity,
                        &mut requires_statuses,
                    );
                }
                "ensures" => {
                    collect_ensures_statuses_for_conflict(
                        value,
                        &binding_types,
                        &status_by_entity,
                        &mut ensures_statuses,
                    );
                }
                _ => {}
            });

            conflict_rules.push(ConflictRule {
                name: rule_name,
                trigger_kind,
                requires_statuses,
                ensures_statuses,
            });
        }

        // Pairwise comparison
        let mut reported: HashSet<(usize, usize)> = HashSet::new();
        for i in 0..conflict_rules.len() {
            for j in (i + 1)..conflict_rules.len() {
                let a = &conflict_rules[i];
                let b = &conflict_rules[j];

                if matches!(
                    (&a.trigger_kind, &b.trigger_kind),
                    (ConflictTriggerKind::Call(_), ConflictTriggerKind::Call(_))
                ) {
                    continue;
                }

                // Find the overlapping state for the finding
                let mut overlap_state: Option<(&str, &str)> = None;
                let mut compatible = false;
                for (entity, a_statuses) in &a.requires_statuses {
                    if let Some(b_statuses) = b.requires_statuses.get(entity) {
                        let intersection: Vec<&String> =
                            a_statuses.intersection(b_statuses).collect();
                        if !intersection.is_empty() {
                            compatible = true;
                            overlap_state = Some((entity.as_str(), intersection[0].as_str()));
                            break;
                        }
                    }
                }
                if !compatible {
                    continue;
                }

                for (entity, a_target) in &a.ensures_statuses {
                    if let Some(b_target) = b.ensures_statuses.get(entity) {
                        if a_target != b_target && !reported.contains(&(i, j)) {
                            reported.insert((i, j));
                            let state = overlap_state
                                .map(|(_, s)| s.to_string())
                                .unwrap_or_default();
                            let mut values = serde_json::Map::new();
                            values.insert(a.name.to_string(), serde_json::json!(a_target));
                            values.insert(b.name.to_string(), serde_json::json!(b_target));

                            self.push_finding(serde_json::json!({
                                "type": "conflict",
                                "summary": format!(
                                    "Rules '{}' and '{}' can both fire when entity '{entity}' is in state '{state}', setting status to conflicting values",
                                    a.name, b.name,
                                ),
                                "rule_a": a.name,
                                "rule_b": b.name,
                                "field": "status",
                                "state": state,
                                "values": values,
                                "affected_entities": [entity],
                            }));
                        }
                    }
                }
            }
        }
    }

    fn collect_invariant_findings(&mut self, info: &EntityInfo<'_>) {
        let status_by_entity = info.status_by_entity();
        let field_types = &info.field_types;

        struct RuleEffect<'b> {
            name: &'b str,
            status_sets: Vec<(String, String)>,
            field_sets: HashSet<String>,
            requires: Vec<(String, String, String)>,
        }

        let binding_map: HashMap<&str, (HashSet<&str>, Vec<&Ident>)> = status_by_entity
            .iter()
            .map(|(k, v)| (*k, (v.clone(), Vec::new())))
            .collect();
        let binding_map_for_types: HashMap<&str, (Vec<&Ident>, HashSet<&str>)> = status_by_entity
            .iter()
            .map(|(k, v)| (*k, (Vec::new(), v.clone())))
            .collect();
        let mut rule_effects: Vec<RuleEffect> = Vec::new();

        for rule in self.blocks(BlockKind::Rule) {
            let rule_name = match &rule.name {
                Some(n) => n.name.as_str(),
                None => continue,
            };
            let binding_types = collect_rule_binding_types(rule, &binding_map_for_types);
            let mut status_sets = Vec::new();
            let mut field_sets = HashSet::new();
            let mut requires = Vec::new();

            // Descend into `if`/`else` and `for` bodies so branch-nested effects
            // and guards count toward the rule's effect set.
            for_each_rule_clause(&rule.items, &mut |keyword, value| match keyword {
                "ensures" => {
                    collect_rule_effects(
                        value,
                        &binding_types,
                        &status_by_entity,
                        &field_types,
                        &mut status_sets,
                        &mut field_sets,
                    );
                }
                "requires" => {
                    collect_requires_conditions(
                        value,
                        &binding_types,
                        &binding_map,
                        &mut |binding, field, val| {
                            let entity = resolve_binding_entity(
                                binding,
                                None,
                                &binding_types,
                                &binding_map_for_types,
                            );
                            if let Some(e) = entity {
                                requires.push((
                                    e.to_string(),
                                    field.to_string(),
                                    val.to_string(),
                                ));
                            }
                        },
                    );
                }
                _ => {}
            });

            rule_effects.push(RuleEffect {
                name: rule_name,
                status_sets,
                field_sets,
                requires,
            });
        }

        // Check top-level invariants
        for decl in &self.module.declarations {
            let Decl::Invariant(inv) = decl else {
                continue;
            };

            if let Some(pattern) = extract_uniqueness_invariant(&inv.body) {
                let key_entity_type: Option<&str> = status_by_entity
                    .keys()
                    .find_map(|entity_name| {
                        field_types
                            .get(entity_name)
                            .and_then(|fields| fields.get(pattern.key_field).copied())
                    });

                for effect in &rule_effects {
                    for (entity, target) in &effect.status_sets {
                        if target == pattern.prohibited_status {
                            let has_guard = key_entity_type.map_or(false, |ket| {
                                effect.field_sets.iter().any(|f| {
                                    f.starts_with(&format!("{ket}."))
                                }) || effect.requires.iter().any(|(e, _f, _v)| {
                                    e == ket
                                })
                            });

                            if !has_guard {
                                let needed = format!(
                                    "Rule should set {}.status to prevent concurrent {} states",
                                    key_entity_type.unwrap_or("related entity"),
                                    pattern.prohibited_status,
                                );
                                self.push_finding(serde_json::json!({
                                    "type": "invariant_risk",
                                    "summary": format!(
                                        "Rule '{}' could violate invariant '{}'",
                                        effect.name, inv.name.name,
                                    ),
                                    "rule": effect.name,
                                    "invariant": inv.name.name,
                                    "mechanism": format!(
                                        "Sets {entity}.status to '{target}' without preventing concurrent instances"
                                    ),
                                    "guard_analysis": {
                                        "has_guard": false,
                                        "needed": needed,
                                    },
                                    "affected_entities": [entity],
                                }));
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Compute a human-readable reason why a graph edge is blocked.
///
/// `witness_rules` contains `(rule_name, requires_fields)` for each rule
/// that witnesses the transition to `to` on `entity`.
fn edge_blocked_reason(
    witness_rules: &[(&str, &[(String, String, String)])],
    assigned_fields: &HashSet<String>,
) -> String {
    if witness_rules.is_empty() {
        return "no witnessing rule".to_string();
    }

    for (name, requires_fields) in witness_rules {
        for (e, f, v) in *requires_fields {
            if !assigned_fields.contains(&format!("{e}.{f}")) {
                return format!(
                    "rule {name} requires {e}.{f} = {v}, never established",
                );
            }
        }
    }

    "no achievable witnessing rule".to_string()
}

/// Detect a cycle in the achievable-edge graph starting from `start`.
/// Returns the cycle as a list of states, or `None` if no cycle exists.
fn detect_cycle<'a>(
    start: &'a str,
    edges: &HashSet<(&'a str, &'a str)>,
) -> Option<Vec<&'a str>> {
    // DFS with back-edge detection
    let mut stack: Vec<(&str, Vec<&str>)> = vec![(start, vec![start])];
    let mut visited: HashSet<&str> = HashSet::new();

    while let Some((current, path)) = stack.pop() {
        if !visited.insert(current) {
            continue;
        }
        for (from, to) in edges {
            if *from != current {
                continue;
            }
            if let Some(pos) = path.iter().position(|s| *s == *to) {
                // Found a back-edge — extract the cycle
                let mut cycle: Vec<&str> = path[pos..].to_vec();
                cycle.push(to);
                return Some(cycle);
            }
            let mut next_path = path.clone();
            next_path.push(to);
            // Re-insert current so it can be visited on this new path
            visited.remove(to);
            stack.push((to, next_path));
        }
    }
    None
}

/// Collect fields that surfaces provide via trigger call bindings.
fn collect_surface_provided_fields(
    expr: &Expr,
    status_values: &HashMap<&str, (HashSet<&str>, Vec<&Ident>)>,
    out: &mut HashSet<String>,
) {
    match expr {
        Expr::Call { function, args, .. } => {
            if let Expr::Ident(fn_name) = function.as_ref() {
                // Surface provides a trigger like TriggerName(entity) — the entity
                // bindings' fields are "provided" by this surface
                for arg in args {
                    if let CallArg::Positional(Expr::Ident(binding)) = arg {
                        // Check if this binding matches a known entity
                        if status_values.contains_key(binding.name.as_str()) {
                            // Mark all fields of this entity as surface-provided
                            out.insert(format!("{}.status", binding.name));
                        }
                    }
                    if let CallArg::Named(named) = arg {
                        if let Expr::Ident(val) = &named.value {
                            if status_values.contains_key(val.name.as_str()) {
                                out.insert(format!("{}.{}", val.name, named.name.name));
                            }
                        }
                    }
                }
                // Also just note that this trigger name is surface-provided
                let _ = fn_name;
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_surface_provided_fields(item, status_values, out);
            }
        }
        Expr::WhenGuard { action, .. } => {
            collect_surface_provided_fields(action, status_values, out);
        }
        Expr::Conditional { branches, else_body, .. } => {
            for b in branches {
                collect_surface_provided_fields(&b.body, status_values, out);
            }
            if let Some(body) = else_body {
                collect_surface_provided_fields(body, status_values, out);
            }
        }
        _ => {}
    }
}

/// Extract status assignments and field assignments from a rule's ensures clause.
fn collect_rule_effects(
    expr: &Expr,
    binding_types: &HashMap<&str, &str>,
    status_by_entity: &HashMap<&str, HashSet<&str>>,
    field_types: &HashMap<&str, HashMap<&str, &str>>,
    status_sets: &mut Vec<(String, String)>,
    field_sets: &mut HashSet<String>,
) {
    match expr {
        Expr::Comparison {
            left,
            op: ComparisonOp::Eq,
            right,
            ..
        } => {
            if let Some(target) = expr_as_ident(right) {
                if let Some((binding, field)) = expr_as_member_access(left) {
                    let entity = resolve_binding_entity(
                        binding,
                        if field == "status" { Some(target) } else { None },
                        binding_types,
                        &status_by_entity
                            .iter()
                            .map(|(k, v)| (*k, (Vec::new(), v.clone())))
                            .collect(),
                    );
                    if let Some(e) = entity {
                        if field == "status" {
                            status_sets.push((e.to_string(), target.to_string()));
                        }
                        field_sets.insert(format!("{e}.{field}"));
                    }
                }
                // Nested: binding.field.subfield = value
                if let Some((root, mid, field)) = expr_as_nested_member_access(left) {
                    let root_entity = resolve_binding_entity(
                        root,
                        None,
                        binding_types,
                        &status_by_entity
                            .iter()
                            .map(|(k, v)| (*k, (Vec::new(), v.clone())))
                            .collect(),
                    );
                    if let Some(re) = root_entity {
                        if let Some(nested) =
                            field_types.get(re).and_then(|f| f.get(mid).copied())
                        {
                            if field == "status" {
                                status_sets.push((nested.to_string(), target.to_string()));
                            }
                            field_sets.insert(format!("{nested}.{field}"));
                        }
                    }
                }
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_rule_effects(
                    item, binding_types, status_by_entity, field_types, status_sets, field_sets,
                );
            }
        }
        Expr::Conditional {
            branches,
            else_body,
            ..
        } => {
            for branch in branches {
                collect_rule_effects(
                    &branch.body, binding_types, status_by_entity, field_types, status_sets,
                    field_sets,
                );
            }
            if let Some(body) = else_body {
                collect_rule_effects(
                    body, binding_types, status_by_entity, field_types, status_sets, field_sets,
                );
            }
        }
        _ => {}
    }
}

/// A uniqueness invariant pattern:
/// `for a in X: for b in X: a != b and a.key = b.key implies not (a.status = V and b.status = V)`
struct UniquenessPattern<'a> {
    prohibited_status: &'a str,
    key_field: &'a str,
}

/// Try to extract a uniqueness invariant pattern from an invariant body.
fn extract_uniqueness_invariant<'a>(expr: &'a Expr) -> Option<UniquenessPattern<'a>> {
    // Match: for a in X: for b in X: ... implies not (... and ...)
    let Expr::For { body, .. } = expr else {
        return None;
    };
    let Expr::For { body: inner_body, .. } = body.as_ref() else {
        return None;
    };

    // The inner body should be an implies expression
    let Expr::LogicalOp {
        op: LogicalOp::Implies,
        left: premise,
        right: conclusion,
        ..
    } = inner_body.as_ref()
    else {
        return None;
    };

    // The conclusion should be `not (a.status = V and b.status = V)`
    let Expr::Not { operand, .. } = conclusion.as_ref() else {
        return None;
    };

    // Extract the prohibited status from the negated conjunction
    let prohibited = extract_prohibited_status(operand)?;

    // Extract the key field from the premise (a.key = b.key)
    let key_field = extract_key_field(premise)?;

    Some(UniquenessPattern {
        prohibited_status: prohibited,
        key_field,
    })
}

/// Extract the prohibited status value from `a.status = V and b.status = V`.
fn extract_prohibited_status(expr: &Expr) -> Option<&str> {
    let Expr::LogicalOp {
        op: LogicalOp::And,
        left,
        right,
        ..
    } = expr
    else {
        return None;
    };

    // Both sides should be status comparisons with the same value
    let l_status = extract_status_value(left)?;
    let r_status = extract_status_value(right)?;

    if l_status == r_status {
        Some(l_status)
    } else {
        None
    }
}

fn extract_status_value(expr: &Expr) -> Option<&str> {
    if let Expr::Comparison {
        left,
        op: ComparisonOp::Eq,
        right,
        ..
    } = expr
    {
        if let Some((_, "status")) = expr_as_member_access(left) {
            return expr_as_ident(right);
        }
    }
    None
}

/// Extract the key entity type from `a != b and a.key = b.key`.
fn extract_key_field(expr: &Expr) -> Option<&str> {
    let Expr::LogicalOp {
        op: LogicalOp::And,
        left: _,
        right,
        ..
    } = expr
    else {
        return None;
    };

    // right should be a.key = b.key where key is a relationship to an entity
    if let Expr::Comparison {
        left,
        op: ComparisonOp::Eq,
        right: _,
        ..
    } = right.as_ref()
    {
        if let Some((_, field)) = expr_as_member_access(left) {
            // The field name is the relationship name. We need the entity type.
            // For simplicity, use the field name capitalised as the entity type.
            // A more robust approach would look up the field type.
            return Some(field);
        }
    }
    None
}

#[derive(PartialEq)]
enum ConflictTriggerKind<'a> {
    Call(&'a str),
    Temporal,
    Unknown,
}

fn classify_trigger(expr: &Expr) -> ConflictTriggerKind<'_> {
    match expr {
        Expr::Call { function, .. } => {
            if let Expr::Ident(id) = function.as_ref() {
                return ConflictTriggerKind::Call(&id.name);
            }
            ConflictTriggerKind::Unknown
        }
        Expr::Binding { value, .. } => classify_trigger(value),
        Expr::Comparison { .. }
        | Expr::Becomes { .. }
        | Expr::TransitionsTo { .. } => ConflictTriggerKind::Temporal,
        _ => ConflictTriggerKind::Unknown,
    }
}

fn collect_requires_statuses_for_conflict(
    expr: &Expr,
    binding_types: &HashMap<&str, &str>,
    status_by_entity: &HashMap<&str, HashSet<&str>>,
    out: &mut HashMap<String, HashSet<String>>,
) {
    match expr {
        Expr::Comparison {
            left,
            op: ComparisonOp::Eq,
            right,
            ..
        } => {
            if let (Some((binding, "status")), Some(target)) =
                (expr_as_member_access(left), expr_as_ident(right))
            {
                let entity = resolve_binding_entity(
                    binding,
                    Some(target),
                    binding_types,
                    &status_by_entity
                        .iter()
                        .map(|(k, v)| (*k, (Vec::new(), v.clone())))
                        .collect(),
                );
                if let Some(e) = entity {
                    out.entry(e.to_string()).or_default().insert(target.to_string());
                }
            }
        }
        Expr::LogicalOp { left, right, .. } => {
            collect_requires_statuses_for_conflict(left, binding_types, status_by_entity, out);
            collect_requires_statuses_for_conflict(right, binding_types, status_by_entity, out);
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_requires_statuses_for_conflict(item, binding_types, status_by_entity, out);
            }
        }
        _ => {}
    }
}

fn collect_ensures_statuses_for_conflict(
    expr: &Expr,
    binding_types: &HashMap<&str, &str>,
    status_by_entity: &HashMap<&str, HashSet<&str>>,
    out: &mut HashMap<String, String>,
) {
    match expr {
        Expr::Comparison {
            left,
            op: ComparisonOp::Eq,
            right,
            ..
        } => {
            if let (Some((binding, "status")), Some(target)) =
                (expr_as_member_access(left), expr_as_ident(right))
            {
                let entity = resolve_binding_entity(
                    binding,
                    Some(target),
                    binding_types,
                    &status_by_entity
                        .iter()
                        .map(|(k, v)| (*k, (Vec::new(), v.clone())))
                        .collect(),
                );
                if let Some(e) = entity {
                    out.insert(e.to_string(), target.to_string());
                }
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_ensures_statuses_for_conflict(item, binding_types, status_by_entity, out);
            }
        }
        Expr::Conditional {
            branches,
            else_body,
            ..
        } => {
            for branch in branches {
                collect_ensures_statuses_for_conflict(
                    &branch.body, binding_types, status_by_entity, out,
                );
            }
            if let Some(body) = else_body {
                collect_ensures_statuses_for_conflict(body, binding_types, status_by_entity, out);
            }
        }
        _ => {}
    }
}

/// Convert status_values to the format expected by collect_rule_binding_types.
fn status_values_for_binding<'a>(
    status_values: &'a HashMap<&'a str, (HashSet<&'a str>, Vec<&'a Ident>)>,
) -> HashMap<&'a str, (Vec<&'a Ident>, HashSet<&'a str>)> {
    status_values
        .iter()
        .map(|(k, (set, idents))| (*k, (idents.clone(), set.clone())))
        .collect()
}

/// Resolve a binding to an entity name using binding_types, case-insensitive
/// match, and optionally target status inference.
fn resolve_binding_entity_from_status<'a>(
    binding: &str,
    target: Option<&str>,
    binding_types: &HashMap<&'a str, &'a str>,
    status_values: &HashMap<&'a str, (HashSet<&'a str>, Vec<&Ident>)>,
) -> Option<&'a str> {
    binding_types
        .get(binding)
        .copied()
        .or_else(|| {
            status_values
                .keys()
                .find(|name| name.eq_ignore_ascii_case(binding))
                .copied()
        })
        .or_else(|| {
            let target = target?;
            let mut candidates = status_values
                .iter()
                .filter(|(_, (values, _))| values.contains(target));
            let first = candidates.next()?;
            if candidates.next().is_none() {
                Some(first.0)
            } else {
                None
            }
        })
}

/// Collect requires conditions from a requires expression.
fn collect_requires_conditions<'a>(
    expr: &'a Expr,
    binding_types: &HashMap<&'a str, &'a str>,
    status_values: &HashMap<&str, (HashSet<&str>, Vec<&Ident>)>,
    cb: &mut impl FnMut(&'a str, &'a str, &'a str),
) {
    match expr {
        Expr::Comparison {
            left,
            op: ComparisonOp::Eq,
            right,
            ..
        } => {
            if let Some(target) = expr_as_ident(right) {
                if let Some((binding, field)) = expr_as_member_access(left) {
                    cb(binding, field, target);
                } else if let Some((root, _mid, field)) =
                    expr_as_nested_member_access(left)
                {
                    if field == "status" {
                        cb(root, "status", target);
                    }
                }
            }
            // Also handle literal true/false on the right
            if let Expr::BoolLiteral { value: true, .. } = right.as_ref() {
                if let Some((binding, field)) = expr_as_member_access(left) {
                    cb(binding, field, "true");
                }
            }
        }
        Expr::Comparison {
            op: ComparisonOp::GtEq,
            ..
        } => {
            // Comparisons like balance >= amount are not field-value conditions
        }
        Expr::LogicalOp { left, right, .. } => {
            collect_requires_conditions(left, binding_types, status_values, cb);
            collect_requires_conditions(right, binding_types, status_values, cb);
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_requires_conditions(item, binding_types, status_values, cb);
            }
        }
        _ => {}
    }
}

/// Collect field assignments from ensures expressions.
fn collect_field_assignments<'a>(
    expr: &'a Expr,
    binding_types: &HashMap<&'a str, &'a str>,
    status_values: &HashMap<&str, (HashSet<&str>, Vec<&Ident>)>,
    field_types: &HashMap<&str, HashMap<&str, &str>>,
    cb: &mut impl FnMut(&str, &str, &str),
) {
    match expr {
        Expr::Comparison {
            left,
            op: ComparisonOp::Eq,
            right,
            ..
        } => {
            if let Some((binding, field)) = expr_as_member_access(left) {
                let entity = resolve_binding_entity_from_status(
                    binding, None, binding_types, status_values,
                );
                if let Some(entity) = entity {
                    let val = expr_as_ident(right).unwrap_or("_variable_");
                    cb(entity, field, val);
                }
            }
            // Nested: binding.field.subfield = value
            if let Some((root, mid, field)) = expr_as_nested_member_access(left) {
                let root_entity = resolve_binding_entity_from_status(
                    root, None, binding_types, status_values,
                );
                if let Some(root_entity) = root_entity {
                    if let Some(nested) =
                        field_types.get(root_entity).and_then(|f| f.get(mid).copied())
                    {
                        let val = expr_as_ident(right).unwrap_or("_variable_");
                        cb(nested, field, val);
                    }
                }
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_field_assignments(item, binding_types, status_values, field_types, cb);
            }
        }
        Expr::Conditional {
            branches,
            else_body,
            ..
        } => {
            for branch in branches {
                collect_field_assignments(
                    &branch.body, binding_types, status_values, field_types, cb,
                );
            }
            if let Some(body) = else_body {
                collect_field_assignments(body, binding_types, status_values, field_types, cb);
            }
        }
        _ => {}
    }
}

/// Collect status assignments from ensures (simplified version for transition building).
fn collect_ensures_status<'a>(
    expr: &'a Expr,
    binding_types: &HashMap<&'a str, &'a str>,
    status_values: &HashMap<&str, (HashSet<&str>, Vec<&Ident>)>,
    field_types: &HashMap<&str, HashMap<&str, &str>>,
    cb: &mut impl FnMut(&'a str, &'a str),
) {
    match expr {
        Expr::Comparison {
            left,
            op: ComparisonOp::Eq,
            right,
            ..
        } => {
            if let Some(target) = expr_as_ident(right) {
                // Only track direct binding.status (not nested) to avoid
                // cross-contamination when root binding accesses different entities
                if let Some((binding, "status")) = expr_as_member_access(left) {
                    cb(binding, target);
                }
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_ensures_status(item, binding_types, status_values, field_types, cb);
            }
        }
        Expr::Conditional {
            branches,
            else_body,
            ..
        } => {
            for branch in branches {
                collect_ensures_status(
                    &branch.body, binding_types, status_values, field_types, cb,
                );
            }
            if let Some(body) = else_body {
                collect_ensures_status(body, binding_types, status_values, field_types, cb);
            }
        }
        _ => {}
    }
}

/// Collect field assignments from .created() calls.
fn collect_created_field_assignments<'a>(
    expr: &'a Expr,
    status_values: &HashMap<&str, (HashSet<&str>, Vec<&Ident>)>,
    assigned: &mut HashSet<String>,
) {
    match expr {
        Expr::Call { function, args, .. } => {
            if let Expr::MemberAccess { object, field, .. } = function.as_ref() {
                if field.name == "created" {
                    if let Expr::Ident(entity_id) = object.as_ref() {
                        let entity = entity_id.name.as_str();
                        if status_values.contains_key(entity) {
                            for arg in args {
                                if let CallArg::Named(named) = arg {
                                    assigned.insert(format!(
                                        "{entity}.{}", named.name.name
                                    ));
                                    // Track per-value for status assignments
                                    if named.name.name == "status" {
                                        if let Expr::Ident(val) = &named.value {
                                            assigned.insert(format!(
                                                "{entity}.status.{}", val.name
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_created_field_assignments(item, status_values, assigned);
            }
        }
        Expr::Conditional {
            branches,
            else_body,
            ..
        } => {
            for branch in branches {
                collect_created_field_assignments(&branch.body, status_values, assigned);
            }
            if let Some(body) = else_body {
                collect_created_field_assignments(body, status_values, assigned);
            }
        }
        _ => {}
    }
}

fn collect_rule_binding_types<'a, V>(
    rule: &'a BlockDecl,
    status_by_entity: &HashMap<&str, V>,
) -> HashMap<&'a str, &'a str> {
    let mut types = HashMap::new();
    for item in &rule.items {
        let BlockItemKind::Clause { keyword, value } = &item.kind else {
            continue;
        };
        if keyword != "when" {
            continue;
        }
        collect_binding_types_from_expr(value, status_by_entity, &mut types);
    }
    types
}

fn collect_binding_types_from_expr<'a, V>(
    expr: &'a Expr,
    status_by_entity: &HashMap<&str, V>,
    out: &mut HashMap<&'a str, &'a str>,
) {
    match expr {
        Expr::Binding { name, value, .. } => {
            if let Some(entity_name) = extract_entity_from_trigger(value) {
                if status_by_entity.contains_key(entity_name) {
                    out.insert(&name.name, entity_name);
                }
            }
        }
        Expr::Call { function, args, .. } => {
            if let Expr::Ident(fn_name) = function.as_ref() {
                for arg in args {
                    if let CallArg::Positional(Expr::Ident(binding)) = arg {
                        if status_by_entity.contains_key(fn_name.name.as_str()) {
                            out.insert(&binding.name, &fn_name.name);
                        }
                    }
                }
            }
        }
        Expr::LogicalOp { left, right, .. } => {
            collect_binding_types_from_expr(left, status_by_entity, out);
            collect_binding_types_from_expr(right, status_by_entity, out);
        }
        _ => {}
    }
}

/// Collect command name → positional parameter entity types from a surface
/// `provides:` expression. A parameter contributes a type when it is declared
/// with a `name: Entity` annotation and the entity has a status enum.
fn collect_command_param_types<'a, V>(
    expr: &'a Expr,
    status_by_entity: &HashMap<&str, V>,
    out: &mut HashMap<&'a str, Vec<Option<&'a str>>>,
) {
    match expr {
        Expr::Call { function, args, .. } => {
            if let Expr::Ident(fn_name) = function.as_ref() {
                let params: Vec<Option<&str>> = args
                    .iter()
                    .map(|arg| match arg {
                        CallArg::Named(named) => match unwrap_type_refinement(&named.value) {
                            Expr::Ident(val)
                                if status_by_entity.contains_key(val.name.as_str()) =>
                            {
                                Some(val.name.as_str())
                            }
                            _ => None,
                        },
                        CallArg::Positional(_) => None,
                    })
                    .collect();
                if params.iter().any(Option::is_some) {
                    out.insert(&fn_name.name, params);
                }
            }
        }
        Expr::WhenGuard { action, .. } => {
            collect_command_param_types(action, status_by_entity, out);
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_command_param_types(item, status_by_entity, out);
            }
        }
        Expr::Conditional {
            branches,
            else_body,
            ..
        } => {
            for branch in branches {
                collect_command_param_types(&branch.body, status_by_entity, out);
            }
            if let Some(body) = else_body {
                collect_command_param_types(body, status_by_entity, out);
            }
        }
        _ => {}
    }
}

/// Augment a rule's binding types with the surface-declared parameter types of
/// the command it subscribes to, matched positionally against the rule's
/// `when:` arguments. Explicit binding types already collected win.
fn augment_binding_types_from_commands<'a>(
    rule: &'a BlockDecl,
    command_param_types: &HashMap<&str, Vec<Option<&'a str>>>,
    out: &mut HashMap<&'a str, &'a str>,
) {
    for item in &rule.items {
        let BlockItemKind::Clause { keyword, value } = &item.kind else {
            continue;
        };
        if keyword != "when" {
            continue;
        }
        augment_binding_types_from_call(value, command_param_types, out);
    }
}

fn augment_binding_types_from_call<'a>(
    expr: &'a Expr,
    command_param_types: &HashMap<&str, Vec<Option<&'a str>>>,
    out: &mut HashMap<&'a str, &'a str>,
) {
    match expr {
        Expr::Call { function, args, .. } => {
            if let Expr::Ident(fn_name) = function.as_ref() {
                if let Some(params) = command_param_types.get(fn_name.name.as_str()) {
                    for (arg, param_type) in args.iter().zip(params) {
                        if let (CallArg::Positional(Expr::Ident(binding)), Some(entity)) =
                            (arg, param_type)
                        {
                            out.entry(&binding.name).or_insert(entity);
                        }
                    }
                }
            }
        }
        Expr::LogicalOp { left, right, .. } => {
            augment_binding_types_from_call(left, command_param_types, out);
            augment_binding_types_from_call(right, command_param_types, out);
        }
        _ => {}
    }
}

fn extract_entity_from_trigger(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Becomes { subject, .. } | Expr::TransitionsTo { subject, .. } => {
            extract_entity_from_member(subject)
        }
        Expr::MemberAccess { object, .. } => expr_as_ident(object),
        _ => None,
    }
}

fn extract_entity_from_member(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::MemberAccess { object, .. } => expr_as_ident(object),
        _ => None,
    }
}

fn visit_status_assignments<'a>(
    expr: &'a Expr,
    binding_types: &HashMap<&'a str, &'a str>,
    status_by_entity: &HashMap<&'a str, (Vec<&Ident>, HashSet<&'a str>)>,
    field_entity_types: &HashMap<&'a str, HashMap<&'a str, &'a str>>,
    cb: &mut impl FnMut(&'a str, &'a str, &'a str, Span),
) {
    match expr {
        Expr::Comparison {
            left,
            op: ComparisonOp::Eq,
            right,
            ..
        } => {
            if let Some(target) = expr_as_ident(right) {
                // Direct: binding.status = value
                if let Some((binding, "status")) = expr_as_member_access(left) {
                    let entity = resolve_binding_entity(
                        binding,
                        Some(target),
                        binding_types,
                        status_by_entity,
                    );
                    if let Some(entity) = entity {
                        cb(binding, target, entity, right.span());
                    }
                }
                // Nested: binding.field.status = value
                // Only add to assigned_by_entity, NOT to transitions
                // (using root binding for transitions causes cross-contamination)
                else if let Some((root, field, "status")) =
                    expr_as_nested_member_access(left)
                {
                    let root_entity = resolve_binding_entity(
                        root, None, binding_types, status_by_entity,
                    );
                    if let Some(root_entity) = root_entity {
                        if let Some(nested_entity) = field_entity_types
                            .get(root_entity)
                            .and_then(|fields| fields.get(field).copied())
                        {
                            // Only track assignment, skip transition building
                            // by using a sentinel binding key
                            cb("_nested_", target, nested_entity, right.span());
                        }
                    }
                }
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                visit_status_assignments(
                    item,
                    binding_types,
                    status_by_entity,
                    field_entity_types,
                    cb,
                );
            }
        }
        Expr::Conditional {
            branches,
            else_body,
            ..
        } => {
            for branch in branches {
                visit_status_assignments(
                    &branch.body,
                    binding_types,
                    status_by_entity,
                    field_entity_types,
                    cb,
                );
            }
            if let Some(body) = else_body {
                visit_status_assignments(
                    body,
                    binding_types,
                    status_by_entity,
                    field_entity_types,
                    cb,
                );
            }
        }
        _ => {}
    }
}

/// Walk an ensures expression tree looking for `Entity.created(status: value)` calls.
/// Adds valid status values to the assigned set via `on_status`. Collects diagnostics
/// for missing or invalid status arguments into `issues`.
fn visit_created_calls<'a>(
    expr: &'a Expr,
    status_by_entity: &HashMap<&'a str, (Vec<&Ident>, HashSet<&'a str>)>,
    has_transitions: &HashSet<&'a str>,
    on_status: &mut impl FnMut(&'a str, &'a str),
    issues: &mut Vec<Diagnostic>,
) {
    match expr {
        Expr::Call {
            function, args, span, ..
        } => {
            if let Expr::MemberAccess { object, field, .. } = function.as_ref() {
                if field.name == "created" {
                    if let Expr::Ident(entity_ident) = object.as_ref() {
                        let entity_name = entity_ident.name.as_str();
                        if let Some((_, values)) = status_by_entity.get(entity_name) {
                            let status_arg = args.iter().find_map(|arg| {
                                if let CallArg::Named(named) = arg {
                                    if named.name.name == "status" {
                                        return Some(named);
                                    }
                                }
                                None
                            });

                            match status_arg {
                                Some(named) => {
                                    if let Expr::Ident(status_ident) = &named.value {
                                        let status = status_ident.name.as_str();
                                        if values.contains(status) {
                                            on_status(entity_name, status);
                                        } else {
                                            issues.push(
                                                Diagnostic::error(
                                                    named.value.span(),
                                                    format!(
                                                        ".created() on entity '{entity_name}' sets status to '{status}', which is not a declared status value.",
                                                    ),
                                                )
                                                .with_code("allium.created.invalidStatus"),
                                            );
                                        }
                                    }
                                }
                                None => {
                                    if has_transitions.contains(entity_name) {
                                        issues.push(
                                            Diagnostic::warning(
                                                *span,
                                                format!(
                                                    ".created() on entity '{entity_name}' omits the status field, but the entity has a transition graph. The initial state is unspecified.",
                                                ),
                                            )
                                            .with_code("allium.created.missingStatus"),
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                visit_created_calls(item, status_by_entity, has_transitions, on_status, issues);
            }
        }
        Expr::Conditional {
            branches,
            else_body,
            ..
        } => {
            for branch in branches {
                visit_created_calls(
                    &branch.body,
                    status_by_entity,
                    has_transitions,
                    on_status,
                    issues,
                );
            }
            if let Some(body) = else_body {
                visit_created_calls(body, status_by_entity, has_transitions, on_status, issues);
            }
        }
        // `for x in xs: E.created(...)` and `let e = E.created(...)` create
        // the entity just as a bare statement does (#103).
        Expr::For { body, .. } => {
            visit_created_calls(body, status_by_entity, has_transitions, on_status, issues);
        }
        Expr::LetExpr { value, .. } => {
            visit_created_calls(value, status_by_entity, has_transitions, on_status, issues);
        }
        _ => {}
    }
}

fn visit_status_comparisons<'a>(
    expr: &'a Expr,
    binding_types: &HashMap<&'a str, &'a str>,
    status_by_entity: &HashMap<&'a str, (Vec<&Ident>, HashSet<&'a str>)>,
    field_entity_types: &HashMap<&'a str, HashMap<&'a str, &'a str>>,
    cb: &mut impl FnMut(&'a str, &'a str),
) {
    match expr {
        Expr::Comparison {
            left,
            op: ComparisonOp::Eq,
            right,
            ..
        } => {
            if let Some(target) = expr_as_ident(right) {
                // Direct: binding.status = value
                if let Some((binding, "status")) = expr_as_member_access(left) {
                    let known = resolve_binding_entity(
                        binding,
                        Some(target),
                        binding_types,
                        status_by_entity,
                    )
                    .is_some();
                    if known {
                        cb(binding, target);
                    }
                }
                // Nested patterns (binding.field.status) are NOT tracked for
                // transition building to avoid cross-contamination when the
                // same root binding accesses different entities. Nested
                // assignments are still tracked for reachability.
            }
        }
        Expr::Comparison {
            left,
            op: ComparisonOp::NotEq,
            right,
            ..
        } => {
            // `binding.status != value` covers every other status value of the
            // entity, so each value in the complement set gains an exit edge.
            if let Some(target) = expr_as_ident(right) {
                if let Some((binding, "status")) = expr_as_member_access(left) {
                    if let Some(entity) = resolve_binding_entity(
                        binding,
                        Some(target),
                        binding_types,
                        status_by_entity,
                    ) {
                        if let Some((_, values)) = status_by_entity.get(entity) {
                            if values.contains(target) {
                                for value in values.iter().filter(|v| **v != target) {
                                    cb(binding, value);
                                }
                            }
                        }
                    }
                }
            }
        }
        Expr::LogicalOp { left, right, .. } => {
            visit_status_comparisons(left, binding_types, status_by_entity, field_entity_types, cb);
            visit_status_comparisons(right, binding_types, status_by_entity, field_entity_types, cb);
        }
        Expr::Block { items, .. } => {
            for item in items {
                visit_status_comparisons(item, binding_types, status_by_entity, field_entity_types, cb);
            }
        }
        _ => {}
    }
}

fn expr_as_member_access(expr: &Expr) -> Option<(&str, &str)> {
    match expr {
        Expr::MemberAccess { object, field, .. } => {
            expr_as_ident(object).map(|obj| (obj, field.name.as_str()))
        }
        _ => None,
    }
}

/// Extract `binding.field.last` from a double-level member access.
fn expr_as_nested_member_access(expr: &Expr) -> Option<(&str, &str, &str)> {
    if let Expr::MemberAccess {
        object, field: last, ..
    } = expr
    {
        if let Expr::MemberAccess {
            object: root_obj,
            field: mid,
            ..
        } = object.as_ref()
        {
            if let Expr::Ident(root) = root_obj.as_ref() {
                return Some((&root.name, &mid.name, &last.name));
            }
        }
    }
    None
}

/// Resolve a binding name to an entity name using available strategies:
/// 1. Explicit binding type from when clause
/// 2. Case-insensitive match against entity names
/// 3. Infer from target status value (if unique to one entity)
fn resolve_binding_entity<'a>(
    binding: &str,
    target: Option<&str>,
    binding_types: &HashMap<&'a str, &'a str>,
    status_by_entity: &HashMap<&'a str, (Vec<&Ident>, HashSet<&'a str>)>,
) -> Option<&'a str> {
    binding_types
        .get(binding)
        .copied()
        .or_else(|| {
            status_by_entity
                .keys()
                .find(|name| name.eq_ignore_ascii_case(binding))
                .copied()
        })
        .or_else(|| {
            // Infer from target status: if the value belongs to exactly one entity, use it
            let target = target?;
            let mut candidates = status_by_entity
                .iter()
                .filter(|(_, (_, values))| values.contains(target));
            let first = candidates.next()?;
            if candidates.next().is_none() {
                Some(first.0)
            } else {
                None
            }
        })
}

/// Extract the entity type name from a field declaration value.
/// Handles `Payment`, `InterviewSlot with candidacy = this`, etc.
fn extract_field_entity_type(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Ident(id) if starts_uppercase(&id.name) => Some(&id.name),
        Expr::JoinLookup { entity, .. } => {
            if let Expr::Ident(id) = entity.as_ref() {
                if starts_uppercase(&id.name) {
                    return Some(&id.name);
                }
            }
            None
        }
        _ => None,
    }
}

fn is_likely_terminal(status: &str) -> bool {
    matches!(
        status,
        "completed"
            | "cancelled"
            | "canceled"
            | "expired"
            | "closed"
            | "deleted"
            | "archived"
            | "failed"
            | "rejected"
            | "done"
    )
}

// ---------------------------------------------------------------------------
// 5. External entity source hints
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    fn check_external_entity_source_hints(&mut self) {
        if self.has_use_imports() {
            return;
        }

        let rule_blocks: Vec<&BlockDecl> = self.blocks(BlockKind::Rule).collect();

        for entity in self.blocks(BlockKind::ExternalEntity) {
            let name = match &entity.name {
                Some(n) => n,
                None => continue,
            };

            let referenced_in_rules = rule_blocks
                .iter()
                .any(|rule| rule.items.iter().any(|i| item_contains_ident(&i.kind, &name.name)));

            let msg = format!(
                "External entity '{}' has no obvious governing specification import in this module.",
                name.name
            );
            if referenced_in_rules {
                self.push(Diagnostic::info(name.span, msg).with_code("allium.externalEntity.missingSourceHint"));
            } else {
                self.push(Diagnostic::warning(name.span, msg).with_code("allium.externalEntity.missingSourceHint"));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 5b. Unresolved use paths
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    /// Warn when a `use` declaration's path does not resolve to a file in the
    /// current check set. Skipped when `resolved_use_paths` is `None` (single-
    /// file mode or legacy callers).
    fn check_unresolved_use_paths(&mut self) {
        let Some(resolved) = self.resolved_use_paths else {
            return;
        };
        for d in &self.module.declarations {
            let Decl::Use(u) = d else { continue };
            let path_text = u.path.text();
            if !resolved.contains(&path_text) {
                self.push(
                    Diagnostic::warning(
                        u.path.span,
                        format!(
                            "Use path \"{path_text}\" does not resolve to a file in the current check set.",
                        ),
                    )
                    .with_code("allium.use.unresolvedPath"),
                );
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 5c. Ambiguous unqualified imported references
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    /// Warn when an unqualified name reference matches declarations in more
    /// than one imported module (issue #15). Local declarations shadow
    /// imports, so names declared in this module are skipped. Skipped when
    /// `ambiguous_imports` is `None` (single-file mode). Ambiguous trigger
    /// subscriptions are flagged separately by the unreachable-trigger check,
    /// which already walks `when:` clauses.
    fn check_ambiguous_imported_names(&mut self) {
        let Some(ambiguous) = self.ambiguous_imports else {
            return;
        };
        if ambiguous.names.is_empty() {
            return;
        }
        // Local declarations win over imports. `declared_type_names` covers
        // entities, values, enums, actors, variants, builtins and aliases;
        // contracts are referenceable from `contracts:` clauses, so they
        // shadow too.
        let mut local = self.declared_type_names();
        for b in self.blocks(BlockKind::Contract) {
            if let Some(n) = &b.name {
                local.insert(n.name.as_str());
            }
        }

        let mut flagged: HashSet<&str> = HashSet::new();
        let mut findings = Vec::new();
        for id in collect_referenced_ident_nodes(self.module) {
            if id.qualified || local.contains(id.name) || flagged.contains(id.name) {
                continue;
            }
            let Some(aliases) = ambiguous.names.get(id.name) else {
                continue;
            };
            // One warning per name, at its first reference site.
            flagged.insert(id.name);
            findings.push(
                Diagnostic::warning(
                    id.span,
                    format!(
                        "Unqualified reference '{}' is ambiguous: it is declared in imported modules {}. Use a qualified name (e.g. '{}/{}').",
                        id.name,
                        format_alias_list(aliases),
                        aliases[0],
                        id.name,
                    ),
                )
                .with_code("allium.use.ambiguousReference"),
            );
        }
        self.diagnostics.extend(findings);
    }
}

/// Render a `use` alias list as `'a' and 'b'` / `'a', 'b' and 'c'`.
fn format_alias_list(aliases: &[String]) -> String {
    let quoted: Vec<String> = aliases.iter().map(|a| format!("'{a}'")).collect();
    match quoted.split_last() {
        Some((last, rest)) if !rest.is_empty() => {
            format!("{} and {last}", rest.join(", "))
        }
        _ => quoted.join(", "),
    }
}

// ---------------------------------------------------------------------------
// 6. Type reference checks (undeclared types in entity/value fields)
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    fn check_type_references(&mut self) {
        let known = self.declared_type_names();

        for d in &self.module.declarations {
            let block = match d {
                Decl::Block(b)
                    if matches!(
                        b.kind,
                        BlockKind::Entity
                            | BlockKind::ExternalEntity
                            | BlockKind::Value
                            | BlockKind::Contract
                    ) =>
                {
                    b
                }
                Decl::Variant(v) => {
                    // Check variant items
                    for item in &v.items {
                        self.check_type_ref_in_item(item, &known);
                    }
                    continue;
                }
                _ => continue,
            };

            for item in &block.items {
                self.check_type_ref_in_item(item, &known);
            }
        }

        // Check rule type references (when clauses, ensures entity references).
        // Descend into `if`/`else` and `for` bodies so a type reference nested in
        // a branch is checked, not just top-level clauses.
        let rules: Vec<_> = self.blocks(BlockKind::Rule).collect();
        for rule in rules {
            let mut refs = Vec::new();
            for_each_rule_clause(&rule.items, &mut |keyword, value| {
                if keyword == "when" || keyword == "ensures" || keyword == "requires" {
                    refs.push(value);
                }
            });
            for value in refs {
                self.check_type_refs_in_rule_expr(value, &known);
            }
        }
    }

    fn check_type_ref_in_item(&mut self, item: &BlockItem, known: &HashSet<&str>) {
        match &item.kind {
            BlockItemKind::Assignment { value, .. }
            | BlockItemKind::FieldWithWhen { value, .. } => {
                self.check_type_refs_in_value(value, known);
            }
            BlockItemKind::Signature { .. } => {
                for t in signature_types(&item.kind) {
                    self.check_type_refs_in_value(t, known);
                }
            }
            _ => {}
        }
    }

    fn check_type_refs_in_value(&mut self, expr: &Expr, known: &HashSet<&str>) {
        match expr {
            Expr::Ident(id) if starts_uppercase(&id.name) => {
                if !known.contains(id.name.as_str()) {
                    self.push(
                        Diagnostic::error(
                            id.span,
                            format!(
                                "Type reference '{}' is not declared locally or imported.",
                                id.name
                            ),
                        )
                        .with_code("allium.type.undefinedReference"),
                    );
                }
            }
            Expr::GenericType { name, args, .. } => {
                self.check_type_refs_in_value(name, known);
                for arg in args {
                    self.check_type_refs_in_value(arg, known);
                }
            }
            Expr::Pipe { left, right, .. } => {
                self.check_type_refs_in_value(left, known);
                self.check_type_refs_in_value(right, known);
            }
            Expr::TypeOptional { inner, .. } => {
                self.check_type_refs_in_value(inner, known);
            }
            // A relationship's target is a type reference like any other.
            Expr::With { source, .. } => {
                self.check_type_refs_in_value(source, known);
            }
            _ => {}
        }
    }

    fn check_type_refs_in_rule_expr(&mut self, expr: &Expr, known: &HashSet<&str>) {
        match expr {
            // binding: Entity.field becomes ... — check Entity
            Expr::Binding { value, .. } => {
                self.check_type_refs_in_rule_expr(value, known);
            }
            Expr::Becomes { subject, .. } | Expr::TransitionsTo { subject, .. } => {
                if let Expr::MemberAccess { object, .. } = subject.as_ref() {
                    if let Expr::Ident(id) = object.as_ref() {
                        if starts_uppercase(&id.name) && !known.contains(id.name.as_str()) {
                            self.push(
                                Diagnostic::error(
                                    id.span,
                                    format!(
                                        "Type reference '{}' is not declared locally or imported.",
                                        id.name
                                    ),
                                )
                                .with_code("allium.rule.undefinedTypeReference"),
                            );
                        }
                    }
                }
            }
            // Entity.created(...) or Entity.lookup(...)
            Expr::Call { function, .. } => {
                if let Expr::MemberAccess { object, .. } = function.as_ref() {
                    if let Expr::Ident(id) = object.as_ref() {
                        if starts_uppercase(&id.name) && !known.contains(id.name.as_str()) {
                            self.push(
                                Diagnostic::error(
                                    id.span,
                                    format!(
                                        "Type reference '{}' is not declared locally or imported.",
                                        id.name
                                    ),
                                )
                                .with_code("allium.rule.undefinedTypeReference"),
                            );
                        }
                    }
                }
            }
            // Entity.created or Entity.field (in binding triggers)
            Expr::MemberAccess { object, .. } => {
                if let Expr::Ident(id) = object.as_ref() {
                    if starts_uppercase(&id.name) && !known.contains(id.name.as_str()) {
                        self.push(
                            Diagnostic::error(
                                id.span,
                                format!(
                                    "Type reference '{}' is not declared locally or imported.",
                                    id.name
                                ),
                            )
                            .with_code("allium.rule.undefinedTypeReference"),
                        );
                    }
                }
            }
            Expr::Block { items, .. } => {
                for item in items {
                    self.check_type_refs_in_rule_expr(item, known);
                }
            }
            Expr::LogicalOp { left, right, .. } => {
                self.check_type_refs_in_rule_expr(left, known);
                self.check_type_refs_in_rule_expr(right, known);
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// 7. Unreachable triggers
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    fn check_unreachable_triggers(&mut self) {
        // Collect triggers provided by surfaces
        let mut provided: HashSet<&str> = HashSet::new();
        // Triggers provided by an importer's surface via a qualified name count
        // as provided for this module's listening rules (#63).
        if let Some(rev) = self.reverse_contributions {
            for t in &rev.provided_triggers {
                provided.insert(t.as_str());
            }
        }
        for surface in self.blocks(BlockKind::Surface) {
            for item in &surface.items {
                let BlockItemKind::Clause { keyword, value } = &item.kind else {
                    continue;
                };
                if keyword != "provides" {
                    continue;
                }
                collect_call_names(value, &mut provided);
            }
        }

        // Collect triggers emitted by rule ensures clauses (every emission
        // statement in the block, not just the first) and by `otherwise:`
        // clauses on requires guards.
        let mut emitted: HashSet<&str> = HashSet::new();
        for rule in self.blocks(BlockKind::Rule) {
            for item in &rule.items {
                collect_emitted_trigger_from_item(&item.kind, &mut emitted);
            }
        }
        // Triggers an importer emits by qualified name count as emitted here (#109).
        if let Some(rev) = self.reverse_contributions {
            for t in &rev.emitted_triggers {
                emitted.insert(t.as_str());
            }
        }

        for rule in self.blocks(BlockKind::Rule) {
            let rule_name = match &rule.name {
                Some(n) => &n.name,
                None => continue,
            };
            for item in &rule.items {
                let BlockItemKind::Clause { keyword, value } = &item.kind else {
                    continue;
                };
                if keyword != "when" {
                    continue;
                }
                for tref in extract_trigger_refs(value) {
                    // An unqualified subscription satisfied only by imports is
                    // ambiguous when several imported modules provide or emit
                    // the trigger (issue #15). Local emissions shadow imports.
                    if tref.qualifier.is_none()
                        && !provided.contains(tref.name)
                        && !emitted.contains(tref.name)
                    {
                        if let Some(aliases) = self
                            .ambiguous_imports
                            .and_then(|a| a.triggers.get(tref.name))
                        {
                            let message = format!(
                                "Rule '{rule_name}' listens for trigger '{}', which is provided or emitted by imported modules {}. Use a qualified name (e.g. '{}/{}').",
                                tref.name,
                                format_alias_list(aliases),
                                aliases[0],
                                tref.name,
                            );
                            self.push(
                                Diagnostic::warning(tref.span, message)
                                    .with_code("allium.use.ambiguousReference"),
                            );
                        }
                    }
                    if self.trigger_reachability(&tref, &provided, &emitted) != Some(false) {
                        continue;
                    }
                    let message = match tref.qualifier {
                        None => format!(
                            "Rule '{rule_name}' listens for trigger '{}' but no local surface provides or rule emits it.",
                            tref.name,
                        ),
                        Some(q) => format!(
                            "Rule '{rule_name}' listens for trigger '{q}/{}' but imported module '{q}' does not provide or emit it.",
                            tref.name,
                        ),
                    };
                    self.push(
                        Diagnostic::info(tref.span, message)
                            .with_code("allium.rule.unreachableTrigger"),
                    );
                }
            }
        }
    }

    /// Reachability of a `when:` trigger reference. `Some(true)` — a local
    /// surface provides it, a local rule emits it, or (in multi-file mode) an
    /// imported module provides or emits it. `Some(false)` — determinately
    /// unreachable. `None` — unknowable: a qualified reference in single-file
    /// mode, or an alias whose target is outside the check set. Callers must
    /// not flag `None`.
    fn trigger_reachability(
        &self,
        tref: &TriggerRef<'_>,
        provided: &HashSet<&str>,
        emitted: &HashSet<&str>,
    ) -> Option<bool> {
        match tref.qualifier {
            None => {
                if provided.contains(tref.name) || emitted.contains(tref.name) {
                    return Some(true);
                }
                if let Some(imports) = self.imported_triggers {
                    if imports.values().any(|set| set.contains(tref.name)) {
                        return Some(true);
                    }
                }
                Some(false)
            }
            Some(q) => self
                .imported_triggers?
                .get(q)
                .map(|set| set.contains(tref.name)),
        }
    }
}

/// Collect emitted triggers from block items: ensures clauses, `otherwise:`
/// emissions attached to requires guards, and for/if blocks recursed for
/// nested ensures.
fn collect_emitted_trigger_from_item<'a>(kind: &'a BlockItemKind, out: &mut HashSet<&'a str>) {
    match kind {
        BlockItemKind::Clause { keyword, value } if keyword == "ensures" => {
            collect_ensures_emission_calls(value, out);
        }
        // `requires: cond otherwise: SomeError(...)` parses as an assignment
        // item named `otherwise`; the failing guard emits its value's trigger.
        BlockItemKind::Assignment { name, value } if name.name == "otherwise" => {
            collect_ensures_emission_calls(value, out);
        }
        BlockItemKind::ForBlock { items, .. } => {
            for item in items {
                collect_emitted_trigger_from_item(&item.kind, out);
            }
        }
        BlockItemKind::IfBlock { branches, else_items, .. } => {
            for b in branches {
                for item in &b.items {
                    collect_emitted_trigger_from_item(&item.kind, out);
                }
            }
            if let Some(items) = else_items {
                for item in items {
                    collect_emitted_trigger_from_item(&item.kind, out);
                }
            }
        }
        _ => {}
    }
}

/// Extract every emitted PascalCase call from an ensures expression: each
/// statement of a block whose top-level expression is a bare call is an
/// emission — not only the first (a block emitting two triggers emits both,
/// and an emission below an entity creation or field assignment is still an
/// emission). An `if`/`else if`/`else` conditional contributes each branch
/// body, and a `for` iteration its body — a trigger emitted on any branch is
/// an emission (issue #19). Value-producing calls nested inside assignments,
/// `let` bindings or arguments are not emissions and are not collected.
fn collect_ensures_emission_calls<'a>(expr: &'a Expr, out: &mut HashSet<&'a str>) {
    match expr {
        Expr::Call { function, .. } => {
            if let Expr::Ident(id) = function.as_ref() {
                if starts_uppercase(&id.name) {
                    out.insert(&id.name);
                }
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_ensures_emission_calls(item, out);
            }
        }
        Expr::Conditional {
            branches,
            else_body,
            ..
        } => {
            for b in branches {
                collect_ensures_emission_calls(&b.body, out);
            }
            if let Some(body) = else_body {
                collect_ensures_emission_calls(body, out);
            }
        }
        Expr::For { body, .. } => {
            collect_ensures_emission_calls(body, out);
        }
        _ => {}
    }
}

fn collect_call_names<'a>(expr: &'a Expr, out: &mut HashSet<&'a str>) {
    match expr {
        Expr::Call { function, .. } => {
            if let Expr::Ident(id) = function.as_ref() {
                if starts_uppercase(&id.name) {
                    out.insert(&id.name);
                }
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_call_names(item, out);
            }
        }
        Expr::WhenGuard { action, .. } => {
            collect_call_names(action, out);
        }
        Expr::Conditional { branches, else_body, .. } => {
            for b in branches {
                collect_call_names(&b.body, out);
            }
            if let Some(body) = else_body {
                collect_call_names(body, out);
            }
        }
        Expr::For { body, .. } => {
            // A trigger provided inside `for item in collection:` in a surface's
            // `provides:` is a valid provider (#61).
            collect_call_names(body, out);
        }
        _ => {}
    }
}

/// A trigger reference in a `when:` clause: optional `use`-alias qualifier
/// (`emitter/Pinged`), the trigger name, and the span to anchor diagnostics.
struct TriggerRef<'a> {
    qualifier: Option<&'a str>,
    name: &'a str,
    span: Span,
}

impl TriggerRef<'_> {
    /// Display form for diagnostics and findings: `name` or `alias/name`.
    fn display(&self) -> String {
        match self.qualifier {
            Some(q) => format!("{q}/{}", self.name),
            None => self.name.to_string(),
        }
    }
}

fn extract_trigger_refs(expr: &Expr) -> Vec<TriggerRef<'_>> {
    match expr {
        Expr::Call { function, .. } => match function.as_ref() {
            Expr::Ident(id) if starts_uppercase(&id.name) => vec![TriggerRef {
                qualifier: None,
                name: &id.name,
                span: id.span,
            }],
            Expr::QualifiedName(q) if starts_uppercase(&q.name) => vec![TriggerRef {
                qualifier: q.qualifier.as_deref(),
                name: &q.name,
                span: q.span,
            }],
            _ => vec![],
        },
        Expr::Binding { .. } => {
            // binding: Entity.field becomes ... — not a trigger call
            vec![]
        }
        Expr::LogicalOp { left, right, .. } => {
            let mut out = extract_trigger_refs(left);
            out.extend(extract_trigger_refs(right));
            out
        }
        _ => vec![],
    }
}

// ---------------------------------------------------------------------------
// 8. Unused fields
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    fn check_unused_fields(&mut self) {
        let mut accessed = self.collect_all_accessed_field_names();
        // A field referenced only by an importer (`alias/Entity.field`) is used,
        // even though the reference lives in another module.
        if let Some(rev) = self.reverse_contributions {
            accessed.extend(rev.referenced_fields.iter().map(String::as_str));
        }

        for d in &self.module.declarations {
            let block = match d {
                Decl::Block(b)
                    if matches!(
                        b.kind,
                        BlockKind::Entity | BlockKind::ExternalEntity
                    ) =>
                {
                    b
                }
                Decl::Variant(v) => {
                    let entity_name = &v.name.name;
                    for item in &v.items {
                        if let BlockItemKind::Assignment { name, .. }
                        | BlockItemKind::FieldWithWhen { name, .. } = &item.kind
                        {
                            if !accessed.contains(name.name.as_str()) {
                                self.push(
                                    Diagnostic::info(
                                        name.span,
                                        format!(
                                            "Field '{entity_name}.{}' is declared but not referenced elsewhere.",
                                            name.name
                                        ),
                                    )
                                    .with_code("allium.field.unused"),
                                );
                            }
                        }
                    }
                    continue;
                }
                _ => continue,
            };

            let entity_name = match &block.name {
                Some(n) => &n.name,
                None => continue,
            };

            for item in &block.items {
                if let BlockItemKind::Assignment { name, .. }
                | BlockItemKind::FieldWithWhen { name, .. } = &item.kind
                {
                    if !accessed.contains(name.name.as_str()) {
                        self.push(
                            Diagnostic::info(
                                name.span,
                                format!(
                                    "Field '{entity_name}.{}' is declared but not referenced elsewhere.",
                                    name.name
                                ),
                            )
                            .with_code("allium.field.unused"),
                        );
                    }
                }
            }
        }
    }
}

/// Collect bare identifier names referenced anywhere in a block item's
/// expressions. Used to detect a derived field referencing a sibling field by
/// bare name (#59); callers intersect the result with the entity's declared
/// field names, so unrelated identifiers never widen the accessed set.
fn collect_idents_from_item<'a>(kind: &'a BlockItemKind, out: &mut HashSet<&'a str>) {
    match kind {
        BlockItemKind::Clause { value, .. }
        | BlockItemKind::Assignment { value, .. }
        | BlockItemKind::ParamAssignment { value, .. }
        | BlockItemKind::Let { value, .. }
        | BlockItemKind::PathAssignment { value, .. }
        | BlockItemKind::InvariantBlock { body: value, .. }
        | BlockItemKind::FieldWithWhen { value, .. } => collect_idents_from_expr(value, out),
        BlockItemKind::ForBlock { collection, filter, items, .. } => {
            collect_idents_from_expr(collection, out);
            if let Some(f) = filter {
                collect_idents_from_expr(f, out);
            }
            for item in items {
                collect_idents_from_item(&item.kind, out);
            }
        }
        BlockItemKind::IfBlock { branches, else_items } => {
            for b in branches {
                collect_idents_from_expr(&b.condition, out);
                for item in &b.items {
                    collect_idents_from_item(&item.kind, out);
                }
            }
            if let Some(items) = else_items {
                for item in items {
                    collect_idents_from_item(&item.kind, out);
                }
            }
        }
        _ => {}
    }
}

/// Collect bare identifier names referenced within an expression. A missed
/// variant only fails to credit a reference (an over-warn), never suppresses a
/// genuine one.
fn collect_idents_from_expr<'a>(expr: &'a Expr, out: &mut HashSet<&'a str>) {
    match expr {
        Expr::Ident(id) => {
            out.insert(&id.name);
        }
        Expr::MemberAccess { object, .. } | Expr::OptionalAccess { object, .. } => {
            collect_idents_from_expr(object, out);
        }
        Expr::Call { function, args, .. } => {
            collect_idents_from_expr(function, out);
            for a in args {
                match a {
                    CallArg::Positional(e) => collect_idents_from_expr(e, out),
                    CallArg::Named(n) => collect_idents_from_expr(&n.value, out),
                }
            }
        }
        Expr::BinaryOp { left, right, .. }
        | Expr::Comparison { left, right, .. }
        | Expr::LogicalOp { left, right, .. }
        | Expr::Pipe { left, right, .. }
        | Expr::NullCoalesce { left, right, .. } => {
            collect_idents_from_expr(left, out);
            collect_idents_from_expr(right, out);
        }
        Expr::Not { operand, .. }
        | Expr::Exists { operand, .. }
        | Expr::NotExists { operand, .. }
        | Expr::TypeOptional { inner: operand, .. } => {
            collect_idents_from_expr(operand, out);
        }
        Expr::In { element, collection, .. } | Expr::NotIn { element, collection, .. } => {
            collect_idents_from_expr(element, out);
            collect_idents_from_expr(collection, out);
        }
        Expr::Where { source, condition, .. }
        | Expr::With { source, predicate: condition, .. } => {
            collect_idents_from_expr(source, out);
            collect_idents_from_expr(condition, out);
        }
        Expr::WhenGuard { action, condition, .. } => {
            collect_idents_from_expr(action, out);
            collect_idents_from_expr(condition, out);
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_idents_from_expr(item, out);
            }
        }
        Expr::Binding { value, .. } | Expr::LetExpr { value, .. } => {
            collect_idents_from_expr(value, out)
        }
        Expr::Conditional { branches, else_body, .. } => {
            for b in branches {
                collect_idents_from_expr(&b.condition, out);
                collect_idents_from_expr(&b.body, out);
            }
            if let Some(body) = else_body {
                collect_idents_from_expr(body, out);
            }
        }
        Expr::For { collection, filter, body, .. } => {
            collect_idents_from_expr(collection, out);
            if let Some(f) = filter {
                collect_idents_from_expr(f, out);
            }
            collect_idents_from_expr(body, out);
        }
        Expr::Lambda { body, .. } => collect_idents_from_expr(body, out),
        Expr::TransitionsTo { subject, new_state, .. }
        | Expr::Becomes { subject, new_state, .. } => {
            collect_idents_from_expr(subject, out);
            collect_idents_from_expr(new_state, out);
        }
        Expr::SetLiteral { elements, .. } | Expr::ListLiteral { elements, .. } => {
            for e in elements {
                collect_idents_from_expr(e, out);
            }
        }
        Expr::ObjectLiteral { fields, .. } => {
            for f in fields {
                collect_idents_from_expr(&f.value, out);
            }
        }
        Expr::GenericType { name, args, .. } => {
            collect_idents_from_expr(name, out);
            for a in args {
                collect_idents_from_expr(a, out);
            }
        }
        Expr::ProjectionMap { source, .. } => collect_idents_from_expr(source, out),
        Expr::JoinLookup { entity, fields, .. } => {
            collect_idents_from_expr(entity, out);
            for f in fields {
                if let Some(v) = &f.value {
                    collect_idents_from_expr(v, out);
                }
            }
        }
        _ => {}
    }
}

/// Collect field names an expression references through a qualified access
/// `alias/Entity.field`. Alias-aware, unlike `collect_accessed_fields_from_expr`,
/// so a reference through a different alias contributes nothing (contributions
/// must stay alias-scoped for cross-module aggregation to be sound). Recurses
/// through the same expression shapes as the module-local collector.
fn collect_qualified_field_refs<'a>(expr: &'a Expr, alias: &str, out: &mut HashSet<&'a str>) {
    match expr {
        Expr::MemberAccess { object, field, .. } | Expr::OptionalAccess { object, field, .. } => {
            if let Expr::QualifiedName(q) = object.as_ref() {
                if q.qualifier.as_deref() == Some(alias) {
                    out.insert(&field.name);
                }
            }
            collect_qualified_field_refs(object, alias, out);
        }
        Expr::Call { function, args, .. } => {
            collect_qualified_field_refs(function, alias, out);
            for a in args {
                match a {
                    CallArg::Positional(e) => collect_qualified_field_refs(e, alias, out),
                    CallArg::Named(n) => collect_qualified_field_refs(&n.value, alias, out),
                }
            }
        }
        Expr::BinaryOp { left, right, .. }
        | Expr::Comparison { left, right, .. }
        | Expr::LogicalOp { left, right, .. }
        | Expr::Pipe { left, right, .. }
        | Expr::NullCoalesce { left, right, .. }
        | Expr::In { element: left, collection: right, .. }
        | Expr::NotIn { element: left, collection: right, .. } => {
            collect_qualified_field_refs(left, alias, out);
            collect_qualified_field_refs(right, alias, out);
        }
        Expr::Not { operand, .. }
        | Expr::Exists { operand, .. }
        | Expr::NotExists { operand, .. }
        | Expr::TypeOptional { inner: operand, .. } => {
            collect_qualified_field_refs(operand, alias, out);
        }
        Expr::Where { source, condition, .. }
        | Expr::With { source, predicate: condition, .. } => {
            collect_qualified_field_refs(source, alias, out);
            collect_qualified_field_refs(condition, alias, out);
        }
        Expr::WhenGuard { action, condition, .. } => {
            collect_qualified_field_refs(action, alias, out);
            collect_qualified_field_refs(condition, alias, out);
        }
        Expr::Binding { value, .. } | Expr::LetExpr { value, .. } | Expr::Lambda { body: value, .. } => {
            collect_qualified_field_refs(value, alias, out);
        }
        Expr::TransitionsTo { subject, new_state, .. }
        | Expr::Becomes { subject, new_state, .. } => {
            collect_qualified_field_refs(subject, alias, out);
            collect_qualified_field_refs(new_state, alias, out);
        }
        Expr::Conditional { branches, else_body, .. } => {
            for b in branches {
                collect_qualified_field_refs(&b.condition, alias, out);
                collect_qualified_field_refs(&b.body, alias, out);
            }
            if let Some(body) = else_body {
                collect_qualified_field_refs(body, alias, out);
            }
        }
        Expr::For { collection, filter, body, .. } => {
            collect_qualified_field_refs(collection, alias, out);
            if let Some(f) = filter {
                collect_qualified_field_refs(f, alias, out);
            }
            collect_qualified_field_refs(body, alias, out);
        }
        Expr::SetLiteral { elements, .. } | Expr::ListLiteral { elements, .. } => {
            for e in elements {
                collect_qualified_field_refs(e, alias, out);
            }
        }
        Expr::ObjectLiteral { fields, .. } => {
            for f in fields {
                collect_qualified_field_refs(&f.value, alias, out);
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_qualified_field_refs(item, alias, out);
            }
        }
        _ => {}
    }
}

fn collect_qualified_field_refs_from_item<'a>(
    kind: &'a BlockItemKind,
    alias: &str,
    out: &mut HashSet<&'a str>,
) {
    match kind {
        BlockItemKind::Clause { value, .. }
        | BlockItemKind::Assignment { value, .. }
        | BlockItemKind::ParamAssignment { value, .. }
        | BlockItemKind::Let { value, .. }
        | BlockItemKind::PathAssignment { value, .. }
        | BlockItemKind::InvariantBlock { body: value, .. }
        | BlockItemKind::FieldWithWhen { value, .. } => {
            collect_qualified_field_refs(value, alias, out);
        }
        BlockItemKind::ForBlock { collection, filter, items, .. } => {
            collect_qualified_field_refs(collection, alias, out);
            if let Some(f) = filter {
                collect_qualified_field_refs(f, alias, out);
            }
            for item in items {
                collect_qualified_field_refs_from_item(&item.kind, alias, out);
            }
        }
        BlockItemKind::IfBlock { branches, else_items } => {
            for b in branches {
                collect_qualified_field_refs(&b.condition, alias, out);
                for item in &b.items {
                    collect_qualified_field_refs_from_item(&item.kind, alias, out);
                }
            }
            if let Some(items) = else_items {
                for item in items {
                    collect_qualified_field_refs_from_item(&item.kind, alias, out);
                }
            }
        }
        _ => {}
    }
}

/// Fields read as `bound.field`, for names bound to an imported entity.
///
/// The bound-name counterpart of [`collect_qualified_field_refs`]: a rule that
/// writes `when: t: alias/Entity.created` reads the entity as `t.field` (#107),
/// and a surface that writes `context shelf: alias/Shelf` reads the
/// relationship as `shelf.copies`. The qualified spelling never appears.
fn collect_bound_field_refs<'a>(
    expr: &'a Expr,
    bound: &HashMap<&str, &str>,
    out: &mut HashSet<&'a str>,
) {
    if let Expr::MemberAccess { object, field, .. } | Expr::OptionalAccess { object, field, .. } =
        expr
    {
        if matches!(object.as_ref(), Expr::Ident(i) if bound.contains_key(i.name.as_str())) {
            out.insert(&field.name);
        }
    }
    walk_expr_children(expr, &mut |child| collect_bound_field_refs(child, bound, out));
}

fn collect_bound_field_refs_from_item<'a>(
    kind: &'a BlockItemKind,
    bound: &HashMap<&str, &str>,
    out: &mut HashSet<&'a str>,
) {
    match kind {
        BlockItemKind::Clause { value, .. }
        | BlockItemKind::Assignment { value, .. }
        | BlockItemKind::ParamAssignment { value, .. }
        | BlockItemKind::Let { value, .. }
        | BlockItemKind::PathAssignment { value, .. }
        | BlockItemKind::InvariantBlock { body: value, .. }
        | BlockItemKind::FieldWithWhen { value, .. } => {
            collect_bound_field_refs(value, bound, out);
        }
        BlockItemKind::ForBlock { collection, filter, items, .. } => {
            collect_bound_field_refs(collection, bound, out);
            if let Some(f) = filter {
                collect_bound_field_refs(f, bound, out);
            }
            for item in items {
                collect_bound_field_refs_from_item(&item.kind, bound, out);
            }
        }
        BlockItemKind::IfBlock { branches, else_items } => {
            for b in branches {
                collect_bound_field_refs(&b.condition, bound, out);
                for item in &b.items {
                    collect_bound_field_refs_from_item(&item.kind, bound, out);
                }
            }
            if let Some(items) = else_items {
                for item in items {
                    collect_bound_field_refs_from_item(&item.kind, bound, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_accessed_fields_from_item<'a>(kind: &'a BlockItemKind, out: &mut HashSet<&'a str>) {
    match kind {
        BlockItemKind::Clause { value, .. }
        | BlockItemKind::Assignment { value, .. }
        | BlockItemKind::ParamAssignment { value, .. }
        | BlockItemKind::Let { value, .. }
        | BlockItemKind::PathAssignment { value, .. }
        | BlockItemKind::InvariantBlock { body: value, .. }
        | BlockItemKind::FieldWithWhen { value, .. } => {
            collect_accessed_fields_from_expr(value, out);
        }
        BlockItemKind::ForBlock {
            collection,
            filter,
            items,
            ..
        } => {
            collect_accessed_fields_from_expr(collection, out);
            if let Some(f) = filter {
                collect_accessed_fields_from_expr(f, out);
            }
            for item in items {
                collect_accessed_fields_from_item(&item.kind, out);
            }
        }
        BlockItemKind::IfBlock {
            branches,
            else_items,
        } => {
            for b in branches {
                collect_accessed_fields_from_expr(&b.condition, out);
                for item in &b.items {
                    collect_accessed_fields_from_item(&item.kind, out);
                }
            }
            if let Some(items) = else_items {
                for item in items {
                    collect_accessed_fields_from_item(&item.kind, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_accessed_fields_from_expr<'a>(expr: &'a Expr, out: &mut HashSet<&'a str>) {
    match expr {
        Expr::MemberAccess { object, field, .. } | Expr::OptionalAccess { object, field, .. } => {
            out.insert(&field.name);
            collect_accessed_fields_from_expr(object, out);
        }
        Expr::Call { function, args, .. } => {
            collect_accessed_fields_from_expr(function, out);
            // A `.created(field: value)` call populates the named fields of the
            // entity being created, which references them (#60). The key names a
            // field; the value is an ordinary sub-expression.
            let is_created = matches!(
                function.as_ref(),
                Expr::MemberAccess { field, .. } if field.name == "created"
            );
            for a in args {
                match a {
                    CallArg::Positional(e) => collect_accessed_fields_from_expr(e, out),
                    CallArg::Named(n) => {
                        if is_created {
                            out.insert(&n.name.name);
                        }
                        collect_accessed_fields_from_expr(&n.value, out);
                    }
                }
            }
        }
        Expr::BinaryOp { left, right, .. }
        | Expr::Comparison { left, right, .. }
        | Expr::LogicalOp { left, right, .. }
        | Expr::Pipe { left, right, .. }
        | Expr::NullCoalesce { left, right, .. } => {
            collect_accessed_fields_from_expr(left, out);
            collect_accessed_fields_from_expr(right, out);
        }
        Expr::Not { operand, .. }
        | Expr::Exists { operand, .. }
        | Expr::NotExists { operand, .. }
        | Expr::TypeOptional { inner: operand, .. } => {
            collect_accessed_fields_from_expr(operand, out);
        }
        Expr::In { element, collection, .. } | Expr::NotIn { element, collection, .. } => {
            collect_accessed_fields_from_expr(element, out);
            collect_accessed_fields_from_expr(collection, out);
        }
        Expr::Where { source, condition, .. }
        | Expr::With {
            source,
            predicate: condition,
            ..
        } => {
            collect_accessed_fields_from_expr(source, out);
            collect_accessed_fields_from_expr(condition, out);
        }
        Expr::WhenGuard { action, condition, .. } => {
            collect_accessed_fields_from_expr(action, out);
            collect_accessed_fields_from_expr(condition, out);
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_accessed_fields_from_expr(item, out);
            }
        }
        Expr::Binding { value, .. } | Expr::LetExpr { value, .. } => {
            collect_accessed_fields_from_expr(value, out);
        }
        Expr::Conditional { branches, else_body, .. } => {
            for b in branches {
                collect_accessed_fields_from_expr(&b.condition, out);
                collect_accessed_fields_from_expr(&b.body, out);
            }
            if let Some(body) = else_body {
                collect_accessed_fields_from_expr(body, out);
            }
        }
        Expr::For { collection, filter, body, .. } => {
            collect_accessed_fields_from_expr(collection, out);
            if let Some(f) = filter {
                collect_accessed_fields_from_expr(f, out);
            }
            collect_accessed_fields_from_expr(body, out);
        }
        Expr::Lambda { body, .. } => {
            collect_accessed_fields_from_expr(body, out);
        }
        Expr::JoinLookup { entity, fields, .. } => {
            collect_accessed_fields_from_expr(entity, out);
            for f in fields {
                out.insert(&f.field.name);
                if let Some(v) = &f.value {
                    collect_accessed_fields_from_expr(v, out);
                }
            }
        }
        Expr::TransitionsTo { subject, new_state, .. }
        | Expr::Becomes { subject, new_state, .. } => {
            collect_accessed_fields_from_expr(subject, out);
            collect_accessed_fields_from_expr(new_state, out);
        }
        Expr::SetLiteral { elements, .. } | Expr::ListLiteral { elements, .. } => {
            for e in elements {
                collect_accessed_fields_from_expr(e, out);
            }
        }
        Expr::ObjectLiteral { fields, .. } => {
            for f in fields {
                collect_accessed_fields_from_expr(&f.value, out);
            }
        }
        Expr::GenericType { name, args, .. } => {
            collect_accessed_fields_from_expr(name, out);
            for a in args {
                collect_accessed_fields_from_expr(a, out);
            }
        }
        Expr::ProjectionMap { source, .. } => {
            collect_accessed_fields_from_expr(source, out);
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// 9. Unused entities
// ---------------------------------------------------------------------------


impl Ctx<'_> {
    fn check_unused_entities(&mut self) {
        let mut all_idents = self.collect_all_referenced_idents();
        // Names referenced by other modules via qualified names
        for name in self.external_refs {
            all_idents.insert(name.as_str());
        }
        // Entities that serve as variant bases are "used"
        for v in self.variants() {
            let base = expr_as_ident(&v.base).or_else(|| {
                if let Expr::JoinLookup { entity, .. } = &v.base {
                    expr_as_ident(entity)
                } else {
                    None
                }
            });
            if let Some(name) = base {
                all_idents.insert(name);
            }
        }
        let mut findings = Vec::new();

        for d in &self.module.declarations {
            let block = match d {
                Decl::Block(b)
                    if matches!(
                        b.kind,
                        BlockKind::Entity | BlockKind::ExternalEntity
                    ) =>
                {
                    b
                }
                _ => continue,
            };
            let name = match &block.name {
                Some(n) => n,
                None => continue,
            };
            // An entity iterated only through its collection (`for s in
            // Sequences`) is referenced by its plural (#111).
            let referenced = all_idents.contains(name.name.as_str())
                || entity_collection_names(&name.name)
                    .iter()
                    .any(|plural| all_idents.contains(plural.as_str()));
            if !referenced {
                findings.push(
                    Diagnostic::warning(
                        name.span,
                        format!(
                            "Entity '{}' is declared but not referenced elsewhere in this specification.",
                            name.name
                        ),
                    )
                    .with_code("allium.entity.unused"),
                );
            }
        }
        self.diagnostics.extend(findings);
    }

    fn check_unused_definitions(&mut self) {
        let mut all_idents = self.collect_all_referenced_idents();
        // Names referenced by other modules via qualified names
        for name in self.external_refs {
            all_idents.insert(name.as_str());
        }
        let mut findings = Vec::new();

        for d in &self.module.declarations {
            match d {
                Decl::Block(b) if b.kind == BlockKind::Value || b.kind == BlockKind::Enum => {
                    let name = match &b.name {
                        Some(n) => n,
                        None => continue,
                    };
                    if !all_idents.contains(name.name.as_str()) {
                        let kind = if b.kind == BlockKind::Enum { "Enum" } else { "Value" };
                        findings.push(
                            Diagnostic::warning(
                                name.span,
                                format!(
                                    "{kind} '{}' is declared but not referenced elsewhere.",
                                    name.name
                                ),
                            )
                            .with_code("allium.definition.unused"),
                        );
                    }
                }
                _ => {}
            }
        }
        self.diagnostics.extend(findings);
    }

    /// Collect all capitalised identifiers referenced in expressions across the module,
    /// excluding the declaration name positions themselves.
    fn collect_all_referenced_idents(&self) -> HashSet<&str> {
        collect_referenced_ident_nodes(self.module)
            .into_iter()
            .map(|id| id.name)
            .collect()
    }
}

fn collect_uppercase_idents_from_item<'a>(
    kind: &'a BlockItemKind,
    out: &mut Vec<ReferencedIdent<'a>>,
) {
    match kind {
        BlockItemKind::Clause { value, .. }
        | BlockItemKind::Assignment { value, .. }
        | BlockItemKind::ParamAssignment { value, .. }
        | BlockItemKind::Let { value, .. }
        | BlockItemKind::PathAssignment { value, .. }
        | BlockItemKind::InvariantBlock { body: value, .. }
        | BlockItemKind::FieldWithWhen { value, .. } => {
            collect_uppercase_idents_from_expr(value, out);
        }
        BlockItemKind::ForBlock {
            collection,
            filter,
            items,
            ..
        } => {
            collect_uppercase_idents_from_expr(collection, out);
            if let Some(f) = filter {
                collect_uppercase_idents_from_expr(f, out);
            }
            for item in items {
                collect_uppercase_idents_from_item(&item.kind, out);
            }
        }
        BlockItemKind::IfBlock {
            branches,
            else_items,
        } => {
            for b in branches {
                collect_uppercase_idents_from_expr(&b.condition, out);
                for item in &b.items {
                    collect_uppercase_idents_from_item(&item.kind, out);
                }
            }
            if let Some(items) = else_items {
                for item in items {
                    collect_uppercase_idents_from_item(&item.kind, out);
                }
            }
        }
        BlockItemKind::Signature { .. } => {
            for t in signature_types(kind) {
                collect_uppercase_idents_from_expr(t, out);
            }
        }
        BlockItemKind::ContractsClause { entries } => {
            for e in entries {
                // A qualified entry (`fulfils base/MyContract`) references the
                // imported module's contract, not a local declaration with the
                // same name — those are collected as qualified references.
                if e.qualifier.is_none() {
                    out.push(ReferencedIdent::unqualified(&e.name));
                }
            }
        }
        _ => {}
    }
}

fn collect_uppercase_idents_from_expr<'a>(expr: &'a Expr, out: &mut Vec<ReferencedIdent<'a>>) {
    match expr {
        Expr::Ident(id) if starts_uppercase(&id.name) => {
            out.push(ReferencedIdent::unqualified(id));
        }
        Expr::MemberAccess { object, .. } | Expr::OptionalAccess { object, .. } => {
            collect_uppercase_idents_from_expr(object, out);
        }
        Expr::Call { function, args, .. } => {
            collect_uppercase_idents_from_expr(function, out);
            for a in args {
                match a {
                    CallArg::Positional(e) => collect_uppercase_idents_from_expr(e, out),
                    CallArg::Named(n) => collect_uppercase_idents_from_expr(&n.value, out),
                }
            }
        }
        Expr::JoinLookup { entity, fields, .. } => {
            collect_uppercase_idents_from_expr(entity, out);
            for f in fields {
                if let Some(v) = &f.value {
                    collect_uppercase_idents_from_expr(v, out);
                }
            }
        }
        Expr::BinaryOp { left, right, .. }
        | Expr::Comparison { left, right, .. }
        | Expr::LogicalOp { left, right, .. }
        | Expr::Pipe { left, right, .. }
        | Expr::NullCoalesce { left, right, .. } => {
            collect_uppercase_idents_from_expr(left, out);
            collect_uppercase_idents_from_expr(right, out);
        }
        Expr::Not { operand, .. }
        | Expr::Exists { operand, .. }
        | Expr::NotExists { operand, .. }
        | Expr::TypeOptional { inner: operand, .. } => {
            collect_uppercase_idents_from_expr(operand, out);
        }
        Expr::In { element, collection, .. } | Expr::NotIn { element, collection, .. } => {
            collect_uppercase_idents_from_expr(element, out);
            collect_uppercase_idents_from_expr(collection, out);
        }
        Expr::Where { source, condition, .. }
        | Expr::With {
            source,
            predicate: condition,
            ..
        } => {
            collect_uppercase_idents_from_expr(source, out);
            collect_uppercase_idents_from_expr(condition, out);
        }
        Expr::WhenGuard { action, condition, .. } => {
            collect_uppercase_idents_from_expr(action, out);
            collect_uppercase_idents_from_expr(condition, out);
        }
        Expr::Binding { value, .. } | Expr::LetExpr { value, .. } => {
            collect_uppercase_idents_from_expr(value, out);
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_uppercase_idents_from_expr(item, out);
            }
        }
        Expr::Conditional { branches, else_body, .. } => {
            for b in branches {
                collect_uppercase_idents_from_expr(&b.condition, out);
                collect_uppercase_idents_from_expr(&b.body, out);
            }
            if let Some(body) = else_body {
                collect_uppercase_idents_from_expr(body, out);
            }
        }
        Expr::For { collection, filter, body, .. } => {
            collect_uppercase_idents_from_expr(collection, out);
            if let Some(f) = filter {
                collect_uppercase_idents_from_expr(f, out);
            }
            collect_uppercase_idents_from_expr(body, out);
        }
        Expr::Lambda { body, .. } => {
            collect_uppercase_idents_from_expr(body, out);
        }
        Expr::TransitionsTo { subject, new_state, .. }
        | Expr::Becomes { subject, new_state, .. } => {
            collect_uppercase_idents_from_expr(subject, out);
            collect_uppercase_idents_from_expr(new_state, out);
        }
        Expr::GenericType { name, args, .. } => {
            collect_uppercase_idents_from_expr(name, out);
            for a in args {
                collect_uppercase_idents_from_expr(a, out);
            }
        }
        Expr::SetLiteral { elements, .. } | Expr::ListLiteral { elements, .. } => {
            for e in elements {
                collect_uppercase_idents_from_expr(e, out);
            }
        }
        Expr::ObjectLiteral { fields, .. } => {
            for f in fields {
                collect_uppercase_idents_from_expr(&f.value, out);
            }
        }
        Expr::ProjectionMap { source, .. } => {
            collect_uppercase_idents_from_expr(source, out);
        }
        Expr::QualifiedName(q) => {
            out.push(ReferencedIdent {
                name: &q.name,
                span: q.span,
                qualified: q.qualifier.is_some(),
            });
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Cross-module qualified-name collection
// ---------------------------------------------------------------------------

/// Collect all qualified-name references (`qualifier/Name`) from a module.
///
/// Returns `(qualifier, name)` pairs. Used by multi-file checking to build the
/// cross-module reference map so that shared declarations are not flagged as
/// unused.
pub fn collect_qualified_references(module: &Module) -> Vec<(String, String)> {
    collect_qref_nodes(module)
        .into_iter()
        .map(|r| (r.qualifier.to_string(), r.name.to_string()))
        .collect()
}

/// Every qualified reference in a module, with spans. Backs both the
/// cross-module reference map and the undefined-import-alias check.
fn collect_qref_nodes(module: &Module) -> Vec<QRef<'_>> {
    let mut refs = Vec::new();
    for d in &module.declarations {
        match d {
            Decl::Block(b) => {
                for item in &b.items {
                    collect_qrefs_from_item(&item.kind, &mut refs);
                }
            }
            Decl::Variant(v) => {
                collect_qrefs_from_expr(&v.base, &mut refs);
                for item in &v.items {
                    collect_qrefs_from_item(&item.kind, &mut refs);
                }
            }
            Decl::Invariant(inv) => {
                collect_qrefs_from_expr(&inv.body, &mut refs);
            }
            Decl::Default(def) => {
                collect_qrefs_from_expr(&def.value, &mut refs);
            }
            Decl::Deferred(def) => {
                collect_qrefs_from_expr(&def.path, &mut refs);
            }
            // Use, OpenQuestion — no expressions that could hold qualified names.
            _ => {}
        }
    }
    refs
}

/// Collect all uppercase identifiers referenced in expressions across a module.
///
/// Used by multi-file checking to detect unqualified cross-module references:
/// a name like `InputPartition` used without a qualifier may resolve to an
/// imported module if it isn't declared locally.
pub fn collect_all_referenced_idents(module: &Module) -> HashSet<String> {
    collect_referenced_ident_nodes(module)
        .into_iter()
        .map(|id| id.name.to_string())
        .collect()
}

/// An uppercase identifier referenced in an expression, with its span and
/// whether the reference carried a `use` qualifier (`alias/Name`).
struct ReferencedIdent<'a> {
    name: &'a str,
    span: Span,
    /// `true` for the name part of a qualified reference. Qualified
    /// references still count as references (for unused tracking) but are
    /// never ambiguous — the qualifier names the source module.
    qualified: bool,
}

impl<'a> ReferencedIdent<'a> {
    fn unqualified(id: &'a Ident) -> Self {
        Self {
            name: &id.name,
            span: id.span,
            qualified: false,
        }
    }

    fn qualified(id: &'a Ident) -> Self {
        Self {
            name: &id.name,
            span: id.span,
            qualified: true,
        }
    }
}

/// Collect every uppercase identifier referenced in expressions across a
/// module, with spans, in declaration order. Backing walk for
/// [`collect_all_referenced_idents`] and the ambiguous-import check, which
/// needs reference-site spans and qualifier information.
fn collect_referenced_ident_nodes(module: &Module) -> Vec<ReferencedIdent<'_>> {
    let mut idents: Vec<ReferencedIdent<'_>> = Vec::new();
    for d in &module.declarations {
        match d {
            Decl::Block(b) => {
                for item in &b.items {
                    collect_uppercase_idents_from_item(&item.kind, &mut idents);
                }
            }
            Decl::Variant(v) => {
                if let Expr::Ident(id) = &v.base {
                    idents.push(ReferencedIdent::unqualified(id));
                }
                for item in &v.items {
                    collect_uppercase_idents_from_item(&item.kind, &mut idents);
                }
            }
            Decl::Invariant(inv) => {
                collect_uppercase_idents_from_expr(&inv.body, &mut idents);
            }
            Decl::Default(def) => {
                if let Some(tn) = &def.type_name {
                    // A qualified type (`default alias/Type x = ...`) names an
                    // entity from an imported module; mark it qualified so it
                    // resolves cross-module rather than being flagged as an
                    // undefined local type.
                    if def.type_alias.is_some() {
                        idents.push(ReferencedIdent::qualified(tn));
                    } else {
                        idents.push(ReferencedIdent::unqualified(tn));
                    }
                }
                collect_uppercase_idents_from_expr(&def.value, &mut idents);
            }
            _ => {}
        }
    }
    idents
}

/// Collect all type names declared by a module (entities, external entities,
/// values, enums, actors, contracts, variants).
///
/// Used by multi-file checking to determine which declarations from a target
/// module could be the resolution target for unqualified references in an
/// importing file.
pub fn collect_declared_names(module: &Module) -> HashSet<String> {
    let mut names = HashSet::new();
    for d in &module.declarations {
        match d {
            Decl::Block(b) => {
                if matches!(
                    b.kind,
                    BlockKind::Entity
                        | BlockKind::ExternalEntity
                        | BlockKind::Value
                        | BlockKind::Enum
                        | BlockKind::Actor
                        | BlockKind::Contract
                ) {
                    if let Some(n) = &b.name {
                        names.insert(n.name.clone());
                    }
                }
            }
            Decl::Variant(v) => {
                names.insert(v.name.name.clone());
            }
            _ => {}
        }
    }
    names
}

/// Collect the trigger names a module makes available to listeners: triggers
/// provided by its surfaces plus triggers emitted by its rules' ensures
/// clauses (the same sets the unreachable-trigger check consults locally).
///
/// Used by multi-file checking to build the per-alias trigger map that lets
/// `when: alias/Trigger(...)` subscriptions resolve across `use` imports.
pub fn collect_trigger_outputs(module: &Module) -> HashSet<String> {
    let mut names: HashSet<&str> = HashSet::new();
    for d in &module.declarations {
        let Decl::Block(b) = d else { continue };
        match b.kind {
            BlockKind::Surface => {
                for item in &b.items {
                    if let BlockItemKind::Clause { keyword, value } = &item.kind {
                        if keyword == "provides" {
                            collect_call_names(value, &mut names);
                        }
                    }
                }
            }
            BlockKind::Rule => {
                for item in &b.items {
                    collect_emitted_trigger_from_item(&item.kind, &mut names);
                }
            }
            _ => {}
        }
    }
    names.into_iter().map(str::to_string).collect()
}

/// Collect every name a module *offers* to importers: declared type names
/// (`collect_declared_names`), every trigger name it references — provided,
/// emitted (`collect_trigger_outputs`), or listened for in `when:` clauses —
/// its `deferred` declarations, its surface names (a `related:` entry in an
/// importing module links to them qualified, and any qualified reference to a
/// surface the module declares resolves), and `config` when it declares a
/// config block (the language reference's "Config parameter references" makes
/// `alias/config.param` a documented reference form, checker rule 46), with
/// each of its parameters as `config.<param>`.
/// Used by multi-file checking to validate a qualified reference `alias/Name`
/// against the aliased module — a name it never mentions is a resolution error
/// at the reference (#72, and the name-existence audit).
pub fn collect_referenced_trigger_names(module: &Module) -> HashSet<String> {
    let mut names = collect_trigger_outputs(module);
    names.extend(collect_declared_names(module));
    for d in &module.declarations {
        match d {
            // A deferred declaration offers its root name (`deferred Foo` and
            // `deferred Foo.bar` both offer `Foo`). A deferred declared
            // against another module's alias (`deferred other/Foo`) names a
            // construct that module owns, not a local offering —
            // extract_leading_ident returns None for qualified paths.
            Decl::Deferred(def) => {
                if let Some(id) = extract_leading_ident(&def.path) {
                    names.insert(id.name.clone());
                }
            }
            // Each parameter is offered as `config.<param>`, so that the field of
            // a qualified `alias/config.param` can be resolved too. The dot keeps
            // these entries apart from every declared or referenced name.
            // A default instance is a lowercase name the module offers
            // (`alias/name`).
            Decl::Default(def) => {
                names.insert(def.name.name.clone());
            }
            Decl::Block(b) if b.kind == BlockKind::Config => {
                names.insert("config".to_string());
                for item in &b.items {
                    if let BlockItemKind::Assignment { name, .. } = &item.kind {
                        names.insert(format!("config.{}", name.name));
                    }
                }
            }
            // A surface is a navigation target: an importing module's
            // `related:` entry links to it qualified (`alias/Surface(expr)`),
            // and any qualified reference to a surface the module declares
            // resolves — membership is a name-existence check, not a kind
            // check.
            Decl::Block(b) if b.kind == BlockKind::Surface => {
                if let Some(n) = &b.name {
                    names.insert(n.name.clone());
                }
            }
            Decl::Block(b) if b.kind == BlockKind::Rule => {
                for item in &b.items {
                    if let BlockItemKind::Clause { keyword, value } = &item.kind {
                        if keyword == "when" {
                            for tref in extract_trigger_refs(value) {
                                names.insert(tref.name.to_string());
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    names
}

/// Collect the contributions `importer` makes to `imported` through the given
/// `use` alias. Only qualified references using `alias` are considered, so an
/// unrelated co-supplied file contributes nothing. Statuses and transitions are
/// filtered to values `imported` actually declares.
pub fn collect_reverse_contributions<'a>(
    importer: &'a Module,
    alias: &str,
    imported: &'a Module,
) -> ReverseContributions {
    let mut out = ReverseContributions::default();

    // Status values the imported module declares, per entity.
    let imported_info = EntityInfo::from_module(imported);
    let status_by_entity = imported_info.status_by_entity();

    // Command → positional parameter entity types. Three sources contribute a
    // parameter typed to a status-bearing imported entity:
    //   - the imported module's surface `provides:` (`Trigger(b: Entity)`),
    //     typing a binding the importer subscribes to across the boundary;
    //   - the importer's OWN surface `provides:`, where a parameter is typed to
    //     a qualified imported entity inline or via a `context` binding (#65); and
    //   - the imported module's rule emissions (`ensures: Event(p: b)`), where
    //     the emitting rule's own trigger types `b` (#77).
    let mut command_param_types: HashMap<&str, Vec<Option<&str>>> = HashMap::new();
    for b in module_blocks(imported, BlockKind::Surface) {
        for item in &b.items {
            if let BlockItemKind::Clause { keyword, value } = &item.kind {
                if keyword == "provides" {
                    collect_command_param_types(value, &status_by_entity, &mut command_param_types);
                }
            }
        }
    }
    collect_importer_command_param_types(
        importer, alias, &status_by_entity, &mut command_param_types,
    );
    collect_emitted_event_param_types(imported, &status_by_entity, &mut command_param_types);

    // 1. Provided triggers: `provides: alias/Trigger(...)` in importer surfaces.
    for b in module_blocks(importer, BlockKind::Surface) {
        for item in &b.items {
            if let BlockItemKind::Clause { keyword, value } = &item.kind {
                if keyword == "provides" {
                    collect_qualified_trigger_calls(value, alias, &mut out.provided_triggers);
                }
            }
        }
    }

    // 2 & 3. Qualified creation and witnessed transitions from importer rules.
    // Descend into `if`/`else` and `for` bodies so a creation nested in a branch
    // is seen, not just top-level ensures (the #58 traversal fix).
    for rule in module_blocks(importer, BlockKind::Rule) {
        for_each_rule_clause(&rule.items, &mut |keyword, value| {
            if keyword == "ensures" {
                collect_qualified_created(value, alias, &status_by_entity, &mut out.assigned_statuses);
                collect_qualified_trigger_calls(value, alias, &mut out.emitted_triggers);
            }
        });
        collect_witnessed_transition(
            rule, alias, &command_param_types, &status_by_entity, &mut out,
        );
    }

    // Fields the importer references through this alias, credited so the
    // imported module does not report a field as unused when its only reference
    // lives across the boundary. Two spellings reach the same field:
    // `alias/Entity.field`, and `binding.field` where the binding was typed to
    // an imported entity.
    let mut imported_field_names: HashSet<&str> = HashSet::new();
    let mut imported_entities: HashSet<&str> = HashSet::new();
    for entity in module_blocks(imported, BlockKind::Entity)
        .chain(module_blocks(imported, BlockKind::ExternalEntity))
    {
        if let Some(n) = &entity.name {
            imported_entities.insert(&n.name);
        }
        for item in &entity.items {
            if let BlockItemKind::Assignment { name, .. }
            | BlockItemKind::FieldWithWhen { name, .. } = &item.kind
            {
                imported_field_names.insert(&name.name);
            }
        }
    }
    if !imported_field_names.is_empty() {
        let mut refs: HashSet<&str> = HashSet::new();
        for block in &importer.declarations {
            if let Decl::Block(b) = block {
                for item in &b.items {
                    collect_qualified_field_refs_from_item(&item.kind, alias, &mut refs);
                }
            }
        }

        // Every imported entity, in the shape the binding-type helpers take.
        // They read this map for membership only, so passing all the entities
        // rather than `status_by_entity`'s status-bearing ones types a binding
        // whatever the entity's lifecycle — which is what a field read wants,
        // and what a lifecycle check deliberately does not.
        let entity_names: HashMap<&str, HashSet<&str>> =
            module_blocks(imported, BlockKind::Entity)
                .chain(module_blocks(imported, BlockKind::ExternalEntity))
                .filter_map(|e| e.name.as_ref().map(|n| (n.name.as_str(), HashSet::new())))
                .collect();

        // A trigger's parameters, typed from the surface that provides it, so a
        // rule subscribing to that trigger knows which of its bindings is an
        // imported entity. The same table `command_param_types` holds above,
        // built over every entity rather than the status-bearing ones.
        let mut param_types: HashMap<&str, Vec<Option<&str>>> = HashMap::new();
        collect_importer_command_param_types(importer, alias, &entity_names, &mut param_types);

        // A surface reads through the name its own `context`/`facing` bound.
        for surface in module_blocks(importer, BlockKind::Surface) {
            let mut bound: HashMap<&str, &str> = HashMap::new();
            for item in &surface.items {
                if let BlockItemKind::Clause { keyword, value } = &item.kind {
                    if keyword == "context" || keyword == "facing" {
                        qualified_context_binding(value, alias, &entity_names, &mut bound);
                    }
                }
            }
            if bound.is_empty() {
                continue;
            }
            for item in &surface.items {
                collect_bound_field_refs_from_item(&item.kind, &bound, &mut refs);
            }
        }

        // A rule reads through the name its trigger bound: a parameter typed by
        // the surface that provides the trigger, or the binding of a lifecycle
        // trigger (`when: t: alias/Entity.created`, then `t.field`) (#107).
        for rule in module_blocks(importer, BlockKind::Rule) {
            let mut bound = rule_trigger_bindings(rule, alias, &param_types);
            bound.extend(lifecycle_trigger_bindings(rule, alias, &imported_entities));
            if bound.is_empty() {
                continue;
            }
            for item in &rule.items {
                collect_bound_field_refs_from_item(&item.kind, &bound, &mut refs);
            }
        }

        for f in refs {
            if imported_field_names.contains(f) {
                out.referenced_fields.insert(f.to_string());
            }
        }
    }


    out
}

/// Entity/surface/rule blocks of a given kind, as a free function (the `Ctx`
/// method equivalent, for use before a `Ctx` exists).
fn module_blocks(module: &Module, kind: BlockKind) -> impl Iterator<Item = &BlockDecl> {
    module.declarations.iter().filter_map(move |d| match d {
        Decl::Block(b) if b.kind == kind => Some(b),
        _ => None,
    })
}

/// Collect trigger names named by qualified `alias/Trigger(...)` calls in an
/// importer's surface `provides:` or rule `ensures:`, descending into blocks,
/// guards, conditionals and `for` bodies.
fn collect_qualified_trigger_calls(expr: &Expr, alias: &str, out: &mut HashSet<String>) {
    match expr {
        Expr::Call { function, .. } => {
            if let Expr::QualifiedName(q) = function.as_ref() {
                if q.qualifier.as_deref() == Some(alias) && starts_uppercase(&q.name) {
                    out.insert(q.name.clone());
                }
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_qualified_trigger_calls(item, alias, out);
            }
        }
        Expr::WhenGuard { action, .. } => collect_qualified_trigger_calls(action, alias, out),
        Expr::Conditional { branches, else_body, .. } => {
            for b in branches {
                collect_qualified_trigger_calls(&b.body, alias, out);
            }
            if let Some(body) = else_body {
                collect_qualified_trigger_calls(body, alias, out);
            }
        }
        Expr::For { body, .. } => collect_qualified_trigger_calls(body, alias, out),
        _ => {}
    }
}


/// Augment `out` with the importer's own surface `provides:` parameter types,
/// where a parameter is typed to a status-bearing imported entity — inline
/// (`Trigger(p: alias/Entity)`) or through a surface `context p: alias/Entity`
/// binding. Lets an importer that owns a trigger still be recognised as
/// operating on the imported entity (#65).
fn collect_importer_command_param_types<'a>(
    importer: &'a Module,
    alias: &str,
    status_by_entity: &HashMap<&'a str, HashSet<&'a str>>,
    out: &mut HashMap<&'a str, Vec<Option<&'a str>>>,
) {
    for surface in module_blocks(importer, BlockKind::Surface) {
        // Surface bindings (context/facing) typed to a qualified imported entity.
        let mut context_types: HashMap<&str, &str> = HashMap::new();
        for item in &surface.items {
            if let BlockItemKind::Clause { keyword, value } = &item.kind {
                if keyword == "context" || keyword == "facing" {
                    qualified_context_binding(value, alias, status_by_entity, &mut context_types);
                }
            }
        }
        for item in &surface.items {
            if let BlockItemKind::Clause { keyword, value } = &item.kind {
                if keyword == "provides" {
                    collect_provides_param_types(
                        value, alias, &context_types, status_by_entity, out,
                    );
                }
            }
        }
    }
}

/// Add rule-emitted events as a binding-type source (#77). For an imported rule
/// `ensures: Event(param: b)`, the event's parameter takes the type the emitting
/// rule's own trigger gives `b`, mapped positionally so a positional subscriber
/// binding resolves. This lets a consumer subscribing to a rule-emitted event
/// across a module boundary type its binding.
/// Type an emitting rule's bindings from its `requires`/`ensures`
/// `binding.status = value` equations, mirroring the consumer-side
/// `resolve_binding_entity_from_status` fallbacks (case-insensitive entity match
/// and unique status-target inference). Without this, a producer rule whose
/// binding is typed only by status equations — not a transition trigger or a
/// surface parameter — contributes no payload type across a module boundary, so
/// a lifecycle whose exit it witnesses is falsely reported as a dead end.
fn augment_binding_types_from_status<'a>(
    rule: &'a BlockDecl,
    status_by_entity: &HashMap<&'a str, HashSet<&'a str>>,
    binding_types: &mut HashMap<&'a str, &'a str>,
) {
    let status_values: HashMap<&str, (HashSet<&str>, Vec<&Ident>)> = status_by_entity
        .iter()
        .map(|(k, v)| (*k, (v.clone(), Vec::new())))
        .collect();
    let mut pairs: Vec<(&str, &str)> = Vec::new();
    for_each_rule_clause(&rule.items, &mut |keyword, value| {
        if keyword == "requires" || keyword == "ensures" {
            collect_status_equations(value, &mut pairs);
        }
    });
    for (binding, target) in pairs {
        if binding_types.contains_key(binding) {
            continue;
        }
        if let Some(entity) =
            resolve_binding_entity_from_status(binding, Some(target), binding_types, &status_values)
        {
            binding_types.insert(binding, entity);
        }
    }
}

/// Collect `binding.status = value` equations from an expression as
/// (binding, value) pairs, recursing through blocks and conditionals.
fn collect_status_equations<'a>(expr: &'a Expr, out: &mut Vec<(&'a str, &'a str)>) {
    match expr {
        Expr::Comparison { left, op: ComparisonOp::Eq, right, .. } => {
            if let (Some((binding, "status")), Some(target)) =
                (expr_as_member_access(left), expr_as_ident(right))
            {
                out.push((binding, target));
            }
        }
        Expr::LogicalOp { left, right, .. } => {
            collect_status_equations(left, out);
            collect_status_equations(right, out);
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_status_equations(item, out);
            }
        }
        Expr::Conditional { branches, else_body, .. } => {
            for b in branches {
                collect_status_equations(&b.body, out);
            }
            if let Some(body) = else_body {
                collect_status_equations(body, out);
            }
        }
        _ => {}
    }
}

fn collect_emitted_event_param_types<'a>(
    imported: &'a Module,
    status_by_entity: &HashMap<&'a str, HashSet<&'a str>>,
    out: &mut HashMap<&'a str, Vec<Option<&'a str>>>,
) {
    // The emitting rule's binding may be typed by the imported module's own
    // surface `provides:` parameters, not only by a transition trigger — so type
    // it the same way the local pass does, from those parameters (else the
    // emission carries no type across the split).
    let mut surface_params: HashMap<&str, Vec<Option<&str>>> = HashMap::new();
    for surface in module_blocks(imported, BlockKind::Surface) {
        for item in &surface.items {
            if let BlockItemKind::Clause { keyword, value } = &item.kind {
                if keyword == "provides" {
                    collect_command_param_types(value, status_by_entity, &mut surface_params);
                }
            }
        }
    }
    for rule in module_blocks(imported, BlockKind::Rule) {
        let mut binding_types = collect_rule_binding_types(rule, status_by_entity);
        augment_binding_types_from_commands(rule, &surface_params, &mut binding_types);
        augment_binding_types_from_status(rule, status_by_entity, &mut binding_types);
        if binding_types.is_empty() {
            continue;
        }
        for_each_rule_clause(&rule.items, &mut |keyword, value| {
            if keyword == "ensures" {
                collect_emission_param_types(value, &binding_types, out);
            }
        });
    }
}

/// From an `ensures:` value, record each leading `Event(args)` emission's
/// positional parameter types, resolved from the emitting rule's binding types.
fn collect_emission_param_types<'a>(
    expr: &'a Expr,
    binding_types: &HashMap<&'a str, &'a str>,
    out: &mut HashMap<&'a str, Vec<Option<&'a str>>>,
) {
    match expr {
        Expr::Call { function, args, .. } => {
            if let Expr::Ident(event) = function.as_ref() {
                let params: Vec<Option<&str>> = args
                    .iter()
                    .map(|arg| {
                        let val = match arg {
                            CallArg::Named(n) => &n.value,
                            CallArg::Positional(e) => e,
                        };
                        match val {
                            Expr::Ident(v) => binding_types.get(v.name.as_str()).copied(),
                            _ => None,
                        }
                    })
                    .collect();
                if params.iter().any(Option::is_some) {
                    out.entry(&event.name).or_insert(params);
                }
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_emission_param_types(item, binding_types, out);
            }
        }
        Expr::Conditional { branches, else_body, .. } => {
            for b in branches {
                collect_emission_param_types(&b.body, binding_types, out);
            }
            if let Some(body) = else_body {
                collect_emission_param_types(body, binding_types, out);
            }
        }
        _ => {}
    }
}

/// Record a surface `context`/`facing` binding typed to a qualified imported
/// entity: `name: alias/Entity` maps `name` to the imported entity.
/// Peel transparent type-refinement wrappers so a resolver sees the underlying
/// type expression. A binding's declared type may be refined with `where`
/// (`Expr::Where`) or `with` (`Expr::With`), or marked optional (`Expr::TypeOptional`);
/// none of these change which entity the binding refers to. Any resolver that
/// matches `QualifiedName`/`Ident` to type a binding must unwrap first, or a
/// refined type silently fails to resolve (the #76 family). One helper so the
/// unwrap can't be applied at one site and forgotten at its siblings.
fn unwrap_type_refinement(expr: &Expr) -> &Expr {
    let mut cur = expr;
    loop {
        cur = match cur {
            Expr::Where { source, .. } | Expr::With { source, .. } => source,
            Expr::TypeOptional { inner, .. } => inner,
            other => return other,
        };
    }
}

fn qualified_context_binding<'a>(
    expr: &'a Expr,
    alias: &str,
    status_by_entity: &HashMap<&'a str, HashSet<&'a str>>,
    out: &mut HashMap<&'a str, &'a str>,
) {
    match expr {
        Expr::Binding { name, value, .. } => {
            // `context b: alias/E where …` (and `with …`, and `alias/E?`) must
            // type `b` exactly as the bare `context b: alias/E` does (#76 family).
            let type_expr = unwrap_type_refinement(value.as_ref());
            if let Expr::QualifiedName(q) = type_expr {
                if q.qualifier.as_deref() == Some(alias) {
                    if let Some((entity, _)) = status_by_entity.get_key_value(q.name.as_str()) {
                        out.insert(&name.name, entity);
                    }
                }
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                qualified_context_binding(item, alias, status_by_entity, out);
            }
        }
        _ => {}
    }
}

/// Map an importer surface's provided-trigger parameters to imported entities,
/// via inline qualified annotations or the surface's context bindings.
fn collect_provides_param_types<'a>(
    expr: &'a Expr,
    alias: &str,
    context_types: &HashMap<&'a str, &'a str>,
    status_by_entity: &HashMap<&'a str, HashSet<&'a str>>,
    out: &mut HashMap<&'a str, Vec<Option<&'a str>>>,
) {
    match expr {
        Expr::Call { function, args, .. } => {
            if let Expr::Ident(fn_name) = function.as_ref() {
                let params: Vec<Option<&str>> = args
                    .iter()
                    .map(|arg| match arg {
                        CallArg::Positional(Expr::Ident(id)) => {
                            context_types.get(id.name.as_str()).copied()
                        }
                        CallArg::Named(n) => match unwrap_type_refinement(&n.value) {
                            Expr::QualifiedName(q) if q.qualifier.as_deref() == Some(alias) => {
                                status_by_entity.get_key_value(q.name.as_str()).map(|(k, _)| *k)
                            }
                            Expr::Ident(v) => context_types.get(v.name.as_str()).copied(),
                            _ => None,
                        },
                        _ => None,
                    })
                    .collect();
                if params.iter().any(Option::is_some) {
                    out.insert(&fn_name.name, params);
                }
            }
        }
        Expr::WhenGuard { action, .. } => {
            collect_provides_param_types(action, alias, context_types, status_by_entity, out)
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_provides_param_types(item, alias, context_types, status_by_entity, out);
            }
        }
        Expr::Conditional { branches, else_body, .. } => {
            for b in branches {
                collect_provides_param_types(&b.body, alias, context_types, status_by_entity, out);
            }
            if let Some(body) = else_body {
                collect_provides_param_types(body, alias, context_types, status_by_entity, out);
            }
        }
        Expr::For { body, .. } => {
            collect_provides_param_types(body, alias, context_types, status_by_entity, out)
        }
        _ => {}
    }
}

/// Collect status assignments from qualified `alias/Entity.created(status: X)`
/// calls, filtered to declared status values.
fn collect_qualified_created(
    expr: &Expr,
    alias: &str,
    status_by_entity: &HashMap<&str, HashSet<&str>>,
    out: &mut HashMap<String, HashSet<String>>,
) {
    match expr {
        Expr::Call { function, args, .. } => {
            if let Expr::MemberAccess { object, field, .. } = function.as_ref() {
                if field.name == "created" {
                    if let Expr::QualifiedName(q) = object.as_ref() {
                        if q.qualifier.as_deref() == Some(alias) {
                            if let Some(statuses) = status_by_entity.get(q.name.as_str()) {
                                for arg in args {
                                    if let CallArg::Named(named) = arg {
                                        if named.name.name == "status" {
                                            if let Expr::Ident(val) = &named.value {
                                                if statuses.contains(val.name.as_str()) {
                                                    out.entry(q.name.clone())
                                                        .or_default()
                                                        .insert(val.name.clone());
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_qualified_created(item, alias, status_by_entity, out);
            }
        }
        Expr::Conditional { branches, else_body, .. } => {
            for b in branches {
                collect_qualified_created(&b.body, alias, status_by_entity, out);
            }
            if let Some(body) = else_body {
                collect_qualified_created(body, alias, status_by_entity, out);
            }
        }
        _ => {}
    }
}

/// From an importer rule that mutates the status of a binding typed to an
/// imported entity, record the witnessed transition and its target assignment
/// against that entity.
///
/// The binding's imported-entity type is resolved from any of: a qualified
/// command subscription (`when: alias/Trigger(binding)`) via the imported
/// surface's parameters; a `becomes`/`transitions_to` transition trigger whose
/// qualified subject types the binding directly; or a local trigger the
/// importer owns whose parameters its own surface typed to a qualified imported
/// entity (`context t: alias/Entity`, then `provides: LocalTrigger(t)`, #65).
/// Rule bindings typed to an imported entity by the trigger the rule subscribes
/// to, mapped positionally against `param_types`.
///
/// The same resolution [`collect_witnessed_transition`] does for its own
/// `when:` clause, over a parameter table built for every imported entity
/// rather than the status-bearing ones. A qualified `alias/Trigger` names an
/// imported trigger; a bare `Trigger` names one the importer owns whose
/// parameters its surface typed to an imported entity (#65).
fn rule_trigger_bindings<'a>(
    rule: &'a BlockDecl,
    alias: &str,
    param_types: &HashMap<&'a str, Vec<Option<&'a str>>>,
) -> HashMap<&'a str, &'a str> {
    let mut bound: HashMap<&str, &str> = HashMap::new();
    for item in &rule.items {
        let BlockItemKind::Clause { keyword, value } = &item.kind else {
            continue;
        };
        if keyword != "when" {
            continue;
        }
        let Expr::Call { function, args, .. } = value else {
            continue;
        };
        let trigger_name = match function.as_ref() {
            Expr::QualifiedName(q) if q.qualifier.as_deref() == Some(alias) => Some(&q.name),
            Expr::Ident(id) => Some(&id.name),
            _ => None,
        };
        let Some(name) = trigger_name else { continue };
        let Some(params) = param_types.get(name.as_str()) else {
            continue;
        };
        for (arg, param) in args.iter().zip(params) {
            if let (CallArg::Positional(Expr::Ident(b)), Some(entity)) = (arg, param) {
                bound.insert(b.name.as_str(), entity);
            }
        }
    }
    bound
}


fn collect_witnessed_transition(
    rule: &BlockDecl,
    alias: &str,
    command_param_types: &HashMap<&str, Vec<Option<&str>>>,
    status_by_entity: &HashMap<&str, HashSet<&str>>,
    out: &mut ReverseContributions,
) {
    // binding → imported entity. Two subscription forms are recognised:
    //   - a command subscription `when: alias/Trigger(binding)`, typed from the
    //     imported surface's declared parameter types; and
    //   - a transition trigger `when: b: alias/Entity.status becomes state`,
    //     whose qualified subject types the binding directly and whose target
    //     state pins the transition's source.
    let mut binding_entity: HashMap<&str, &str> = HashMap::new();
    let mut trigger_source: HashMap<&str, &str> = HashMap::new();
    for item in &rule.items {
        let BlockItemKind::Clause { keyword, value } = &item.kind else {
            continue;
        };
        if keyword != "when" {
            continue;
        }
        match value {
            Expr::Call { function, args, .. } => {
                // Resolve the subscribed trigger's parameter types. A qualified
                // `alias/Trigger` names an imported trigger; a bare `Trigger`
                // names a local one the importer owns but whose parameters the
                // importer's surface typed to an imported entity (#65). Either
                // way the type table is keyed by the bare trigger name.
                let trigger_name = match function.as_ref() {
                    Expr::QualifiedName(q) if q.qualifier.as_deref() == Some(alias) => Some(&q.name),
                    Expr::Ident(id) => Some(&id.name),
                    _ => None,
                };
                if let Some(name) = trigger_name {
                    if let Some(params) = command_param_types.get(name.as_str()) {
                        for (arg, param) in args.iter().zip(params) {
                            if let (CallArg::Positional(Expr::Ident(b)), Some(entity)) = (arg, param)
                            {
                                binding_entity.insert(b.name.as_str(), entity);
                            }
                        }
                    }
                }
            }
            Expr::Binding { name, value: inner, .. } => {
                if let Some((entity, source)) =
                    qualified_transition_trigger(inner, alias, status_by_entity)
                {
                    binding_entity.insert(name.name.as_str(), entity);
                    trigger_source.insert(name.name.as_str(), source);
                } else if let Some(entity) =
                    qualified_temporal_trigger_entity(inner, alias, status_by_entity)
                {
                    // Temporal/relational trigger: type the binding, but let the
                    // `requires` clause supply the `from` (no implicit source).
                    binding_entity.insert(name.name.as_str(), entity);
                }
            }
            _ => {}
        }
    }
    if binding_entity.is_empty() {
        return;
    }

    // requires: binding.status = from ; ensures: binding.status = to. A
    // transition trigger contributes its target state as an implicit `from`.
    let mut froms: HashMap<&str, HashSet<&str>> = HashMap::new();
    let mut tos: HashMap<&str, HashSet<&str>> = HashMap::new();
    for (binding, source) in &trigger_source {
        froms.entry(binding).or_default().insert(source);
    }
    // Descend into `if`/`else` and `for` bodies so a guard or assignment nested
    // in a branch is seen, not just top-level clauses (the #58 traversal fix,
    // applied here in the reverse channel).
    for_each_rule_clause(&rule.items, &mut |keyword, value| {
        let target = match keyword {
            "requires" => &mut froms,
            "ensures" => &mut tos,
            _ => return,
        };
        collect_binding_status_eq(value, &mut |binding, status| {
            target.entry(binding).or_default().insert(status);
        });
    });

    for (binding, entity) in &binding_entity {
        let Some(valid) = status_by_entity.get(*entity) else {
            continue;
        };
        let Some(to_set) = tos.get(binding) else {
            continue;
        };
        for to in to_set {
            if !valid.contains(to) {
                continue;
            }
            out.assigned_statuses
                .entry((*entity).to_string())
                .or_default()
                .insert((*to).to_string());
            if let Some(from_set) = froms.get(binding) {
                for from in from_set {
                    if valid.contains(from) {
                        out.witnessed_transitions
                            .entry((*entity).to_string())
                            .or_default()
                            .insert(((*from).to_string(), (*to).to_string()));
                    }
                }
            }
        }
    }
}

/// Rule bindings typed to an imported entity by a lifecycle trigger on it:
/// `when: t: alias/Entity.created`, `t: alias/Entity.field becomes v`,
/// `t: alias/Entity.status transitions_to s`, or a temporal
/// `t: alias/Entity.field <= now` (also under an offset, `+ 48.hours`). Maps
/// each binding to the entity, for any entity the imported module declares —
/// a field read is worth crediting whatever the entity's lifecycle, so unlike
/// [`collect_witnessed_transition`] this does not require a status field
/// (#107).
fn lifecycle_trigger_bindings<'a>(
    rule: &'a BlockDecl,
    alias: &str,
    imported_entities: &HashSet<&'a str>,
) -> HashMap<&'a str, &'a str> {
    // The entity a lifecycle trigger observes through its `alias/Entity.member`
    // subject: directly (`.created`), under `becomes`/`transitions_to`, or on
    // either side of a temporal comparison, also under an offset.
    fn subject_entity<'a>(e: &'a Expr, alias: &str) -> Option<&'a str> {
        match e {
            Expr::Becomes { subject, .. } | Expr::TransitionsTo { subject, .. } => {
                subject_entity(subject, alias)
            }
            Expr::Comparison { left, right, .. } | Expr::BinaryOp { left, right, .. } => {
                subject_entity(left, alias).or_else(|| subject_entity(right, alias))
            }
            _ => qualified_member_entity(e, alias),
        }
    }
    let mut bound: HashMap<&str, &str> = HashMap::new();
    for item in &rule.items {
        let BlockItemKind::Clause { keyword, value } = &item.kind else {
            continue;
        };
        if keyword != "when" {
            continue;
        }
        let Expr::Binding { name, value, .. } = value else {
            continue;
        };
        if let Some(entity) =
            subject_entity(value, alias).and_then(|n| imported_entities.get(n).copied())
        {
            bound.insert(name.name.as_str(), entity);
        }
    }
    bound
}

/// The bare entity name of an `alias/Entity.member` access through `alias`.
fn qualified_member_entity<'a>(e: &'a Expr, alias: &str) -> Option<&'a str> {
    let Expr::MemberAccess { object, .. } = e else {
        return None;
    };
    let Expr::QualifiedName(q) = object.as_ref() else {
        return None;
    };
    (q.qualifier.as_deref() == Some(alias)).then_some(q.name.as_str())
}

/// Decode a transition-trigger clause value `alias/Entity.status becomes state`
/// (or `transitions_to`). Returns the imported entity and the target state,
/// which is the source state of the transition the rule then witnesses. `None`
/// unless the subject is qualified with `alias` and names a status-bearing
/// imported entity whose declared values include the state.
fn qualified_transition_trigger<'a>(
    expr: &'a Expr,
    alias: &str,
    status_by_entity: &HashMap<&'a str, HashSet<&'a str>>,
) -> Option<(&'a str, &'a str)> {
    let (subject, new_state) = match expr {
        Expr::Becomes { subject, new_state, .. }
        | Expr::TransitionsTo { subject, new_state, .. } => (subject.as_ref(), new_state.as_ref()),
        _ => return None,
    };
    let Expr::MemberAccess { object, field, .. } = subject else {
        return None;
    };
    if field.name != "status" {
        return None;
    }
    let Expr::QualifiedName(q) = object.as_ref() else {
        return None;
    };
    if q.qualifier.as_deref() != Some(alias) {
        return None;
    }
    let (entity, values) = status_by_entity.get_key_value(q.name.as_str())?;
    let source = expr_as_ident(new_state)?;
    if !values.contains(source) {
        return None;
    }
    Some((*entity, source))
}

/// Resolve the imported entity that a temporal or relational trigger observes,
/// e.g. `m: alias/E.expires_at <= now`. Unlike `becomes`/`transitions_to`, such a
/// trigger carries no implicit `from` state, so the binding is typed but no source
/// status is contributed; the rule's `requires` clause supplies the `from`. Without
/// this, a temporal-triggered transition over an imported entity is never credited
/// back across the split, so the imported entity looks stuck (false `deadlock`,
/// `noExit`, `unreachableValue`).
fn qualified_temporal_trigger_entity<'a>(
    expr: &'a Expr,
    alias: &str,
    status_by_entity: &HashMap<&'a str, HashSet<&'a str>>,
) -> Option<&'a str> {
    fn member_entity<'a>(
        e: &'a Expr,
        alias: &str,
        status_by_entity: &HashMap<&'a str, HashSet<&'a str>>,
    ) -> Option<&'a str> {
        let name = qualified_member_entity(e, alias)?;
        status_by_entity.get_key_value(name).map(|(k, _)| *k)
    }
    match expr {
        Expr::Comparison { left, right, .. } => member_entity(left, alias, status_by_entity)
            .or_else(|| member_entity(right, alias, status_by_entity)),
        _ => None,
    }
}

/// From a local `when: b: Entity.status becomes state` (or `transitions_to`)
/// trigger, return the binding, the entity, and the state the entity is in when
/// the rule fires — the start state of the transition the rule then performs
/// (#70). `None` for a `when` that is not a bound transition trigger. The caller
/// validates the state against the entity's declared status values.
fn local_transition_trigger_source(expr: &Expr) -> Option<(&str, &str, &str)> {
    let Expr::Binding { name, value, .. } = expr else {
        return None;
    };
    let (subject, new_state) = match value.as_ref() {
        Expr::Becomes { subject, new_state, .. }
        | Expr::TransitionsTo { subject, new_state, .. } => (subject.as_ref(), new_state.as_ref()),
        _ => return None,
    };
    let Expr::MemberAccess { object, field, .. } = subject else {
        return None;
    };
    if field.name != "status" {
        return None;
    }
    Some((name.name.as_str(), expr_as_ident(object)?, expr_as_ident(new_state)?))
}

/// Invoke `cb(binding, status)` for each `binding.status = status` equality,
/// walking into blocks, conjunctions and conditional branches.
fn collect_binding_status_eq<'a>(expr: &'a Expr, cb: &mut impl FnMut(&'a str, &'a str)) {
    match expr {
        Expr::Comparison { left, op: ComparisonOp::Eq, right, .. } => {
            if let (Some((binding, "status")), Some(status)) =
                (expr_as_member_access(left), expr_as_ident(right))
            {
                cb(binding, status);
            }
        }
        Expr::LogicalOp { left, right, .. } => {
            collect_binding_status_eq(left, cb);
            collect_binding_status_eq(right, cb);
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_binding_status_eq(item, cb);
            }
        }
        Expr::Conditional { branches, else_body, .. } => {
            for b in branches {
                collect_binding_status_eq(&b.body, cb);
            }
            if let Some(body) = else_body {
                collect_binding_status_eq(body, cb);
            }
        }
        _ => {}
    }
}

/// Collect each entity/value type's declared field names, keyed by type name.
///
/// Used by multi-file checking to build the per-alias schema map that lets a
/// qualified `default alias/Type = { ... }` literal be validated against the
/// imported type's fields (drift detection across `use` imports).
pub fn collect_entity_field_schemas(module: &Module) -> HashMap<String, HashSet<String>> {
    let mut out: HashMap<String, HashSet<String>> = HashMap::new();
    for (name, fields) in collect_local_type_schemas(module) {
        out.insert(
            name.to_string(),
            fields.keys().map(|f| f.to_string()).collect(),
        );
    }
    out
}

/// Entity name → its declared status values. The cross-module counterpart of
/// [`collect_entity_field_schemas`]: it gives an importer's conflict pass the
/// status vocabulary of the entities it imports, so two importer rules acting on
/// an imported entity can be attributed to it and compared for conflict.
pub fn collect_entity_status_schemas(module: &Module) -> HashMap<String, HashSet<String>> {
    EntityInfo::from_module(module)
        .status_by_entity()
        .into_iter()
        .map(|(name, statuses)| {
            (
                name.to_string(),
                statuses.into_iter().map(|s| s.to_string()).collect(),
            )
        })
        .collect()
}

/// A qualified reference `qualifier/name` (or the `alias.Type` dot form) with
/// the span to anchor a diagnostic at.
struct QRef<'a> {
    qualifier: &'a str,
    name: &'a str,
    span: Span,
}

fn collect_qrefs_from_item<'a>(kind: &'a BlockItemKind, out: &mut Vec<QRef<'a>>) {
    match kind {
        BlockItemKind::Clause { value, .. }
        | BlockItemKind::Assignment { value, .. }
        | BlockItemKind::ParamAssignment { value, .. }
        | BlockItemKind::PathAssignment { value, .. }
        | BlockItemKind::InvariantBlock { body: value, .. }
        | BlockItemKind::FieldWithWhen { value, .. } => {
            collect_qrefs_from_expr(value, out);
        }
        BlockItemKind::Let { value, .. } => {
            collect_qrefs_from_expr(value, out);
        }
        BlockItemKind::ForBlock {
            collection,
            filter,
            items,
            ..
        } => {
            collect_qrefs_from_expr(collection, out);
            if let Some(f) = filter {
                collect_qrefs_from_expr(f, out);
            }
            for item in items {
                collect_qrefs_from_item(&item.kind, out);
            }
        }
        BlockItemKind::IfBlock {
            branches,
            else_items,
        } => {
            for b in branches {
                collect_qrefs_from_expr(&b.condition, out);
                for item in &b.items {
                    collect_qrefs_from_item(&item.kind, out);
                }
            }
            if let Some(items) = else_items {
                for item in items {
                    collect_qrefs_from_item(&item.kind, out);
                }
            }
        }
        BlockItemKind::Signature { .. } => {
            for t in signature_types(kind) {
                collect_qrefs_from_expr(t, out);
            }
        }
        BlockItemKind::ContractsClause { entries } => {
            for e in entries {
                if let Some(qualifier) = &e.qualifier {
                    out.push(QRef { qualifier, name: &e.name.name, span: e.name.span });
                }
            }
        }
        // EnumVariant, Annotation, OpenQuestion, TransitionsBlock — none of
        // these contain expressions that could hold qualified names.
        _ => {}
    }
}

/// The built-in dot-methods on collections (language reference, validation
/// rule 14a).
const BUILTIN_COLLECTION_METHODS: [&str; 8] =
    ["count", "any", "all", "first", "last", "unique", "add", "remove"];

fn collect_qrefs_from_expr<'a>(expr: &'a Expr, out: &mut Vec<QRef<'a>>) {
    match expr {
        Expr::QualifiedName(q) => {
            if let Some(qualifier) = &q.qualifier {
                out.push(QRef { qualifier, name: &q.name, span: q.span });
            }
        }
        Expr::MemberAccess { object, .. } | Expr::OptionalAccess { object, .. } => {
            collect_qrefs_from_expr(object, out);
        }
        Expr::Call { function, args, .. } => {
            collect_qrefs_from_expr(function, out);
            for a in args {
                match a {
                    CallArg::Positional(e) => collect_qrefs_from_expr(e, out),
                    CallArg::Named(n) => collect_qrefs_from_expr(&n.value, out),
                }
            }
        }
        Expr::JoinLookup { entity, fields, .. } => {
            collect_qrefs_from_expr(entity, out);
            for f in fields {
                if let Some(v) = &f.value {
                    collect_qrefs_from_expr(v, out);
                }
            }
        }
        Expr::BinaryOp { left, right, .. }
        | Expr::Comparison { left, right, .. }
        | Expr::LogicalOp { left, right, .. }
        | Expr::Pipe { left, right, .. }
        | Expr::NullCoalesce { left, right, .. } => {
            collect_qrefs_from_expr(left, out);
            collect_qrefs_from_expr(right, out);
        }
        Expr::Not { operand, .. }
        | Expr::Exists { operand, .. }
        | Expr::NotExists { operand, .. }
        | Expr::TypeOptional { inner: operand, .. } => {
            collect_qrefs_from_expr(operand, out);
        }
        Expr::In { element, collection, .. } | Expr::NotIn { element, collection, .. } => {
            collect_qrefs_from_expr(element, out);
            collect_qrefs_from_expr(collection, out);
        }
        Expr::Where { source, condition, .. }
        | Expr::With {
            source,
            predicate: condition,
            ..
        } => {
            collect_qrefs_from_expr(source, out);
            collect_qrefs_from_expr(condition, out);
        }
        Expr::WhenGuard { action, condition, .. } => {
            collect_qrefs_from_expr(action, out);
            collect_qrefs_from_expr(condition, out);
        }
        Expr::Binding { value, .. } | Expr::LetExpr { value, .. } => {
            collect_qrefs_from_expr(value, out);
        }
        Expr::Block { items, .. } => {
            for item in items {
                collect_qrefs_from_expr(item, out);
            }
        }
        Expr::Conditional {
            branches,
            else_body,
            ..
        } => {
            for b in branches {
                collect_qrefs_from_expr(&b.condition, out);
                collect_qrefs_from_expr(&b.body, out);
            }
            if let Some(body) = else_body {
                collect_qrefs_from_expr(body, out);
            }
        }
        Expr::For {
            collection,
            filter,
            body,
            ..
        } => {
            collect_qrefs_from_expr(collection, out);
            if let Some(f) = filter {
                collect_qrefs_from_expr(f, out);
            }
            collect_qrefs_from_expr(body, out);
        }
        Expr::Lambda { body, .. } => {
            collect_qrefs_from_expr(body, out);
        }
        Expr::TransitionsTo {
            subject, new_state, ..
        }
        | Expr::Becomes {
            subject, new_state, ..
        } => {
            collect_qrefs_from_expr(subject, out);
            collect_qrefs_from_expr(new_state, out);
        }
        Expr::GenericType { name, args, .. } => {
            collect_qrefs_from_expr(name, out);
            for a in args {
                collect_qrefs_from_expr(a, out);
            }
        }
        Expr::SetLiteral { elements, .. } | Expr::ListLiteral { elements, .. } => {
            for e in elements {
                collect_qrefs_from_expr(e, out);
            }
        }
        Expr::ObjectLiteral { fields, .. } => {
            for f in fields {
                collect_qrefs_from_expr(&f.value, out);
            }
        }
        Expr::ProjectionMap { source, .. } => {
            collect_qrefs_from_expr(source, out);
        }
        _ => {}
    }
}


// ---------------------------------------------------------------------------
// 10. Deferred location hints
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    fn check_deferred_location_hints(&mut self, source: &str) {
        for d in &self.module.declarations {
            let Decl::Deferred(def) = d else {
                continue;
            };
            // A deferred declaration carries a location hint when the text after the
            // name points at where the detail lives: a quoted path, a URL, or the
            // `-- see:` comment convention shown in the language reference. The AST
            // drops the trailing comment, so scan the raw source. The TypeScript
            // analyzer is line-based: it matches
            // `^\s*deferred\s+([A-Za-z_][A-Za-z0-9_.]*)(.*)$` and applies the
            // predicate to the suffix after the captured name. Replay that match
            // from the `deferred` keyword rather than trusting the parsed path's
            // span — the path grammar stops before a dangling `.` that the
            // TypeScript capture includes (`deferred Foo.`), and a qualified
            // `alias/Name` path extends past the flat name the capture stops at —
            // either would move the suffix boundary and flip the verdict or the
            // reported name. Scanning the suffix (not the whole line) matters for
            // the URL markers, whose leading letters would otherwise be misread as
            // part of an unspaced path (e.g. `Foohttps://x`).
            // The JavaScript `m` flag anchors `^`/`$` at `\n`, `\r`, U+2028 and
            // U+2029, and `.` excludes them — and the Rust lexer accepts a bare
            // `\r` as ordinary whitespace, so lone-CR files parse cleanly. Use
            // the same terminator set for both line boundaries or the verdicts
            // drift on such files.
            const LINE_TERMINATORS: [char; 4] = ['\n', '\r', '\u{2028}', '\u{2029}'];
            let bytes = source.as_bytes();
            let kw_start = def.span.start;
            let line_start = source[..kw_start]
                .rfind(LINE_TERMINATORS)
                .map_or(0, |i| {
                    i + source[i..].chars().next().map_or(1, char::len_utf8)
                });
            let mut name_start = kw_start + "deferred".len();
            while bytes.get(name_start).is_some_and(u8::is_ascii_whitespace) {
                name_start += 1;
            }
            let starts_name =
                |b: &u8| b.is_ascii_alphabetic() || *b == b'_';
            let continues_name =
                |b: &u8| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'.';
            if !bytes[line_start..kw_start]
                .iter()
                .all(|b| b.is_ascii_whitespace())
                || name_start == kw_start + "deferred".len()
                || !bytes.get(name_start).is_some_and(starts_name)
            {
                // A line the TypeScript regex cannot match — text before the
                // keyword, no whitespace after it, or a path it cannot capture
                // (e.g. `deferred (Foo)`) — produces no finding there; mirror that.
                continue;
            }
            let mut name_end = name_start + 1;
            while bytes.get(name_end).is_some_and(continues_name) {
                name_end += 1;
            }
            let line_end = source[name_end..]
                .find(LINE_TERMINATORS)
                .map_or(source.len(), |i| name_end + i);
            let suffix = &source[name_end..line_end];
            if suffix.contains('"')
                || suffix.contains("http://")
                || suffix.contains("https://")
                || suffix.contains("-- see:")
            {
                continue;
            }
            self.push(
                Diagnostic::warning(
                    def.span,
                    format!(
                        "Deferred specification '{}' should include a location hint.",
                        &source[name_start..name_end],
                    ),
                )
                .with_code("allium.deferred.missingLocationHint"),
            );
        }
    }
}

// ---------------------------------------------------------------------------
// 11. Invalid triggers
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    fn check_rule_invalid_triggers(&mut self) {
        for rule in self.blocks(BlockKind::Rule) {
            let rule_name = match &rule.name {
                Some(n) => &n.name,
                None => continue,
            };

            for item in &rule.items {
                let BlockItemKind::Clause { keyword, value } = &item.kind else {
                    continue;
                };
                if keyword != "when" {
                    continue;
                }
                if !is_valid_trigger(value) {
                    self.push(
                        Diagnostic::error(
                            item.span,
                            format!(
                                "Rule '{rule_name}' uses an unsupported trigger form in 'when:'.",
                            ),
                        )
                        .with_code("allium.rule.invalidTrigger"),
                    );
                } else if let Some((param, span)) = first_named_trigger_param(value) {
                    self.push(
                        Diagnostic::error(
                            span,
                            format!(
                                "Rule '{rule_name}' trigger parameter '{param}' uses a 'name: value' form. External-stimulus and chained trigger parameters are bare names (optionally suffixed with '?', or '_' to discard); the 'name: value' form is only valid in trigger emissions. Write '{param}' without the annotation.",
                            ),
                        )
                        .with_code("allium.rule.invalidTrigger"),
                    );
                }
            }
        }
    }
}

/// Finds the first named/typed parameter in an external-stimulus or chained
/// trigger call (e.g. `when: AccountSeen(account: Account)`). The receiving
/// side of such triggers takes bare parameter names; the `name: value` form is
/// reserved for trigger *emissions*. Recurses into `or`-combined triggers,
/// mirroring `is_valid_trigger`. Returns the offending param name and its span.
fn first_named_trigger_param(expr: &Expr) -> Option<(&str, Span)> {
    match expr {
        Expr::Call { args, .. } => args.iter().find_map(|arg| match arg {
            CallArg::Named(n) => Some((n.name.name.as_str(), n.span)),
            _ => None,
        }),
        Expr::LogicalOp {
            op: LogicalOp::Or,
            left,
            right,
            ..
        } => first_named_trigger_param(left).or_else(|| first_named_trigger_param(right)),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// List literal element homogeneity
// ---------------------------------------------------------------------------

/// The literal kind of a list element, for the homogeneity check. Only
/// elements whose type is determinable without a full type system are
/// classified; anything else (identifiers, calls, member access, nested
/// collections, ...) is `None` and excluded from the check, so we never
/// report a false positive on elements whose types we cannot know.
fn literal_kind(expr: &Expr) -> Option<&'static str> {
    match expr {
        Expr::StringLiteral(_) => Some("string"),
        Expr::NumberLiteral { .. } => Some("number"),
        Expr::BoolLiteral { .. } => Some("boolean"),
        Expr::DurationLiteral { .. } => Some("duration"),
        Expr::BacktickLiteral { .. } => Some("backtick literal"),
        _ => None,
    }
}

impl Ctx<'_> {
    fn check_list_literal_homogeneity(&mut self) {
        let mut lists: Vec<(&[Expr], Span)> = Vec::new();
        for d in &self.module.declarations {
            match d {
                Decl::Block(b) => {
                    for item in &b.items {
                        collect_list_literals_from_item(&item.kind, &mut lists);
                    }
                }
                Decl::Variant(v) => {
                    for item in &v.items {
                        collect_list_literals_from_item(&item.kind, &mut lists);
                    }
                }
                Decl::Invariant(inv) => collect_list_literals_from_expr(&inv.body, &mut lists),
                Decl::Default(def) => collect_list_literals_from_expr(&def.value, &mut lists),
                _ => {}
            }
        }

        for (elements, span) in lists {
            // Compare only elements whose literal kind is determinable; a list
            // mixing, e.g., a string and a number is a type error. Elements
            // whose type can't be known without a type system are skipped.
            let mut first: Option<&'static str> = None;
            for e in elements {
                let Some(kind) = literal_kind(e) else { continue };
                match first {
                    None => first = Some(kind),
                    Some(expected) if expected != kind => {
                        self.push(
                            Diagnostic::error(
                                span,
                                format!(
                                    "List literal has elements of differing types ('{expected}' and '{kind}'); all elements of a list must share a type.",
                                ),
                            )
                            .with_code("allium.list.mixedElementTypes"),
                        );
                        break;
                    }
                    _ => {}
                }
            }
        }
    }
}

impl Ctx<'_> {

    /// A qualified reference `alias/Name` at any site — a `when:` trigger or
    /// entity subject, a `provides:` entry, a surface `context`, an inline
    /// parameter type, a field type, a `.created(...)` call, a `default`, a
    /// contract clause — must name a module brought into scope by `use "..." as
    /// alias`. A qualifier matching no declared alias is a locally-knowable typo
    /// and is diagnosed at the reference, single-file and multi-file alike
    /// (#78 and the wider sites audit). One pass over every qualified reference
    /// rather than a separate check per site.
    fn check_undefined_import_aliases(&mut self) {
        let aliases: HashSet<&str> = self
            .module
            .declarations
            .iter()
            .filter_map(|d| match d {
                Decl::Use(u) => u.alias.as_ref().map(|a| a.name.as_str()),
                _ => None,
            })
            .collect();

        // Aliases whose use path resolves neither in the check set nor on
        // disk: the import is broken, not merely out of set. References
        // through such an alias resolve against nothing, so each one is
        // diagnosed — independent of the use-line unresolvedPath warning,
        // which a per-line allium-ignore can suppress.
        let broken_alias_paths: HashMap<&str, &str> = match self.missing_use_paths {
            Some(missing) => self
                .module
                .declarations
                .iter()
                .filter_map(|d| match d {
                    Decl::Use(u) => {
                        let path = u.path.text();
                        let alias = u.alias.as_ref()?;
                        missing
                            .get(&path)
                            .map(|p| (alias.name.as_str(), p.as_str()))
                    }
                    _ => None,
                })
                .collect(),
            None => HashMap::new(),
        };

        let lowercase = self.check_dotted_alias_references(&aliases);

        let mut refs = collect_qref_nodes(self.module);
        // `alias/name` with a lowercase name parses as a division; the scope
        // walk recovers those whose left side can only mean the alias (#141).
        refs.extend(lowercase.iter().map(|(qualifier, name, span)| QRef { qualifier, name, span: *span }));
        // A `default alias/Type` reference's qualifier sits on the declaration,
        // not inside its value expression, so add it explicitly.
        for d in &self.module.declarations {
            if let Decl::Default(def) = d {
                if let (Some(a), Some(t)) = (&def.type_alias, &def.type_name) {
                    refs.push(QRef {
                        qualifier: &a.name,
                        name: &t.name,
                        span: a.span.merge(t.span),
                    });
                }
            }
        }

        for r in refs {
            if !aliases.contains(r.qualifier) {
                self.push(
                    Diagnostic::error(
                        r.span,
                        format!(
                            "Reference '{}/{}' uses unknown import alias '{}'.",
                            r.qualifier, r.name, r.qualifier
                        ),
                    )
                    .with_code("allium.reference.undefinedImportedAlias"),
                );
            } else if let Some(path) = broken_alias_paths.get(r.qualifier) {
                self.push(
                    Diagnostic::warning(
                        r.span,
                        format!(
                            "Reference '{}/{}' goes through use path \"{}\", which does not resolve to a file in the check set or on disk.",
                            r.qualifier, r.name, path
                        ),
                    )
                    .with_code("allium.reference.unresolvedImport"),
                );
            } else if let Some(offered) = self
                .imported_referenced_triggers
                .and_then(|m| m.get(r.qualifier))
            {
                // The alias resolves into the check set: the name must be one the
                // aliased module offers (a declared type, a referenced trigger, a
                // surface, `config`, or a deferred root —
                // `collect_referenced_trigger_names` is the authoritative set).
                // A target outside the check set is unknowable and left alone.
                // All instances of an imported entity are `alias/Thing`
                // (ALP-30); the deprecated plural `alias/Things` is still
                // recognised and reported with the form to write instead.
                if offered.contains(r.name) {
                    continue;
                }
                let singular = offered
                    .iter()
                    .filter(|n| starts_uppercase(n))
                    .find(|n| entity_collection_names(n).iter().any(|p| p == r.name));
                if let Some(entity) = singular {
                    self.push(
                        Diagnostic::warning(
                            r.span,
                            format!(
                                "`{q}/{}` for all instances of `{q}/{entity}` is deprecated. Write `{q}/{entity}`: an entity's name used as a value means all its instances. {PLURAL_FORMS_NOTE}",
                                r.name,
                                q = r.qualifier,
                            ),
                        )
                        .with_code("allium.collection.pluralName"),
                    );
                } else {
                    self.push(
                        Diagnostic::warning(
                            r.span,
                            format!(
                                "Reference '{}/{}' names '{}', which imported module '{}' does not define.",
                                r.qualifier, r.name, r.name, r.qualifier
                            ),
                        )
                        .with_code("allium.reference.unknownName"),
                    );
                }
            }
        }
    }

    /// Validates `default Type x = { ... }` object literals against the
    /// declared schema of `Type` (and, recursively, of nested value/entity
    /// types). Catches drift — an object-literal field that the entity no
    /// longer declares (`allium.default.unknownField`) — and the rule-14c case
    /// of an empty list literal whose target field is not a `List<T>`, so it
    /// has no element type to infer (`allium.list.emptyListNoElementType`).
    ///
    /// Only unqualified (local) types are validated: a qualified
    /// `default alias/Type` names an entity in an imported module whose field
    /// schema this single-module pass cannot see.
    fn check_default_field_schemas(&mut self) {
        let schemas = collect_local_type_schemas(self.module);
        let mut diagnostics = Vec::new();
        for d in &self.module.declarations {
            let Decl::Default(def) = d else { continue };
            let (Some(type_name), Expr::ObjectLiteral { fields, .. }) =
                (&def.type_name, &def.value)
            else {
                continue;
            };
            match &def.type_alias {
                None => {
                    validate_object_literal(fields, &type_name.name, &schemas, &mut diagnostics);
                }
                Some(alias) => {
                    // Qualified `default alias/Type`: validate the top-level
                    // field set against the imported module's schema, when that
                    // module is in the check set (multi-file mode). Aliases or
                    // types outside the check set are left unvalidated rather
                    // than flagged. Nested validation and rule 14c need the
                    // imported field *types*, which aren't carried cross-module,
                    // so only unknown-field drift is checked here.
                    if let Some(imported) = self
                        .imported_entity_fields
                        .and_then(|m| m.get(alias.name.as_str()))
                        .and_then(|types| types.get(type_name.name.as_str()))
                    {
                        for field in fields {
                            if !imported.contains(field.name.name.as_str()) {
                                diagnostics.push(
                                    Diagnostic::error(
                                        field.name.span,
                                        format!(
                                            "Default sets field '{}' which is not declared on '{}/{}'.",
                                            field.name.name, alias.name, type_name.name
                                        ),
                                    )
                                    .with_code("allium.default.unknownField"),
                                );
                            }
                        }
                    }
                }
            }
        }
        for diag in diagnostics {
            self.push(diag);
        }
    }
}

impl Ctx<'_> {
    /// Checks that each named argument of a local `Entity.created(...)` call
    /// names a field the entity (or, for a variant, the variant or its base)
    /// declares (#75, the `.created` counterpart of `default.unknownField`).
    /// Qualified creations (`alias/Entity.created`) are left alone, since
    /// the imported schema is not visible here.
    fn check_created_field_names(&mut self) {
        let mut schemas: HashMap<&str, HashSet<&str>> = collect_local_type_schemas(self.module)
            .into_iter()
            .map(|(name, fields)| (name, fields.into_keys().collect()))
            .collect();
        for v in self.variants() {
            // `variant V : Base { f: T }` parses its body as a lookup on the
            // base, so the variant's own fields sit in the `JoinLookup`.
            let (base, own_fields) = match &v.base {
                Expr::JoinLookup { entity, fields, .. } => (expr_as_ident(entity), fields.as_slice()),
                other => (expr_as_ident(other), &[][..]),
            };
            let mut fields: HashSet<&str> =
                base.and_then(|b| schemas.get(b)).cloned().unwrap_or_default();
            for f in own_fields {
                fields.insert(f.field.name.as_str());
            }
            for item in &v.items {
                if let BlockItemKind::Assignment { name, .. }
                | BlockItemKind::FieldWithWhen { name, .. } = &item.kind
                {
                    fields.insert(name.name.as_str());
                }
            }
            schemas.insert(v.name.name.as_str(), fields);
        }
        let mut diagnostics = Vec::new();
        for rule in self.blocks(BlockKind::Rule) {
            for_each_rule_clause(&rule.items, &mut |_, value| {
                visit_created_field_names(value, &schemas, &mut diagnostics);
            });
        }
        for diag in diagnostics {
            self.push(diag);
        }
    }
}

impl Ctx<'_> {
    /// Checks member chains in entity and value blocks (invariants and derived
    /// values) that start from a field of the enclosing type or `this`: each
    /// step must name a field the type reached so far declares (#75's second
    /// case, `order.total.centz`). A chain is followed only while its type is
    /// certain: it stops at collections, relationships, primitives, imported
    /// types, names bound by a lambda, `for` or `let`, and types that have
    /// variants, since a variant's fields are reachable after narrowing.
    fn check_field_navigation(&mut self) {
        let schemas = collect_local_type_schemas(self.module);
        let mut has_variants: HashSet<&str> = HashSet::new();
        for v in self.variants() {
            let base = match &v.base {
                Expr::JoinLookup { entity, .. } => expr_as_ident(entity),
                other => expr_as_ident(other),
            };
            if let Some(b) = base {
                has_variants.insert(b);
            }
        }
        // The deprecated plural (`Slots` for `Slot`) names a collection with
        // certainty. A bare entity name does too in value position (ALP-30),
        // but `User.created(...)` and trigger subjects such as
        // `User.status becomes ...` use the same form, so it is not counted.
        let entities: HashSet<&str> = self
            .module
            .declarations
            .iter()
            .filter_map(|d| match d {
                Decl::Block(b) if matches!(b.kind, BlockKind::Entity | BlockKind::ExternalEntity) => {
                    b.name.as_ref().map(|n| n.name.as_str())
                }
                _ => None,
            })
            .collect();
        let plurals: HashSet<String> =
            entities.iter().flat_map(|n| entity_collection_names(n)).collect();
        let mut diagnostics = Vec::new();
        for d in &self.module.declarations {
            match d {
                Decl::Block(b) => {
                    // Field chains resolve inside entity and value blocks; in
                    // other blocks only collections that are certain by their
                    // form (entity collections, projections) are recognised.
                    let owner = match b.kind {
                        BlockKind::Entity | BlockKind::ExternalEntity | BlockKind::Value => {
                            b.name.as_ref().map(|n| n.name.as_str())
                        }
                        _ => None,
                    };
                    let mut nav = FieldNavigation {
                        owner,
                        schemas: &schemas,
                        has_variants: &has_variants,
                        plurals: &plurals,
                        bound: b
                            .items
                            .iter()
                            .filter_map(|i| match &i.kind {
                                BlockItemKind::Let { name, .. } => Some(name.name.as_str()),
                                _ => None,
                            })
                            .collect(),
                        out: &mut diagnostics,
                    };
                    for item in &b.items {
                        nav.visit_item(&item.kind);
                    }
                }
                Decl::Invariant(inv) => {
                    let mut nav = FieldNavigation {
                        owner: None,
                        schemas: &schemas,
                        has_variants: &has_variants,
                        plurals: &plurals,
                        bound: Vec::new(),
                        out: &mut diagnostics,
                    };
                    nav.visit(&inv.body);
                }
                _ => {}
            }
        }
        for diag in diagnostics {
            self.push(diag);
        }
    }
}

/// Points readers whose skills or references still teach the v3 plural forms
/// at the reason the checker disagrees with them.
const PLURAL_FORMS_NOTE: &str =
    "Allium no longer reads meaning from plural names (ALP-30); guidance that says otherwise predates the change.";

impl Ctx<'_> {
    /// ALP-30: a relationship states its cardinality in its type. The bare
    /// form is deprecated and keeps its v3 meaning; other types are invalid.
    fn check_relationship_types(&mut self) {
        let mut fields: Vec<&BlockItem> = Vec::new();
        for d in &self.module.declarations {
            match d {
                Decl::Block(b) if matches!(b.kind, BlockKind::Entity | BlockKind::ExternalEntity) => {
                    fields.extend(&b.items)
                }
                Decl::Variant(v) => fields.extend(&v.items),
                _ => {}
            }
        }
        for item in fields {
            // `field: R with p`, or the reverse form `Other.field: R with p`.
            let (name, value) = match &item.kind {
                BlockItemKind::Assignment { name, value } => (name, value),
                BlockItemKind::PathAssignment { path: Expr::MemberAccess { field, .. }, value } => {
                    (field, value)
                }
                _ => continue,
            };
            let Some(rel) = relationship_type(&name.name, value) else { continue };
            let Expr::With { source, .. } = value else { continue };
            let ty = type_text(source);
            match rel {
                RelationshipType::Declared { .. } => {}
                RelationshipType::Implicit { cardinality, .. } => {
                    let one = format!("`{ty}?`");
                    let many = format!("`Set<{ty}>`");
                    let advice = match cardinality {
                        Cardinality::Many => format!(
                            "Its plural name makes it a collection, so write {many}."
                        ),
                        Cardinality::AtMostOne => format!(
                            "Its singular name makes it at most one, so write {one}."
                        ),
                        Cardinality::Undecided => format!(
                            "Its name does not say how many: write {one} for at most one or {many} for any number."
                        ),
                    };
                    self.push(
                        Diagnostic::warning(
                            source.span(),
                            format!(
                                "Relationship '{}' takes its cardinality from its name, which is deprecated. {advice} {PLURAL_FORMS_NOTE}",
                                name.name
                            ),
                        )
                        .with_code("allium.relationship.implicitCardinality"),
                    );
                }
                RelationshipType::Invalid { ty: invalid } => {
                    self.push(
                        Diagnostic::error(
                            invalid.span(),
                            format!(
                                "Relationship '{}' has type `{ty}`. A relationship holds `T?` (at most one) or `Set<T>` (any number) of an entity `T`.",
                                name.name
                            ),
                        )
                        .with_code("allium.relationship.invalidType"),
                    );
                }
            }
        }
    }

    /// ALP-30: an entity's name in value position means all its instances.
    /// The v3 plural (`Users`) is deprecated; a capitalised name in a
    /// collection position that names nothing is reported as unknown.
    fn check_plural_collections(&mut self) {
        let declared = collect_declared_names(self.module);
        let mut plural_of: HashMap<String, &str> = HashMap::new();
        for d in &self.module.declarations {
            if let Decl::Block(b) = d {
                if matches!(b.kind, BlockKind::Entity | BlockKind::ExternalEntity) {
                    if let Some(n) = &b.name {
                        for p in entity_collection_names(&n.name) {
                            plural_of.entry(p).or_insert(n.name.as_str());
                        }
                    }
                }
            }
        }
        let mut walk = CollectionNames { declared: &declared, plural_of: &plural_of, out: Vec::new() };
        for d in &self.module.declarations {
            match d {
                Decl::Block(b) => walk.items(&b.items),
                Decl::Variant(v) => walk.items(&v.items),
                Decl::Invariant(inv) => walk.expr(&inv.body, false),
                _ => {}
            }
        }
        for diag in walk.out {
            self.push(diag);
        }
    }
}

/// A type expression as written, for messages (`Slot`, `lib/Slot`, `List<Slot>`).
fn type_text(expr: &Expr) -> String {
    match expr {
        Expr::QualifiedName(q) => match &q.qualifier {
            Some(a) => format!("{a}/{}", q.name),
            None => q.name.clone(),
        },
        Expr::TypeOptional { inner, .. } => format!("{}?", type_text(inner)),
        Expr::GenericType { name, args, .. } => format!(
            "{}<{}>",
            type_text(name),
            args.iter().map(type_text).collect::<Vec<_>>().join(", ")
        ),
        other => type_name(other).unwrap_or("?").to_string(),
    }
}

struct CollectionNames<'o> {
    declared: &'o HashSet<String>,
    plural_of: &'o HashMap<String, &'o str>,
    out: Vec<Diagnostic>,
}

impl CollectionNames<'_> {
    fn items(&mut self, items: &[BlockItem]) {
        for item in items {
            match &item.kind {
                BlockItemKind::Clause { value, .. }
                | BlockItemKind::Assignment { value, .. }
                | BlockItemKind::ParamAssignment { value, .. }
                | BlockItemKind::Let { value, .. }
                | BlockItemKind::PathAssignment { value, .. }
                | BlockItemKind::InvariantBlock { body: value, .. }
                | BlockItemKind::FieldWithWhen { value, .. } => self.expr(value, false),
                BlockItemKind::ForBlock { collection, filter, items, .. } => {
                    self.expr(collection, true);
                    if let Some(f) = filter {
                        self.expr(f, false);
                    }
                    self.items(items);
                }
                BlockItemKind::IfBlock { branches, else_items } => {
                    for b in branches {
                        self.expr(&b.condition, false);
                        self.items(&b.items);
                    }
                    if let Some(items) = else_items {
                        self.items(items);
                    }
                }
                _ => {}
            }
        }
    }

    /// Walk an expression. `collection` marks a position that must hold a
    /// collection, where an undeclared capitalised name can only be a
    /// misspelt or irregularly pluralised entity.
    fn expr(&mut self, expr: &Expr, collection: bool) {
        match expr {
            Expr::Ident(id) if starts_uppercase(&id.name) && !self.declared.contains(&id.name) => {
                if let Some(entity) = self.plural_of.get(&id.name) {
                    self.out.push(
                        Diagnostic::warning(
                            id.span,
                            format!(
                                "`{}` for all instances of `{entity}` is deprecated. Write `{entity}`: an entity's name used as a value means all its instances. {PLURAL_FORMS_NOTE}",
                                id.name
                            ),
                        )
                        .with_code("allium.collection.pluralName"),
                    );
                } else if collection {
                    self.out.push(
                        Diagnostic::warning(
                            id.span,
                            format!(
                                "`{}` is not a declared entity. For all instances of an entity, write the entity's name. {PLURAL_FORMS_NOTE}",
                                id.name
                            ),
                        )
                        .with_code("allium.collection.unknownEntity"),
                    );
                }
            }
            // A call's head names a trigger or function, not a collection.
            Expr::Call { function, args, .. } => {
                if !matches!(function.as_ref(), Expr::Ident(_)) {
                    self.expr(function, false);
                }
                for a in args {
                    match a {
                        CallArg::Positional(e) => self.expr(e, false),
                        CallArg::Named(n) => self.expr(&n.value, false),
                    }
                }
            }
            Expr::MemberAccess { object, field, .. } | Expr::OptionalAccess { object, field, .. } => {
                let receiver = BUILTIN_COLLECTION_METHODS.contains(&field.name.as_str());
                self.expr(object, receiver);
            }
            Expr::For { collection, filter, body, .. } => {
                self.expr(collection, true);
                if let Some(f) = filter {
                    self.expr(f, false);
                }
                self.expr(body, false);
            }
            Expr::Where { source, condition, .. } => {
                self.expr(source, true);
                self.expr(condition, false);
            }
            // A relationship's target is a type, checked as one elsewhere.
            Expr::With { predicate, .. } => self.expr(predicate, false),
            Expr::In { element, collection, .. } | Expr::NotIn { element, collection, .. } => {
                self.expr(element, false);
                self.expr(collection, true);
            }
            other => walk_expr_children(other, &mut |child| self.expr(child, false)),
        }
    }
}

struct FieldNavigation<'a, 'o> {
    /// The entity or value type whose block is being walked, if any.
    owner: Option<&'a str>,
    schemas: &'o HashMap<&'a str, HashMap<&'a str, &'a Expr>>,
    has_variants: &'o HashSet<&'a str>,
    plurals: &'o HashSet<String>,
    /// Names that shadow the owner's fields in the current scope.
    bound: Vec<&'a str>,
    out: &'o mut Vec<Diagnostic>,
}

impl<'a> FieldNavigation<'a, '_> {
    /// The declared type a chain reaches, while it is certain.
    fn resolve(&self, expr: &'a Expr) -> Option<&'a str> {
        if let Expr::This { .. } = expr {
            return self.owner;
        }
        base_type_name(self.field_type(expr)?).filter(|t| self.schemas.contains_key(t))
    }

    /// The declared type expression of the field a chain ends at.
    fn field_type(&self, expr: &'a Expr) -> Option<&'a Expr> {
        self.field_decl(expr).map(|(_, ty)| ty)
    }

    /// The name and declared type expression of the field a chain ends at.
    fn field_decl(&self, expr: &'a Expr) -> Option<(&'a str, &'a Expr)> {
        let (from, field) = match expr {
            Expr::Ident(id) => {
                if self.bound.contains(&id.name.as_str()) {
                    return None;
                }
                (self.owner?, id.name.as_str())
            }
            Expr::MemberAccess { object, field, .. }
            | Expr::OptionalAccess { object, field, .. } => {
                (self.resolve(object)?, field.name.as_str())
            }
            _ => return None,
        };
        let (name, ty) = self.schemas.get(from)?.get_key_value(field)?;
        Some((name, ty))
    }

    /// Whether an expression is certainly a collection: a projection, the
    /// deprecated plural of an entity (`Users`), or a field
    /// declared as `Set<T>`, `List<T>`, a projection or a relationship that
    /// holds any number.
    fn is_collection(&self, expr: &'a Expr) -> bool {
        match expr {
            Expr::Where { .. } => true,
            Expr::Ident(id)
                if !self.bound.contains(&id.name.as_str())
                    && self.plurals.contains(id.name.as_str())
                    && self.field_type(expr).is_none() =>
            {
                true
            }
            _ => self.field_decl(expr).is_some_and(|(name, ty)| {
                is_collection_type(ty)
                    || relationship_type(name, ty)
                        .is_some_and(|r| r.cardinality() == Some(Cardinality::Many))
            }),
        }
    }

    fn visit_item(&mut self, kind: &'a BlockItemKind) {
        match kind {
            BlockItemKind::Clause { value, .. }
            | BlockItemKind::Assignment { value, .. }
            | BlockItemKind::ParamAssignment { value, .. }
            | BlockItemKind::PathAssignment { value, .. }
            | BlockItemKind::FieldWithWhen { value, .. }
            | BlockItemKind::Let { value, .. }
            | BlockItemKind::InvariantBlock { body: value, .. } => self.visit(value),
            BlockItemKind::ForBlock { binding, collection, filter, items, .. } => {
                self.visit(collection);
                let mark = self.bound.len();
                self.bind(binding);
                if let Some(f) = filter {
                    self.visit(f);
                }
                for item in items {
                    self.visit_item(&item.kind);
                }
                self.bound.truncate(mark);
            }
            BlockItemKind::IfBlock { branches, else_items } => {
                for b in branches {
                    self.visit(&b.condition);
                    for item in &b.items {
                        self.visit_item(&item.kind);
                    }
                }
                for item in else_items.iter().flatten() {
                    self.visit_item(&item.kind);
                }
            }
            _ => {}
        }
    }

    fn bind(&mut self, binding: &'a ForBinding) {
        match binding {
            ForBinding::Single(id) => self.bound.push(&id.name),
            ForBinding::Destructured(ids, _) => {
                self.bound.extend(ids.iter().map(|i| i.name.as_str()))
            }
        }
    }

    fn visit(&mut self, expr: &'a Expr) {
        match expr {
            Expr::MemberAccess { object, field, .. }
            | Expr::OptionalAccess { object, field, .. } => {
                // Rule 14a: only the built-in dot-methods exist on a collection.
                let name = field.name.as_str();
                if !BUILTIN_COLLECTION_METHODS.contains(&name) && self.is_collection(object) {
                    self.out.push(
                        Diagnostic::error(
                            field.span,
                            format!(
                                "'.{name}' is not a built-in collection method. Use a black box function instead, such as {name}(collection, ...).",
                            ),
                        )
                        .with_code("allium.collection.unknownMethod"),
                    );
                }
                if let Some(ty) = self.resolve(object) {
                    if !self.has_variants.contains(ty)
                        && !self.schemas[ty].contains_key(field.name.as_str())
                    {
                        self.out.push(
                            Diagnostic::warning(
                                field.span,
                                format!(
                                    "'{}' is not a field of '{ty}'.",
                                    field.name
                                ),
                            )
                            .with_code("allium.navigation.unknownField"),
                        );
                    }
                }
                self.visit(object);
            }
            Expr::Lambda { param, body, .. } => {
                let mark = self.bound.len();
                collect_param_names(param, &mut self.bound);
                self.visit(body);
                self.bound.truncate(mark);
            }
            Expr::For { binding, collection, filter, body, .. } => {
                self.visit(collection);
                let mark = self.bound.len();
                self.bind(binding);
                if let Some(f) = filter {
                    self.visit(f);
                }
                self.visit(body);
                self.bound.truncate(mark);
            }
            Expr::Block { items, .. } => {
                let mark = self.bound.len();
                for item in items {
                    self.visit(item);
                }
                self.bound.truncate(mark);
            }
            Expr::LetExpr { name, value, .. } => {
                self.visit(value);
                self.bound.push(&name.name);
            }
            other => walk_expr_children(other, &mut |child| self.visit(child)),
        }
    }
}

/// Whether a declared field type is certainly a collection: `Set<T>`,
/// `List<T>`, or a projection (`xs where ...`).
fn is_collection_type(expr: &Expr) -> bool {
    match expr {
        Expr::GenericType { name, .. } => {
            matches!(name.as_ref(), Expr::Ident(id) if id.name == "Set" || id.name == "List")
        }
        Expr::TypeOptional { inner, .. } => is_collection_type(inner),
        Expr::Where { .. } => true,
        _ => false,
    }
}

fn collect_param_names<'a>(param: &'a Expr, out: &mut Vec<&'a str>) {
    match param {
        Expr::Ident(id) => out.push(&id.name),
        other => walk_expr_children(other, &mut |child| collect_param_names(child, out)),
    }
}

fn visit_created_field_names(
    expr: &Expr,
    schemas: &HashMap<&str, HashSet<&str>>,
    out: &mut Vec<Diagnostic>,
) {
    if let Expr::Call { function, args, .. } = expr {
        if let Expr::MemberAccess { object, field, .. } = function.as_ref() {
            if field.name == "created" {
                if let Some((entity, fields)) = expr_as_ident(object)
                    .and_then(|e| schemas.get(e).map(|f| (e, f)))
                {
                    for arg in args {
                        if let CallArg::Named(named) = arg {
                            if !fields.contains(named.name.name.as_str()) {
                                out.push(
                                    Diagnostic::warning(
                                        named.name.span,
                                        format!(
                                            ".created() sets field '{}' which is not declared on '{entity}'.",
                                            named.name.name
                                        ),
                                    )
                                    .with_code("allium.created.unknownField"),
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    walk_expr_children(expr, &mut |child| visit_created_field_names(child, schemas, out));
}

/// entity/value type name → (field name → declared type expression).
fn collect_local_type_schemas(module: &Module) -> HashMap<&str, HashMap<&str, &Expr>> {
    let mut schemas: HashMap<&str, HashMap<&str, &Expr>> = HashMap::new();
    for d in &module.declarations {
        let Decl::Block(b) = d else { continue };
        if !matches!(
            b.kind,
            BlockKind::Entity | BlockKind::ExternalEntity | BlockKind::Value
        ) {
            continue;
        }
        let Some(name) = &b.name else { continue };
        let mut fields: HashMap<&str, &Expr> = HashMap::new();
        for item in &b.items {
            match &item.kind {
                BlockItemKind::Assignment { name: f, value }
                | BlockItemKind::FieldWithWhen { name: f, value, .. } => {
                    fields.insert(f.name.as_str(), value);
                }
                _ => {}
            }
        }
        schemas.insert(name.name.as_str(), fields);
    }
    schemas
}

/// Whether a field's declared type expression is a `List<T>` (optionally
/// wrapped as `List<T>?`).
fn is_list_type(expr: &Expr) -> bool {
    match expr {
        Expr::GenericType { name, .. } => matches!(name.as_ref(), Expr::Ident(id) if id.name == "List"),
        Expr::TypeOptional { inner, .. } => is_list_type(inner),
        _ => false,
    }
}

/// The base entity/value type name a field declaration refers to, if it is a
/// direct (optionally optional) named-type reference — used to recurse into
/// nested object literals. Collection and primitive types yield `None`.
fn base_type_name(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Ident(id) => Some(id.name.as_str()),
        Expr::TypeOptional { inner, .. } => base_type_name(inner),
        _ => None,
    }
}

fn validate_object_literal<'a>(
    fields: &'a [NamedArg],
    type_name: &str,
    schemas: &HashMap<&'a str, HashMap<&'a str, &'a Expr>>,
    out: &mut Vec<Diagnostic>,
) {
    // Unknown type (e.g. a primitive, or a type declared elsewhere) — nothing
    // to validate against.
    let Some(schema) = schemas.get(type_name) else { return };
    for field in fields {
        let Some(field_type) = schema.get(field.name.name.as_str()) else {
            out.push(
                Diagnostic::error(
                    field.name.span,
                    format!(
                        "Default sets field '{}' which is not declared on '{}'.",
                        field.name.name, type_name
                    ),
                )
                .with_code("allium.default.unknownField"),
            );
            continue;
        };
        // Rule 14c: an empty list literal needs a `List<T>` target to supply
        // the element type.
        if let Expr::ListLiteral { elements, span } = &field.value {
            if elements.is_empty() && !is_list_type(field_type) {
                out.push(
                    Diagnostic::error(
                        *span,
                        format!(
                            "Empty list literal has no inferable element type: target field '{}' is not a List<T>.",
                            field.name.name
                        ),
                    )
                    .with_code("allium.list.emptyListNoElementType"),
                );
            }
        }
        // Recurse into a nested object literal against the field's declared type.
        if let Expr::ObjectLiteral { fields: nested, .. } = &field.value {
            if let Some(nested_type) = base_type_name(field_type) {
                validate_object_literal(nested, nested_type, schemas, out);
            }
        }
    }
}

fn collect_list_literals_from_item<'a>(kind: &'a BlockItemKind, out: &mut Vec<(&'a [Expr], Span)>) {
    match kind {
        BlockItemKind::Clause { value, .. }
        | BlockItemKind::Assignment { value, .. }
        | BlockItemKind::ParamAssignment { value, .. }
        | BlockItemKind::Let { value, .. }
        | BlockItemKind::PathAssignment { value, .. }
        | BlockItemKind::InvariantBlock { body: value, .. }
        | BlockItemKind::FieldWithWhen { value, .. } => {
            collect_list_literals_from_expr(value, out);
        }
        BlockItemKind::ForBlock { collection, filter, items, .. } => {
            collect_list_literals_from_expr(collection, out);
            if let Some(f) = filter {
                collect_list_literals_from_expr(f, out);
            }
            for item in items {
                collect_list_literals_from_item(&item.kind, out);
            }
        }
        BlockItemKind::IfBlock { branches, else_items } => {
            for b in branches {
                collect_list_literals_from_expr(&b.condition, out);
                for item in &b.items {
                    collect_list_literals_from_item(&item.kind, out);
                }
            }
            if let Some(items) = else_items {
                for item in items {
                    collect_list_literals_from_item(&item.kind, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_list_literals_from_expr<'a>(expr: &'a Expr, out: &mut Vec<(&'a [Expr], Span)>) {
    if let Expr::ListLiteral { elements, span } = expr {
        out.push((elements, *span));
    }
    walk_expr_children(expr, &mut |child| collect_list_literals_from_expr(child, out));
}

/// Invokes `f` on each immediate sub-expression of `expr`. Mirrors the
/// traversal in [`collect_accessed_fields_from_expr`] but is generic, so
/// expression-tree walks need not each duplicate the full match.
fn walk_expr_children<'a>(expr: &'a Expr, f: &mut impl FnMut(&'a Expr)) {
    match expr {
        Expr::MemberAccess { object, .. } | Expr::OptionalAccess { object, .. } => f(object),
        Expr::Call { function, args, .. } => {
            f(function);
            for a in args {
                match a {
                    CallArg::Positional(e) => f(e),
                    CallArg::Named(n) => f(&n.value),
                }
            }
        }
        Expr::BinaryOp { left, right, .. }
        | Expr::Comparison { left, right, .. }
        | Expr::LogicalOp { left, right, .. }
        | Expr::Pipe { left, right, .. }
        | Expr::NullCoalesce { left, right, .. } => {
            f(left);
            f(right);
        }
        Expr::Not { operand, .. }
        | Expr::Exists { operand, .. }
        | Expr::NotExists { operand, .. }
        | Expr::TypeOptional { inner: operand, .. } => f(operand),
        Expr::In { element, collection, .. } | Expr::NotIn { element, collection, .. } => {
            f(element);
            f(collection);
        }
        Expr::Where { source, condition, .. }
        | Expr::With { source, predicate: condition, .. } => {
            f(source);
            f(condition);
        }
        Expr::WhenGuard { action, condition, .. } => {
            f(action);
            f(condition);
        }
        Expr::Block { items, .. } => {
            for item in items {
                f(item);
            }
        }
        Expr::Binding { value, .. } | Expr::LetExpr { value, .. } => f(value),
        Expr::Conditional { branches, else_body, .. } => {
            for b in branches {
                f(&b.condition);
                f(&b.body);
            }
            if let Some(body) = else_body {
                f(body);
            }
        }
        Expr::For { collection, filter, body, .. } => {
            f(collection);
            if let Some(filt) = filter {
                f(filt);
            }
            f(body);
        }
        Expr::Lambda { body, .. } => f(body),
        Expr::JoinLookup { entity, fields, .. } => {
            f(entity);
            for jf in fields {
                if let Some(v) = &jf.value {
                    f(v);
                }
            }
        }
        Expr::TransitionsTo { subject, new_state, .. }
        | Expr::Becomes { subject, new_state, .. } => {
            f(subject);
            f(new_state);
        }
        Expr::SetLiteral { elements, .. } | Expr::ListLiteral { elements, .. } => {
            for e in elements {
                f(e);
            }
        }
        Expr::ObjectLiteral { fields, .. } => {
            for fld in fields {
                f(&fld.value);
            }
        }
        Expr::GenericType { name, args, .. } => {
            f(name);
            for a in args {
                f(a);
            }
        }
        Expr::ProjectionMap { source, .. } => f(source),
        _ => {}
    }
}

fn is_valid_trigger(expr: &Expr) -> bool {
    match expr {
        // EventName(params...) — external stimulus trigger. A qualified
        // function (`alias/EventName(...)`) subscribes to a trigger from an
        // imported spec, per the language reference's "Responding to external
        // triggers" section; the TS `isValidTriggerShape` accepts the same
        // form.
        Expr::Call { function, .. } => {
            matches!(
                function.as_ref(),
                Expr::Ident(_) | Expr::MemberAccess { .. } | Expr::QualifiedName(_)
            )
        }
        // binding: Entity.field becomes/transitions_to/created/comparison
        Expr::Binding { value, .. } => {
            matches!(
                value.as_ref(),
                Expr::Becomes { .. }
                    | Expr::TransitionsTo { .. }
                    | Expr::MemberAccess { .. }
                    | Expr::Comparison { .. }
            )
        }
        // a or b — combined triggers
        Expr::LogicalOp {
            op: LogicalOp::Or,
            left,
            right,
            ..
        } => is_valid_trigger(left) && is_valid_trigger(right),
        // Temporal: Entity.field <= now, Entity.field comparison ...
        Expr::Comparison { left, .. } => {
            matches!(left.as_ref(), Expr::MemberAccess { .. })
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// 12. Undefined rule bindings
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    fn check_rule_undefined_bindings(&mut self) {
        // Collect context bindings from given blocks
        let mut given_bindings: HashSet<&str> = HashSet::new();
        for given in self.blocks(BlockKind::Given) {
            for item in &given.items {
                if let BlockItemKind::Assignment { name, .. } = &item.kind {
                    given_bindings.insert(&name.name);
                }
            }
        }

        // Collect default instance names
        let mut default_names: HashSet<&str> = HashSet::new();
        for d in &self.module.declarations {
            if let Decl::Default(def) = d {
                default_names.insert(&def.name.name);
            }
        }

        for rule in self.blocks(BlockKind::Rule) {
            let rule_name = match &rule.name {
                Some(n) => &n.name,
                None => continue,
            };

            let mut bound: HashSet<&str> = HashSet::new();
            bound.extend(&given_bindings);
            bound.extend(&default_names);

            // Collect bindings from when clause
            for item in &rule.items {
                let BlockItemKind::Clause { keyword, value } = &item.kind else {
                    continue;
                };
                if keyword != "when" {
                    continue;
                }
                collect_bound_names(value, &mut bound);
            }

            // Check requires/ensures for unbound references, descending into
            // `if`/`else` and `for` bodies. Let-bindings are collected per block
            // level (so a branch-local let scopes only within that branch and a
            // sibling branch can't see it), and each `for` body adds its loop
            // binding. Previously only top-level and one level of `for` were
            // checked, so a branch-nested unbound reference went unflagged.
            check_unbound_in_items(&rule.items, &bound, rule_name, &mut self.diagnostics);

            // Rules with bare entity bindings (e.g. `when: state: ClerkEventState`)
            // have an invalid trigger form. The binding name is syntactically present
            // but doesn't resolve to a meaningful type. Flag the first usage.
            for item in &rule.items {
                let BlockItemKind::Clause { keyword, value } = &item.kind else { continue };
                if keyword != "when" { continue }
                let Expr::Binding { name: binding_name, value: trigger_value, .. } = value else { continue };
                if !matches!(trigger_value.as_ref(), Expr::Ident(id) if starts_uppercase(&id.name)) {
                    continue;
                }
                // Find the first requires/ensures clause that references this binding.
                // NOTE: this only scans top-level clauses, so if the binding is
                // referenced *only* inside an `if`/`for` branch the secondary
                // `undefinedBinding` anchor is not emitted. This is benign today
                // because the malformed trigger still raises `invalidTrigger`
                // regardless, so the rule is never silently accepted. Making it
                // branch-aware needs a span-carrying traversal (the diagnostic
                // anchors on `check_item.span`, which `for_each_rule_clause` drops).
                let mut found = false;
                for check_item in &rule.items {
                    let BlockItemKind::Clause { keyword: kw, value: v } = &check_item.kind else { continue };
                    if kw != "requires" && kw != "ensures" { continue }
                    if expr_contains_ident(v, &binding_name.name) {
                        self.push(
                            Diagnostic::error(
                                check_item.span,
                                format!(
                                    "Rule '{rule_name}' references '{}' but no matching binding exists in context, trigger params, default instances, or local lets.",
                                    binding_name.name
                                ),
                            )
                            .with_code("allium.rule.undefinedBinding"),
                        );
                        found = true;
                        break;
                    }
                }
                if found { break; }
            }
        }
    }
}

/// Check `requires`/`ensures` clauses for references to unbound names, recursing
/// through `if`/`else` and `for` bodies. Each block level first collects its own
/// `let` names (so references resolve regardless of order and a branch-local let
/// is invisible to sibling branches and the parent), and each `for` body adds its
/// loop binding to the in-scope set.
fn check_unbound_in_items<'a>(
    items: &'a [BlockItem],
    parent_bound: &HashSet<&'a str>,
    rule_name: &str,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let mut bound: HashSet<&'a str> = parent_bound.clone();
    for item in items {
        if let BlockItemKind::Let { name, .. } = &item.kind {
            bound.insert(&name.name);
        }
    }
    for item in items {
        match &item.kind {
            BlockItemKind::Clause { keyword, value } => {
                if keyword == "requires" || keyword == "ensures" {
                    check_unbound_roots(value, &bound, rule_name, diagnostics);
                }
            }
            BlockItemKind::IfBlock { branches, else_items } => {
                for b in branches {
                    check_unbound_in_items(&b.items, &bound, rule_name, diagnostics);
                }
                if let Some(else_items) = else_items {
                    check_unbound_in_items(else_items, &bound, rule_name, diagnostics);
                }
            }
            BlockItemKind::ForBlock { binding, items: for_items, .. } => {
                let mut inner = bound.clone();
                match binding {
                    ForBinding::Single(id) => {
                        inner.insert(&id.name);
                    }
                    ForBinding::Destructured(ids, _) => {
                        for id in ids {
                            inner.insert(&id.name);
                        }
                    }
                }
                check_unbound_in_items(for_items, &inner, rule_name, diagnostics);
            }
            _ => {}
        }
    }
}

fn collect_bound_names<'a>(expr: &'a Expr, out: &mut HashSet<&'a str>) {
    match expr {
        Expr::Binding { name, .. } => {
            out.insert(&name.name);
        }
        Expr::Call { args, .. } => {
            for arg in args {
                match arg {
                    CallArg::Positional(Expr::Ident(id)) => {
                        out.insert(&id.name);
                    }
                    // A named/typed param (`account: Account`) is an invalid
                    // trigger form, reported separately by
                    // `first_named_trigger_param`. Still bind the name so the
                    // malformed trigger doesn't also produce a misleading
                    // `undefinedBinding` on every body reference to it.
                    CallArg::Named(n) => {
                        out.insert(&n.name.name);
                    }
                    _ => {}
                }
            }
        }
        Expr::LogicalOp { left, right, .. } => {
            collect_bound_names(left, out);
            collect_bound_names(right, out);
        }
        _ => {}
    }
}

fn check_unbound_roots(
    expr: &Expr,
    bound: &HashSet<&str>,
    rule_name: &str,
    diagnostics: &mut Vec<Diagnostic>,
) {
    match expr {
        Expr::MemberAccess { object, .. } => {
            if let Expr::Ident(id) = object.as_ref() {
                if !starts_uppercase(&id.name)
                    && !bound.contains(id.name.as_str())
                    && !is_builtin_name(&id.name)
                {
                    diagnostics.push(
                        Diagnostic::error(
                            id.span,
                            format!(
                                "Rule '{rule_name}' references '{}' but no matching binding exists in context, trigger params, default instances, or local lets.",
                                id.name
                            ),
                        )
                        .with_code("allium.rule.undefinedBinding"),
                    );
                }
            }
        }
        Expr::Comparison { left, right, .. } => {
            check_unbound_roots(left, bound, rule_name, diagnostics);
            check_unbound_roots(right, bound, rule_name, diagnostics);
        }
        Expr::LogicalOp { left, right, .. } => {
            check_unbound_roots(left, bound, rule_name, diagnostics);
            check_unbound_roots(right, bound, rule_name, diagnostics);
        }
        Expr::Block { items, .. } => {
            let mut block_bound = bound.clone();
            for item in items {
                if let Expr::LetExpr { name, value, .. } = item {
                    check_unbound_roots(value, &block_bound, rule_name, diagnostics);
                    block_bound.insert(name.name.as_str());
                } else {
                    check_unbound_roots(item, &block_bound, rule_name, diagnostics);
                }
            }
        }
        Expr::For { binding, collection, body, .. } => {
            check_unbound_roots(collection, bound, rule_name, diagnostics);
            // Skip filter (where clause) — fields are implicitly scoped to the binding
            let mut inner = bound.clone();
            match binding {
                ForBinding::Single(id) => { inner.insert(id.name.as_str()); }
                ForBinding::Destructured(ids, _) => {
                    for id in ids {
                        inner.insert(id.name.as_str());
                    }
                }
            }
            check_unbound_roots(body, &inner, rule_name, diagnostics);
        }
        Expr::BinaryOp { left, right, .. } => {
            check_unbound_roots(left, bound, rule_name, diagnostics);
            check_unbound_roots(right, bound, rule_name, diagnostics);
        }
        Expr::Call { function, args, .. } => {
            // The function position is checked too, so `xs.contains(..)` reports
            // an unbound `xs`. `Entity.method(..)` is exempt via the uppercase
            // test on the member-access root.
            check_unbound_roots(function, bound, rule_name, diagnostics);
            // Collect lambda params from any arg — they scope over all args
            let mut call_bound = bound.clone();
            for a in args {
                if let CallArg::Positional(Expr::Lambda { param, .. }) = a {
                    if let Expr::Ident(id) = param.as_ref() {
                        call_bound.insert(id.name.as_str());
                    }
                }
            }
            for a in args {
                match a {
                    CallArg::Positional(Expr::Lambda { body, .. }) => {
                        check_unbound_roots(body, &call_bound, rule_name, diagnostics);
                    }
                    CallArg::Positional(e) => {
                        check_unbound_roots(e, &call_bound, rule_name, diagnostics);
                    }
                    CallArg::Named(n) => check_unbound_roots(&n.value, &call_bound, rule_name, diagnostics),
                }
            }
        }
        Expr::Not { operand, .. }
        | Expr::Exists { operand, .. }
        | Expr::NotExists { operand, .. } => {
            check_unbound_roots(operand, bound, rule_name, diagnostics);
        }
        Expr::In { element, collection, .. } | Expr::NotIn { element, collection, .. } => {
            check_unbound_roots(element, bound, rule_name, diagnostics);
            check_unbound_roots(collection, bound, rule_name, diagnostics);
        }
        Expr::Conditional { branches, else_body, .. } => {
            for b in branches {
                check_unbound_roots(&b.condition, bound, rule_name, diagnostics);
                check_unbound_roots(&b.body, bound, rule_name, diagnostics);
            }
            if let Some(body) = else_body {
                check_unbound_roots(body, bound, rule_name, diagnostics);
            }
        }
        _ => {}
    }
}

fn is_builtin_name(name: &str) -> bool {
    matches!(name, "config" | "now" | "this" | "within" | "true" | "false" | "null")
}

// ---------------------------------------------------------------------------
// 13. Duplicate let bindings
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    fn check_duplicate_let_bindings(&mut self) {
        for rule in self.blocks(BlockKind::Rule) {
            let mut seen: HashMap<&str, Span> = HashMap::new();
            self.check_duplicate_lets_in_items(&rule.items, &mut seen);
        }
    }

    fn check_duplicate_lets_in_items<'b>(
        &mut self,
        items: &'b [BlockItem],
        seen: &mut HashMap<&'b str, Span>,
    ) {
        for item in items {
            match &item.kind {
                BlockItemKind::Let { name, .. } => {
                    if seen.contains_key(name.name.as_str()) {
                        self.push(
                            Diagnostic::error(
                                name.span,
                                format!("Duplicate let binding '{}' in this rule.", name.name),
                            )
                            .with_code("allium.let.duplicateBinding"),
                        );
                    } else {
                        seen.insert(&name.name, name.span);
                    }
                }
                BlockItemKind::ForBlock { items, .. } => {
                    self.check_duplicate_lets_in_items(items, seen);
                }
                BlockItemKind::IfBlock {
                    branches,
                    else_items,
                } => {
                    for b in branches {
                        self.check_duplicate_lets_in_items(&b.items, seen);
                    }
                    if let Some(items) = else_items {
                        self.check_duplicate_lets_in_items(items, seen);
                    }
                }
                BlockItemKind::Clause { value, .. } => {
                    self.check_duplicate_lets_in_expr(value, seen);
                }
                _ => {}
            }
        }
    }

    fn check_duplicate_lets_in_expr<'b>(
        &mut self,
        expr: &'b Expr,
        seen: &mut HashMap<&'b str, Span>,
    ) {
        match expr {
            Expr::LetExpr { name, value, .. } => {
                if seen.contains_key(name.name.as_str()) {
                    self.push(
                        Diagnostic::error(
                            name.span,
                            format!("Duplicate let binding '{}' in this rule.", name.name),
                        )
                        .with_code("allium.let.duplicateBinding"),
                    );
                } else {
                    seen.insert(&name.name, name.span);
                }
                self.check_duplicate_lets_in_expr(value, seen);
            }
            Expr::Block { items, .. } => {
                for item in items {
                    self.check_duplicate_lets_in_expr(item, seen);
                }
            }
            Expr::For { body, .. } => {
                self.check_duplicate_lets_in_expr(body, seen);
            }
            Expr::Conditional { branches, else_body, .. } => {
                for b in branches {
                    self.check_duplicate_lets_in_expr(&b.body, seen);
                }
                if let Some(body) = else_body {
                    self.check_duplicate_lets_in_expr(body, seen);
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// 14. Config undefined references
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    fn check_config_undefined_references(&mut self) {
        let mut config_params: HashSet<&str> = HashSet::new();
        for config in self.blocks(BlockKind::Config) {
            for item in &config.items {
                if let BlockItemKind::Assignment { name, .. } = &item.kind {
                    config_params.insert(&name.name);
                }
            }
        }

        // Walk all expressions looking for config.field references. In a config
        // block only qualified `alias/config.param` references are checked: a
        // config default may read an imported module's parameter.
        for d in &self.module.declarations {
            match d {
                Decl::Block(b) => {
                    let params = (b.kind != BlockKind::Config).then_some(&config_params);
                    for item in &b.items {
                        self.check_config_refs_in_item(&item.kind, params);
                    }
                }
                Decl::Invariant(inv) => {
                    self.check_config_refs_in_expr(&inv.body, Some(&config_params));
                }
                _ => {}
            }
        }
    }

    /// `alias/config.param` where the aliased module, in the check set, declares
    /// a config block without `param`. A module without a config block draws
    /// `allium.reference.unknownName` on `alias/config` instead, and a target
    /// outside the check set is unknowable.
    fn check_qualified_config_ref(&mut self, alias: &str, field: &Ident) {
        let Some(offered) = self.imported_referenced_triggers.and_then(|m| m.get(alias)) else {
            return;
        };
        if offered.contains("config") && !offered.contains(&format!("config.{}", field.name)) {
            self.push(
                Diagnostic::warning(
                    field.span,
                    format!(
                        "Config reference '{alias}/config.{}' is not declared in the config block of imported module '{alias}'.",
                        field.name
                    ),
                )
                .with_code("allium.config.undefinedReference"),
            );
        }
    }

    /// `params` — the local config parameters, or `None` where unqualified
    /// `config.field` references are not checked.
    fn check_config_refs_in_item(
        &mut self,
        kind: &BlockItemKind,
        params: Option<&HashSet<&str>>,
    ) {
        match kind {
            BlockItemKind::Clause { value, .. }
            | BlockItemKind::Assignment { value, .. }
            | BlockItemKind::ParamAssignment { value, .. }
            | BlockItemKind::Let { value, .. }
            | BlockItemKind::FieldWithWhen { value, .. } => {
                self.check_config_refs_in_expr(value, params);
            }
            BlockItemKind::ForBlock { collection, filter, items, .. } => {
                self.check_config_refs_in_expr(collection, params);
                if let Some(f) = filter {
                    self.check_config_refs_in_expr(f, params);
                }
                for item in items {
                    self.check_config_refs_in_item(&item.kind, params);
                }
            }
            BlockItemKind::IfBlock { branches, else_items } => {
                for b in branches {
                    self.check_config_refs_in_expr(&b.condition, params);
                    for item in &b.items {
                        self.check_config_refs_in_item(&item.kind, params);
                    }
                }
                if let Some(items) = else_items {
                    for item in items {
                        self.check_config_refs_in_item(&item.kind, params);
                    }
                }
            }
            _ => {}
        }
    }

    fn check_config_refs_in_expr(&mut self, expr: &Expr, params: Option<&HashSet<&str>>) {
        match expr {
            Expr::MemberAccess { object, field, .. } => {
                if let Expr::QualifiedName(QualifiedName { qualifier: Some(alias), name, .. }) =
                    object.as_ref()
                {
                    if name == "config" {
                        self.check_qualified_config_ref(alias, field);
                        return;
                    }
                }
                if let (Expr::Ident(id), Some(params)) = (object.as_ref(), params) {
                    if id.name == "config" && !params.contains(field.name.as_str()) {
                        self.push(
                            Diagnostic::warning(
                                field.span,
                                format!(
                                    "Config reference 'config.{}' is not declared in any config block.",
                                    field.name
                                ),
                            )
                            .with_code("allium.config.undefinedReference"),
                        );
                        return;
                    }
                }
                self.check_config_refs_in_expr(object, params);
            }
            Expr::Call { function, args, .. } => {
                self.check_config_refs_in_expr(function, params);
                for a in args {
                    match a {
                        CallArg::Positional(e) => self.check_config_refs_in_expr(e, params),
                        CallArg::Named(n) => self.check_config_refs_in_expr(&n.value, params),
                    }
                }
            }
            Expr::BinaryOp { left, right, .. }
            | Expr::Comparison { left, right, .. }
            | Expr::LogicalOp { left, right, .. }
            | Expr::Pipe { left, right, .. }
            | Expr::NullCoalesce { left, right, .. } => {
                self.check_config_refs_in_expr(left, params);
                self.check_config_refs_in_expr(right, params);
            }
            Expr::Not { operand, .. }
            | Expr::Exists { operand, .. }
            | Expr::NotExists { operand, .. } => {
                self.check_config_refs_in_expr(operand, params);
            }
            Expr::Block { items, .. } => {
                for item in items {
                    self.check_config_refs_in_expr(item, params);
                }
            }
            Expr::Conditional { branches, else_body, .. } => {
                for b in branches {
                    self.check_config_refs_in_expr(&b.condition, params);
                    self.check_config_refs_in_expr(&b.body, params);
                }
                if let Some(body) = else_body {
                    self.check_config_refs_in_expr(body, params);
                }
            }
            Expr::For { collection, filter, body, .. } => {
                self.check_config_refs_in_expr(collection, params);
                if let Some(f) = filter {
                    self.check_config_refs_in_expr(f, params);
                }
                self.check_config_refs_in_expr(body, params);
            }
            // `Binding` is a `when: name: expr` trigger, e.g. a temporal one
            // reading `config.timeout`.
            Expr::Binding { value, .. } | Expr::LetExpr { value, .. } => {
                self.check_config_refs_in_expr(value, params);
            }
            Expr::Lambda { body, .. } => {
                self.check_config_refs_in_expr(body, params);
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Dotted alias references (#97, #137)
// ---------------------------------------------------------------------------

impl Ctx<'_> {
    /// `x.Name` where `x` resolves to a `use` alias is an error: the language
    /// writes cross-module references as `x/Name` (#97). Whether `x` resolves
    /// to the alias is a question of scope, not spelling. A field of the
    /// enclosing type, a trigger parameter, a `let`, a `for` variable, a lambda
    /// parameter, a surface binding, a `given` binding or a default instance
    /// named `x` shadows the alias, and `x.name` is then member access (#137).
    ///
    /// The check reports only what it can prove. Inside a `where`, `with` or
    /// `for … where` predicate, unqualified names resolve to the fields of the
    /// element first, and those fields are not known without types, so no
    /// reference there is reported. A variant whose base is not declared in
    /// this module is skipped for the same reason.
    /// Reports `alias.Member`, which is never a cross-module reference, and
    /// returns `alias/name` written with a lowercase name, which parses as a
    /// division, so the caller can check it like any qualified reference.
    /// Both only count where no binding spelled like the alias is in scope.
    fn check_dotted_alias_references(&mut self, aliases: &HashSet<&str>) -> Vec<(String, String, Span)> {
        if aliases.is_empty() {
            return Vec::new();
        }
        let mut globals: Vec<&str> = vec!["config"];
        for d in &self.module.declarations {
            match d {
                Decl::Default(def) => globals.push(&def.name.name),
                Decl::Block(b) if b.kind == BlockKind::Given => {
                    globals.extend(item_names(&b.items));
                }
                _ => {}
            }
        }
        let fields_of = |name: &str| -> Option<Vec<&str>> {
            self.module.declarations.iter().find_map(|d| match d {
                Decl::Block(b)
                    if matches!(
                        b.kind,
                        BlockKind::Entity | BlockKind::ExternalEntity | BlockKind::Value
                    ) && b.name.as_ref().is_some_and(|n| n.name == name) =>
                {
                    Some(item_names(&b.items))
                }
                _ => None,
            })
        };

        let mut walk = DottedAliasWalk {
            aliases,
            found: Vec::new(),
            divisions: Vec::new(),
        };
        for d in &self.module.declarations {
            let mut scope = globals.clone();
            match d {
                Decl::Block(b) => match b.kind {
                    BlockKind::Rule | BlockKind::Surface => {
                        for item in &b.items {
                            match &item.kind {
                                BlockItemKind::Clause { keyword, value } if keyword == "when" => {
                                    let mut bound = HashSet::new();
                                    collect_bound_names(value, &mut bound);
                                    scope.extend(bound);
                                }
                                BlockItemKind::Clause { value: Expr::Binding { name, .. }, .. } => {
                                    scope.push(&name.name);
                                }
                                // A surface's `name: expr` item binds a value
                                // its other clauses navigate.
                                BlockItemKind::Assignment { name, .. } if b.kind == BlockKind::Surface => {
                                    scope.push(&name.name);
                                }
                                _ => {}
                            }
                        }
                        walk.items(&b.items, &scope);
                    }
                    BlockKind::Enum | BlockKind::Given | BlockKind::Contract => {}
                    // Entities, values, config and actors: every item name
                    // is in scope throughout the block.
                    _ => {
                        scope.extend(item_names(&b.items));
                        walk.items(&b.items, &scope);
                    }
                },
                Decl::Variant(v) => {
                    let base = match &v.base {
                        Expr::Ident(id) => Some(id.name.as_str()),
                        Expr::JoinLookup { entity, .. } => expr_as_ident(entity),
                        _ => None,
                    };
                    let Some(base_fields) = base.and_then(fields_of) else {
                        continue;
                    };
                    scope.extend(base_fields);
                    scope.extend(item_names(&v.items));
                    walk.items(&v.items, &scope);
                }
                Decl::Invariant(inv) => walk.expr(&inv.body, &scope),
                Decl::Default(def) => walk.expr(&def.value, &scope),
                Decl::Use(_) | Decl::Deferred(_) | Decl::OpenQuestion(_) => {}
            }
        }

        for (object, field) in walk.found {
            self.push(
                Diagnostic::error(
                    object.span.merge(field.span),
                    format!(
                        "'{}.{}' is not a cross-module reference. Write '{}/{}'.",
                        object.name, field.name, object.name, field.name
                    ),
                )
                .with_code("allium.reference.dottedAlias"),
            );
        }
        walk.divisions
            .into_iter()
            .map(|(alias, name)| (alias.name.clone(), name.name.clone(), alias.span.merge(name.span)))
            .collect()
    }
}

/// The names a block's items declare: fields, relationships, derived values
/// and `name: value` items.
fn item_names(items: &[BlockItem]) -> Vec<&str> {
    items
        .iter()
        .filter_map(|item| match &item.kind {
            BlockItemKind::Assignment { name, .. }
            | BlockItemKind::ParamAssignment { name, .. }
            | BlockItemKind::FieldWithWhen { name, .. } => Some(name.name.as_str()),
            _ => None,
        })
        .collect()
}

/// A lexically scoped walk that records `x.member` where `x` is a `use` alias
/// and no binding named `x` is in scope. `scope` holds every name bound at the
/// current point; predicate bodies, whose unqualified names may be element
/// fields, are not entered.
struct DottedAliasWalk<'a, 's> {
    aliases: &'s HashSet<&'a str>,
    found: Vec<(&'a Ident, &'a Ident)>,
    /// `alias/name`: a lowercase qualified name, which parses as a division.
    divisions: Vec<(&'a Ident, &'a Ident)>,
}

impl<'a> DottedAliasWalk<'a, '_> {
    fn items(&mut self, items: &'a [BlockItem], parent: &[&'a str]) {
        // A `let` at a block level is visible throughout that level.
        let mut scope = parent.to_vec();
        for item in items {
            if let BlockItemKind::Let { name, .. } = &item.kind {
                scope.push(&name.name);
            }
        }
        for item in items {
            match &item.kind {
                BlockItemKind::Clause { value, .. }
                | BlockItemKind::Assignment { value, .. }
                | BlockItemKind::Let { value, .. }
                | BlockItemKind::PathAssignment { value, .. }
                | BlockItemKind::InvariantBlock { body: value, .. }
                | BlockItemKind::FieldWithWhen { value, .. } => self.expr(value, &scope),
                BlockItemKind::ParamAssignment { params, value, .. } => {
                    let mut inner = scope.clone();
                    inner.extend(params.iter().map(|p| p.name.as_str()));
                    self.expr(value, &inner);
                }
                BlockItemKind::ForBlock {
                    binding,
                    collection,
                    items,
                    ..
                } => {
                    // The filter is a predicate over the element; skipped.
                    self.expr(collection, &scope);
                    let mut inner = scope.clone();
                    push_for_binding(binding, &mut inner);
                    self.items(items, &inner);
                }
                BlockItemKind::IfBlock {
                    branches,
                    else_items,
                } => {
                    for b in branches {
                        self.expr(&b.condition, &scope);
                        self.items(&b.items, &scope);
                    }
                    if let Some(items) = else_items {
                        self.items(items, &scope);
                    }
                }
                // A signature names only types; it holds no expressions.
                BlockItemKind::Signature { .. }
                | BlockItemKind::EnumVariant { .. }
                | BlockItemKind::OpenQuestion { .. }
                | BlockItemKind::ContractsClause { .. }
                | BlockItemKind::Annotation(_)
                | BlockItemKind::TransitionsBlock(_) => {}
            }
        }
    }

    fn expr(&mut self, expr: &'a Expr, scope: &[&'a str]) {
        match expr {
            Expr::MemberAccess { object, field, .. } | Expr::OptionalAccess { object, field, .. } => {
                if let Expr::Ident(id) = object.as_ref() {
                    if self.aliases.contains(id.name.as_str()) && !scope.contains(&id.name.as_str()) {
                        self.found.push((id, field));
                    }
                }
                self.expr(object, scope);
            }
            Expr::BinaryOp { left, op: BinaryOp::Div, right, .. } => {
                if let Expr::Ident(alias) = left.as_ref() {
                    let mut head = right.as_ref();
                    while let Expr::MemberAccess { object, .. } | Expr::OptionalAccess { object, .. } = head {
                        head = object;
                    }
                    // Written without spaces (`team/name`); `team / name` reads
                    // as division and is always arithmetic.
                    if let Expr::Ident(name) = head {
                        if alias.span.end + 1 == name.span.start
                            && self.aliases.contains(alias.name.as_str())
                            && !scope.contains(&alias.name.as_str())
                        {
                            self.divisions.push((alias, name));
                        }
                    }
                }
                self.expr(left, scope);
                self.expr(right, scope);
            }
            // Predicates whose unqualified names resolve to element fields.
            Expr::Where { source, .. } | Expr::With { source, .. } => self.expr(source, scope),
            Expr::Lambda { param, body, .. } => {
                let mut inner = scope.to_vec();
                let mut params = HashSet::new();
                collect_pattern_names(param, &mut params);
                inner.extend(params);
                self.expr(body, &inner);
            }
            Expr::For {
                binding,
                collection,
                body,
                ..
            } => {
                self.expr(collection, scope);
                let mut inner = scope.to_vec();
                push_for_binding(binding, &mut inner);
                self.expr(body, &inner);
            }
            Expr::Block { items, .. } => {
                // A `let` inside a block is visible to the statements after it.
                let mut inner = scope.to_vec();
                for item in items {
                    self.expr(item, &inner);
                    if let Expr::LetExpr { name, .. } = item {
                        inner.push(&name.name);
                    }
                }
            }
            Expr::LetExpr { value, .. } => self.expr(value, scope),
            Expr::Binding { value, .. } => self.expr(value, scope),
            Expr::Call { function, args, .. } => {
                self.expr(function, scope);
                for a in args {
                    match a {
                        CallArg::Positional(e) => self.expr(e, scope),
                        CallArg::Named(n) => self.expr(&n.value, scope),
                    }
                }
            }
            Expr::JoinLookup { entity, fields, .. } => {
                self.expr(entity, scope);
                for f in fields {
                    if let Some(v) = &f.value {
                        self.expr(v, scope);
                    }
                }
            }
            Expr::ObjectLiteral { fields, .. } => {
                for f in fields {
                    self.expr(&f.value, scope);
                }
            }
            Expr::SetLiteral { elements, .. } | Expr::ListLiteral { elements, .. } => {
                for e in elements {
                    self.expr(e, scope);
                }
            }
            Expr::Conditional {
                branches,
                else_body,
                ..
            } => {
                for b in branches {
                    self.expr(&b.condition, scope);
                    self.expr(&b.body, scope);
                }
                if let Some(body) = else_body {
                    self.expr(body, scope);
                }
            }
            Expr::BinaryOp { left, right, .. }
            | Expr::Comparison { left, right, .. }
            | Expr::LogicalOp { left, right, .. }
            | Expr::NullCoalesce { left, right, .. }
            | Expr::Pipe { left, right, .. } => {
                self.expr(left, scope);
                self.expr(right, scope);
            }
            Expr::In {
                element,
                collection,
                ..
            }
            | Expr::NotIn {
                element,
                collection,
                ..
            } => {
                self.expr(element, scope);
                self.expr(collection, scope);
            }
            Expr::TransitionsTo {
                subject, new_state, ..
            }
            | Expr::Becomes {
                subject, new_state, ..
            } => {
                self.expr(subject, scope);
                self.expr(new_state, scope);
            }
            Expr::WhenGuard {
                action, condition, ..
            } => {
                // In `provides: Act(viewer, task) when task.status = open`,
                // the entry's arguments are in scope in its guard: those
                // matching no surface binding are inputs from the party.
                self.expr(action, scope);
                let mut inner = scope.to_vec();
                if let Expr::Call { args, .. } = action.as_ref() {
                    for a in args {
                        if let CallArg::Positional(Expr::Ident(id)) = a {
                            inner.push(&id.name);
                        }
                    }
                }
                self.expr(condition, &inner);
            }
            Expr::Not { operand, .. }
            | Expr::Exists { operand, .. }
            | Expr::NotExists { operand, .. }
            | Expr::TypeOptional { inner: operand, .. } => self.expr(operand, scope),
            Expr::ProjectionMap { source, .. } => self.expr(source, scope),
            Expr::GenericType { name, args, .. } => {
                self.expr(name, scope);
                for a in args {
                    self.expr(a, scope);
                }
            }
            Expr::Ident(_)
            | Expr::QualifiedName(_)
            | Expr::StringLiteral(_)
            | Expr::BacktickLiteral { .. }
            | Expr::NumberLiteral { .. }
            | Expr::BoolLiteral { .. }
            | Expr::Null { .. }
            | Expr::Now { .. }
            | Expr::This { .. }
            | Expr::Within { .. }
            | Expr::DurationLiteral { .. } => {}
        }
    }
}

fn push_for_binding<'a>(binding: &'a ForBinding, scope: &mut Vec<&'a str>) {
    match binding {
        ForBinding::Single(id) => scope.push(&id.name),
        ForBinding::Destructured(ids, _) => scope.extend(ids.iter().map(|id| id.name.as_str())),
    }
}

/// The names a lambda parameter pattern binds (`x`, `(a, b)`).
fn collect_pattern_names<'a>(pattern: &'a Expr, out: &mut HashSet<&'a str>) {
    match pattern {
        Expr::Ident(id) => {
            out.insert(&id.name);
        }
        Expr::SetLiteral { elements, .. } | Expr::ListLiteral { elements, .. } => {
            for e in elements {
                collect_pattern_names(e, out);
            }
        }
        Expr::Block { items, .. } => {
            for e in items {
                collect_pattern_names(e, out);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Shared helpers: AST walking
// ---------------------------------------------------------------------------

/// The parameter types and return type of a contract signature, in source
/// order. Empty for any other item.
fn signature_types(kind: &BlockItemKind) -> impl Iterator<Item = &Expr> {
    let (params, return_type) = match kind {
        BlockItemKind::Signature {
            params,
            return_type,
            ..
        } => (params.as_slice(), Some(return_type)),
        _ => (&[][..], None),
    };
    params.iter().map(|p| &p.type_expr).chain(return_type)
}

fn item_contains_ident(kind: &BlockItemKind, name: &str) -> bool {
    match kind {
        BlockItemKind::Clause { value, .. } => expr_contains_ident(value, name),
        BlockItemKind::Assignment { value, .. } => expr_contains_ident(value, name),
        BlockItemKind::ParamAssignment { value, .. } => expr_contains_ident(value, name),
        BlockItemKind::Let { value, .. } => expr_contains_ident(value, name),
        BlockItemKind::ForBlock {
            collection,
            filter,
            items,
            ..
        } => {
            expr_contains_ident(collection, name)
                || filter.as_ref().is_some_and(|f| expr_contains_ident(f, name))
                || items.iter().any(|i| item_contains_ident(&i.kind, name))
        }
        BlockItemKind::IfBlock {
            branches,
            else_items,
        } => {
            branches.iter().any(|b| {
                expr_contains_ident(&b.condition, name)
                    || b.items.iter().any(|i| item_contains_ident(&i.kind, name))
            }) || else_items
                .as_ref()
                .is_some_and(|items| items.iter().any(|i| item_contains_ident(&i.kind, name)))
        }
        BlockItemKind::PathAssignment { path, value } => {
            expr_contains_ident(path, name) || expr_contains_ident(value, name)
        }
        BlockItemKind::InvariantBlock { body, .. } => expr_contains_ident(body, name),
        BlockItemKind::FieldWithWhen { value, .. } => expr_contains_ident(value, name),
        BlockItemKind::Signature { .. } => signature_types(kind).any(|t| expr_contains_ident(t, name)),
        BlockItemKind::ContractsClause { .. }
        | BlockItemKind::EnumVariant { .. }
        | BlockItemKind::OpenQuestion { .. }
        | BlockItemKind::Annotation(_)
        | BlockItemKind::TransitionsBlock(_) => false,
    }
}

fn expr_contains_ident(expr: &Expr, name: &str) -> bool {
    match expr {
        Expr::Ident(id) => id.name == name,
        Expr::MemberAccess { object, .. } | Expr::OptionalAccess { object, .. } => {
            expr_contains_ident(object, name)
        }
        Expr::Call { function, args, .. } => {
            expr_contains_ident(function, name)
                || args.iter().any(|a| match a {
                    CallArg::Positional(e) => expr_contains_ident(e, name),
                    CallArg::Named(n) => expr_contains_ident(&n.value, name),
                })
        }
        Expr::JoinLookup { entity, fields, .. } => {
            expr_contains_ident(entity, name)
                || fields
                    .iter()
                    .any(|f| f.value.as_ref().is_some_and(|v| expr_contains_ident(v, name)))
        }
        Expr::BinaryOp { left, right, .. }
        | Expr::Comparison { left, right, .. }
        | Expr::LogicalOp { left, right, .. }
        | Expr::Pipe { left, right, .. }
        | Expr::NullCoalesce { left, right, .. } => {
            expr_contains_ident(left, name) || expr_contains_ident(right, name)
        }
        Expr::Not { operand, .. }
        | Expr::Exists { operand, .. }
        | Expr::NotExists { operand, .. }
        | Expr::TypeOptional { inner: operand, .. } => expr_contains_ident(operand, name),
        Expr::In { element, collection, .. } | Expr::NotIn { element, collection, .. } => {
            expr_contains_ident(element, name) || expr_contains_ident(collection, name)
        }
        Expr::Where {
            source, condition, ..
        }
        | Expr::With {
            source,
            predicate: condition,
            ..
        } => expr_contains_ident(source, name) || expr_contains_ident(condition, name),
        Expr::WhenGuard {
            action, condition, ..
        } => expr_contains_ident(action, name) || expr_contains_ident(condition, name),
        Expr::Lambda { param, body, .. } => {
            expr_contains_ident(param, name) || expr_contains_ident(body, name)
        }
        Expr::Binding { name: n, value, .. } => {
            n.name == name || expr_contains_ident(value, name)
        }
        Expr::SetLiteral { elements, .. } | Expr::ListLiteral { elements, .. } => {
            elements.iter().any(|e| expr_contains_ident(e, name))
        }
        Expr::ObjectLiteral { fields, .. } => {
            fields.iter().any(|f| expr_contains_ident(&f.value, name))
        }
        Expr::GenericType { name: n, args, .. } => {
            expr_contains_ident(n, name) || args.iter().any(|a| expr_contains_ident(a, name))
        }
        Expr::Conditional {
            branches,
            else_body,
            ..
        } => {
            branches.iter().any(|b| {
                expr_contains_ident(&b.condition, name) || expr_contains_ident(&b.body, name)
            }) || else_body
                .as_ref()
                .is_some_and(|e| expr_contains_ident(e, name))
        }
        Expr::For {
            collection,
            filter,
            body,
            ..
        } => {
            expr_contains_ident(collection, name)
                || filter
                    .as_ref()
                    .is_some_and(|f| expr_contains_ident(f, name))
                || expr_contains_ident(body, name)
        }
        Expr::TransitionsTo {
            subject, new_state, ..
        }
        | Expr::Becomes {
            subject, new_state, ..
        } => expr_contains_ident(subject, name) || expr_contains_ident(new_state, name),
        Expr::ProjectionMap { source, .. } => expr_contains_ident(source, name),
        Expr::LetExpr { value, .. } => expr_contains_ident(value, name),
        Expr::Block { items, .. } => items.iter().any(|e| expr_contains_ident(e, name)),
        Expr::QualifiedName(_)
        | Expr::StringLiteral(_)
        | Expr::BacktickLiteral { .. }
        | Expr::NumberLiteral { .. }
        | Expr::BoolLiteral { .. }
        | Expr::Null { .. }
        | Expr::Now { .. }
        | Expr::This { .. }
        | Expr::Within { .. }
        | Expr::DurationLiteral { .. } => false,
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diagnostic::Severity;
    use crate::parser::parse;

    fn analyze_src(src: &str) -> Vec<Diagnostic> {
        let input = if src.starts_with("-- allium:") {
            src.to_string()
        } else {
            format!("-- allium: 3\n{src}")
        };
        let result = parse(&input);
        analyze(&result.module, &input)
    }

    fn has_code(diagnostics: &[Diagnostic], code: &str) -> bool {
        diagnostics.iter().any(|d| d.code == Some(code))
    }

    fn count_code(diagnostics: &[Diagnostic], code: &str) -> usize {
        diagnostics.iter().filter(|d| d.code == Some(code)).count()
    }

    fn analyse_src(src: &str) -> crate::diagnostic::AnalyseResult {
        let input = if src.starts_with("-- allium:") {
            src.to_string()
        } else {
            format!("-- allium: 3\n{src}")
        };
        let result = parse(&input);
        analyse(&result.module, &input)
    }

    fn has_finding(result: &crate::diagnostic::AnalyseResult, finding_type: &str) -> bool {
        result.findings.iter().any(|f| f["type"] == finding_type)
    }

    // -- Suppression --

    #[test]
    fn suppression_on_previous_line() {
        let ds = analyze_src("entity A {\n  -- allium-ignore allium.field.unused\n  x: String\n}\n");
        assert!(!has_code(&ds, "allium.field.unused"));
    }

    #[test]
    fn suppression_all() {
        let ds = analyze_src("entity A {\n  -- allium-ignore all\n  x: String\n}\n");
        assert!(!has_code(&ds, "allium.field.unused"));
    }

    // -- Related surface references --

    #[test]
    fn related_clause_with_binding_and_guard() {
        let ds = analyze_src(
            "surface QuoteVersions {\n  facing user: User\n}\n\n\
             surface Dashboard {\n  facing user: User\n  related:\n    QuoteVersions(quote) when quote.version_count > 1\n}\n",
        );
        assert!(!has_code(&ds, "allium.surface.relatedUndefined"));
    }

    #[test]
    fn related_clause_reports_unknown_surface() {
        let ds = analyze_src(
            "surface Dashboard {\n  facing user: User\n  related:\n    MissingSurface\n}\n",
        );
        assert!(has_code(&ds, "allium.surface.relatedUndefined"));
    }

    // -- Discriminator --

    #[test]
    fn v1_capitalised_inline_enum() {
        let ds = analyze_src("entity Quote {\n  status: Quoted | OrderSubmitted | Filled\n}\n");
        assert!(has_code(&ds, "allium.sum.v1InlineEnum"));
    }

    // -- Unused bindings --

    #[test]
    fn discard_binding_no_warning() {
        let ds = analyze_src(
            "surface QuoteFeed {\n  facing _: Service\n  exposes:\n    System.status\n}\n",
        );
        assert!(!has_code(&ds, "allium.surface.unusedBinding"));
    }

    // -- Status state machine --

    const SHIP_103: &str = "entity Port {\n  name: String\n}\n\n\
        entity Fleet {\n  ports: Set<Port>\n  home: Port\n  flagship: Ship?\n}\n\n\
        entity Ship {\n  port: Port\n  status: afloat | sunk\n\n  \
        transitions status {\n    afloat -> sunk\n    terminal: sunk\n  }\n}\n\n\
        rule Sink {\n  when: SinkShip(ship)\n  requires: ship.status = afloat\n  \
        ensures: ship.status = sunk\n}\n\n";

    #[test]
    fn created_status_inside_ensures_for_is_an_assignment() {
        let src = format!(
            "{SHIP_103}rule Launch {{\n  when: fleet: Fleet.created\n  ensures:\n    \
             for p in fleet.ports:\n      Ship.created(port: p, status: afloat)\n}}\n"
        );
        let ds = analyze_src(&src);
        assert!(!has_code(&ds, "allium.status.unreachableValue"), "{ds:?}");
    }

    #[test]
    fn created_status_bound_by_let_is_an_assignment() {
        let src = format!(
            "{SHIP_103}rule Launch {{\n  when: fleet: Fleet.created\n  ensures:\n    \
             let ship = Ship.created(port: fleet.home, status: afloat)\n    \
             fleet.flagship = ship\n}}\n"
        );
        let ds = analyze_src(&src);
        assert!(!has_code(&ds, "allium.status.unreachableValue"), "{ds:?}");
    }

    #[test]
    fn created_with_undeclared_status_inside_for_is_still_an_error() {
        let src = format!(
            "{SHIP_103}rule Launch {{\n  when: fleet: Fleet.created\n  ensures:\n    \
             for p in fleet.ports:\n      Ship.created(port: p, status: docked)\n}}\n"
        );
        let ds = analyze_src(&src);
        assert!(has_code(&ds, "allium.created.invalidStatus"), "{ds:?}");
    }

    #[test]
    fn variable_status_assignment_suppresses_unreachable() {
        let ds = analyze_src(
            "entity Quote {\n  status: pending | quoted | filled\n}\n\n\
             rule ApplyStatusUpdate {\n  when: update: Quote.status becomes pending\n  \
             ensures: update.status = new_status\n}\n",
        );
        assert!(!has_code(&ds, "allium.status.unreachableValue"));
        assert!(!has_code(&ds, "allium.status.noExit"));
    }

    #[test]
    fn surface_param_types_disambiguate_shared_status_values() {
        // Two entities share the status value `active`. The rule bindings can
        // only be typed via the surface `provides:` parameter annotations.
        let ds = analyze_src(
            "entity Account {\n  status: active | suspended\n}\n\n\
             entity Subscription {\n  status: active | expired | cancelled\n}\n\n\
             surface AccountAdmin {\n  facing admin: Admin\n  provides:\n    \
             SuspendAccount(admin, account: Account)\n      when account.status = active\n    \
             ReinstateAccount(admin, account: Account)\n      when account.status = suspended\n}\n\n\
             surface SubscriptionAdmin {\n  facing admin: Admin\n  provides:\n    \
             CancelSubscription(admin, sub: Subscription)\n      when sub.status = active\n    \
             RenewSubscription(admin, sub: Subscription)\n      when sub.status != active\n    \
             ExpireSubscription(admin, sub: Subscription)\n      when sub.status = active\n}\n\n\
             rule AccountSuspended {\n  when: SuspendAccount(admin, account)\n  \
             requires: account.status = active\n  ensures: account.status = suspended\n}\n\n\
             rule AccountReinstated {\n  when: ReinstateAccount(admin, account)\n  \
             requires: account.status = suspended\n  ensures: account.status = active\n}\n\n\
             rule SubscriptionCancelled {\n  when: CancelSubscription(admin, sub)\n  \
             requires: sub.status = active\n  ensures: sub.status = cancelled\n}\n\n\
             rule SubscriptionExpired {\n  when: ExpireSubscription(admin, sub)\n  \
             requires: sub.status = active\n  ensures: sub.status = expired\n}\n\n\
             rule SubscriptionRenewed {\n  when: RenewSubscription(admin, sub)\n  \
             requires: sub.status != active\n  ensures: sub.status = active\n}\n",
        );
        assert!(!has_code(&ds, "allium.status.unreachableValue"));
        assert!(!has_code(&ds, "allium.status.noExit"));
    }

    #[test]
    fn negated_requires_counts_as_exit_for_complement_values() {
        // `requires: order.status != draft` must give every other status value
        // an exit edge, so none of them is reported as having no exit.
        let ds = analyze_src(
            "entity Order {\n  status: draft | submitted | approved | rejected\n}\n\n\
             rule OrderSubmitted {\n  when: SubmitOrder(clerk, order)\n  \
             requires: order.status = draft\n  ensures: order.status = submitted\n}\n\n\
             rule OrderApproved {\n  when: ApproveOrder(clerk, order)\n  \
             requires: order.status = submitted\n  ensures: order.status = approved\n}\n\n\
             rule OrderRejected {\n  when: RejectOrder(clerk, order)\n  \
             requires: order.status = submitted\n  ensures: order.status = rejected\n}\n\n\
             rule OrderReactivated {\n  when: ReactivateOrder(clerk, order)\n  \
             requires: order.status != draft\n  ensures: order.status = draft\n}\n",
        );
        assert!(!has_code(&ds, "allium.status.unreachableValue"));
        assert!(!has_code(&ds, "allium.status.noExit"));
    }

    // -- .created() status tracing (enhancement 1) --

    #[test]
    fn created_with_status_suppresses_unreachable() {
        let ds = analyze_src(
            "entity Order {\n  status: pending | confirmed\n  customer: String\n  \
             transitions status {\n    pending -> confirmed\n    terminal: confirmed\n  }\n}\n\n\
             rule PlaceOrder {\n  when: CustomerPlacesOrder(customer)\n  ensures:\n    \
             Order.created(\n      status: pending,\n      customer: customer\n    )\n}\n\n\
             rule ConfirmOrder {\n  when: SellerConfirms(seller, order)\n  \
             requires: order.status = pending\n  ensures: order.status = confirmed\n}\n",
        );
        assert!(!has_code(&ds, "allium.status.unreachableValue"));
    }

    #[test]
    fn created_omitting_status_warns() {
        let ds = analyze_src(
            "entity Order {\n  status: pending | confirmed\n  customer: String\n  \
             transitions status {\n    pending -> confirmed\n    terminal: confirmed\n  }\n}\n\n\
             rule PlaceOrder {\n  when: CustomerPlacesOrder(customer)\n  ensures:\n    \
             Order.created(\n      customer: customer\n    )\n}\n",
        );
        assert!(has_code(&ds, "allium.created.missingStatus"));
    }

    #[test]
    fn created_multiple_initial_statuses() {
        let ds = analyze_src(
            "entity Proposal {\n  status: draft | submitted | reviewed\n  author: String\n  \
             transitions status {\n    draft -> submitted\n    submitted -> reviewed\n    \
             terminal: reviewed\n  }\n}\n\n\
             rule CreateDraft {\n  when: AuthorStarts(author)\n  ensures:\n    \
             Proposal.created(status: draft, author: author)\n}\n\n\
             rule SubmitDirectly {\n  when: AuthorSubmits(author)\n  ensures:\n    \
             Proposal.created(status: submitted, author: author)\n}\n\n\
             rule Review {\n  when: ReviewerReviews(proposal)\n  \
             requires: proposal.status = submitted\n  ensures: proposal.status = reviewed\n}\n",
        );
        // draft and submitted are set via .created(), reviewed via ensures — none should be unreachable
        assert!(!has_code(&ds, "allium.status.unreachableValue"));
    }

    #[test]
    fn created_invalid_status_errors() {
        let ds = analyze_src(
            "entity Task {\n  status: open | in_progress | done\n  title: String\n  \
             transitions status {\n    open -> in_progress\n    in_progress -> done\n    \
             terminal: done\n  }\n}\n\n\
             rule ImportTask {\n  when: SystemImports(title)\n  ensures:\n    \
             Task.created(status: archived, title: title)\n}\n",
        );
        assert!(has_code(&ds, "allium.created.invalidStatus"));
    }

    #[test]
    fn created_without_transitions_no_missing_status_warning() {
        // Entity without transition graph: .created() omitting status should not warn
        let ds = analyze_src(
            "entity Note {\n  status: draft | published\n  content: String\n}\n\n\
             rule CreateNote {\n  when: UserCreates(content)\n  ensures:\n    \
             Note.created(content: content)\n}\n",
        );
        assert!(!has_code(&ds, "allium.created.missingStatus"));
    }

    // -- Terminal state suppression (enhancement 2) --

    #[test]
    fn terminal_declared_suppresses_no_exit() {
        let ds = analyze_src(
            "entity Subscription {\n  status: active | paused | completed | cancelled\n  \
             transitions status {\n    active -> paused\n    paused -> active\n    \
             active -> completed\n    active -> cancelled\n    paused -> cancelled\n    \
             terminal: completed, cancelled\n  }\n}\n\n\
             rule Activate {\n  when: UserActivates(user, subscription)\n  \
             requires: subscription.status = paused\n  ensures: subscription.status = active\n}\n\n\
             rule Pause {\n  when: UserPauses(user, subscription)\n  \
             requires: subscription.status = active\n  ensures: subscription.status = paused\n}\n\n\
             rule Complete {\n  when: PeriodEnds(subscription)\n  \
             requires: subscription.status = active\n  ensures: subscription.status = completed\n}\n\n\
             rule Cancel {\n  when: UserCancels(user, subscription)\n  \
             requires: subscription.status = active\n  ensures: subscription.status = cancelled\n}\n",
        );
        assert!(!has_code(&ds, "allium.status.noExit"));
    }

    #[test]
    fn non_terminal_no_exit_still_warns() {
        let ds = analyze_src(
            "entity Ticket {\n  status: open | stuck | resolved\n  \
             transitions status {\n    open -> stuck\n    open -> resolved\n    \
             terminal: resolved\n  }\n}\n\n\
             rule Escalate {\n  when: AgentEscalates(agent, ticket)\n  \
             requires: ticket.status = open\n  ensures: ticket.status = stuck\n}\n\n\
             rule Resolve {\n  when: AgentResolves(agent, ticket)\n  \
             requires: ticket.status = open\n  ensures: ticket.status = resolved\n}\n",
        );
        // 'stuck' is not terminal and has no exit — should warn
        assert!(has_code(&ds, "allium.status.noExit"));
    }

    // -- Cross-entity rule matching (enhancement 3) --

    #[test]
    fn cross_entity_trigger_param_recognised() {
        let ds = analyze_src(
            "entity InterviewSlot {\n  status: scheduled | confirmed | completed\n  \
             transitions status {\n    scheduled -> confirmed\n    \
             confirmed -> completed\n    terminal: completed\n  }\n}\n\n\
             rule CreateSlot {\n  when: RecruiterSchedules(time)\n  ensures:\n    \
             InterviewSlot.created(status: scheduled)\n}\n\n\
             rule ConfirmSlot {\n  when: InterviewerConfirms(interviewer, slot)\n  \
             requires: slot.status = scheduled\n  ensures: slot.status = confirmed\n}\n\n\
             rule CompleteSlot {\n  when: InterviewerSubmits(interviewer, slot)\n  \
             requires: slot.status = confirmed\n  ensures: slot.status = completed\n}\n",
        );
        // Cross-entity rules should be recognised — no false positives on InterviewSlot
        assert!(!ds.iter().any(|d| {
            d.code == Some("allium.status.unreachableValue")
                && d.message.contains("InterviewSlot")
        }));
        assert!(!ds.iter().any(|d| {
            d.code == Some("allium.status.noExit") && d.message.contains("InterviewSlot")
        }));
    }

    #[test]
    fn cross_entity_undeclared_transition() {
        let ds = analyze_src(
            "entity InterviewSlot {\n  status: scheduled | confirmed | completed\n  \
             transitions status {\n    scheduled -> confirmed\n    \
             confirmed -> completed\n    terminal: completed\n  }\n}\n\n\
             rule ConfirmSlot {\n  when: InterviewerConfirms(interviewer, slot)\n  \
             requires: slot.status = completed\n  ensures: slot.status = confirmed\n}\n",
        );
        assert!(has_code(&ds, "allium.status.undeclaredTransition"));
    }

    #[test]
    fn ensures_status_value_not_in_enum_is_error() {
        let ds = analyze_src(
            "entity Book {\n  status: available | on_loan\n}\n\n\
             rule Return {\n  when: book: Book.status transitions_to on_loan\n  \
             ensures: book.status = availble\n}\n",
        );
        let undefined: Vec<_> = ds
            .iter()
            .filter(|d| d.code == Some("allium.status.undefinedValue"))
            .collect();
        assert_eq!(undefined.len(), 1, "{ds:?}");
        assert!(undefined[0].message.contains("'availble'"), "{ds:?}");
        assert!(undefined[0].message.contains("Book.status"), "{ds:?}");
    }

    #[test]
    fn nested_ensures_status_value_not_in_enum_is_error() {
        let ds = analyze_src(
            "entity Book {\n  status: available | on_loan\n}\n\n\
             entity Loan {\n  book: Book\n  status: open | returned\n}\n\n\
             rule Return {\n  when: MemberReturns(loan)\n  \
             requires: loan.status = open\n  ensures: loan.status = returned\n  \
             ensures: loan.book.status = availble\n}\n",
        );
        assert!(
            ds.iter().any(|d| d.code == Some("allium.status.undefinedValue")
                && d.message.contains("'availble'")
                && d.message.contains("Book.status")),
            "{ds:?}"
        );
    }

    #[test]
    fn ensures_status_value_in_enum_is_not_error() {
        let ds = analyze_src(
            "entity Book {\n  status: available | on_loan\n}\n\n\
             rule Return {\n  when: book: Book.status transitions_to on_loan\n  \
             ensures: book.status = available\n}\n",
        );
        assert!(!has_code(&ds, "allium.status.undefinedValue"), "{ds:?}");
    }

    #[test]
    fn nested_entity_status_recognised() {
        let ds = analyze_src(
            "entity Order {\n  status: placed | paid\n  payment: Payment\n  \
             transitions status {\n    placed -> paid\n    terminal: paid\n  }\n}\n\n\
             entity Payment {\n  status: pending | captured | failed\n  \
             transitions status {\n    pending -> captured\n    pending -> failed\n    \
             terminal: captured, failed\n  }\n}\n\n\
             rule CapturePayment {\n  when: GatewayConfirms(order, ref)\n  \
             requires: order.payment.status = pending\n  \
             ensures: order.payment.status = captured\n}\n",
        );
        // Nested access should be recognised — no false positives on Payment
        assert!(!ds.iter().any(|d| {
            (d.code == Some("allium.status.unreachableValue")
                || d.code == Some("allium.status.noExit"))
                && d.message.contains("'captured'")
        }));
    }

    // -- Process completeness (enhancements 4-6) --

    #[test]
    fn dead_transition_missing_producer() {
        let r = analyse_src(
            "entity App {\n  status: submitted | screening | approved | rejected\n  \
             verified: Boolean\n  \
             transitions status {\n    submitted -> screening\n    screening -> approved\n    \
             screening -> rejected\n    terminal: approved, rejected\n  }\n}\n\n\
             rule Begin {\n  when: ReviewerStarts(reviewer, app)\n  \
             requires: app.status = submitted\n  ensures: app.status = screening\n}\n\n\
             rule Approve {\n  when: ReviewerApproves(reviewer, app)\n  \
             requires:\n    app.status = screening\n    app.verified = true\n  \
             ensures: app.status = approved\n}\n\n\
             rule Reject {\n  when: ReviewerRejects(reviewer, app)\n  \
             requires: app.status = screening\n  ensures: app.status = rejected\n}\n",
        );
        assert!(has_finding(&r, "dead_transition"));
        assert!(has_finding(&r, "missing_producer"));
    }

    #[test]
    fn satisfied_requires_no_dead_transition() {
        let r = analyse_src(
            "entity App {\n  status: submitted | screening | approved | rejected\n  \
             verified: Boolean\n  \
             transitions status {\n    submitted -> screening\n    screening -> approved\n    \
             screening -> rejected\n    terminal: approved, rejected\n  }\n}\n\n\
             rule Begin {\n  when: ReviewerStarts(reviewer, app)\n  \
             requires: app.status = submitted\n  ensures: app.status = screening\n}\n\n\
             rule Verify {\n  when: SystemVerifies(app, result)\n  \
             requires: app.status = screening\n  ensures: app.verified = result\n}\n\n\
             rule Approve {\n  when: ReviewerApproves(reviewer, app)\n  \
             requires:\n    app.status = screening\n    app.verified = true\n  \
             ensures: app.status = approved\n}\n\n\
             rule Reject {\n  when: ReviewerRejects(reviewer, app)\n  \
             requires: app.status = screening\n  ensures: app.status = rejected\n}\n",
        );
        assert!(!has_finding(&r, "dead_transition"));
        assert!(!has_finding(&r, "missing_producer"));
    }

    #[test]
    fn deadlock_detected() {
        let r = analyse_src(
            "entity Doc {\n  status: submitted | review | approved | rejected\n  \
             reviewer_assigned: Boolean\n  \
             transitions status {\n    submitted -> review\n    review -> approved\n    \
             review -> rejected\n    terminal: approved, rejected\n  }\n}\n\n\
             rule Submit {\n  when: AuthorSubmits(author, doc)\n  \
             requires: doc.status = submitted\n  ensures: doc.status = review\n}\n\n\
             rule Approve {\n  when: ReviewerApproves(reviewer, doc)\n  \
             requires:\n    doc.status = review\n    doc.reviewer_assigned = true\n  \
             ensures: doc.status = approved\n}\n\n\
             rule Reject {\n  when: ReviewerRejects(reviewer, doc)\n  \
             requires:\n    doc.status = review\n    doc.reviewer_assigned = true\n  \
             ensures: doc.status = rejected\n}\n",
        );
        assert!(has_finding(&r, "deadlock"));
    }

    #[test]
    fn no_deadlock_when_paths_open() {
        let r = analyse_src(
            "entity Invoice {\n  status: draft | sent | paid | void\n  \
             transitions status {\n    draft -> sent\n    draft -> void\n    \
             sent -> paid\n    sent -> void\n    terminal: paid, void\n  }\n}\n\n\
             rule Send {\n  when: AccountantSends(accountant, invoice)\n  \
             requires: invoice.status = draft\n  ensures: invoice.status = sent\n}\n\n\
             rule Pay {\n  when: PaymentReceived(invoice)\n  \
             requires: invoice.status = sent\n  ensures: invoice.status = paid\n}\n\n\
             rule VoidDraft {\n  when: AccountantVoids(accountant, invoice)\n  \
             requires: invoice.status = draft\n  ensures: invoice.status = void\n}\n\n\
             rule VoidSent {\n  when: AccountantVoids(accountant, invoice)\n  \
             requires: invoice.status = sent\n  ensures: invoice.status = void\n}\n",
        );
        assert!(!has_finding(&r, "deadlock"));
    }

    // -- Conflict detection (enhancement 7) --

    #[test]
    fn conflict_temporal_vs_external() {
        let r = analyse_src(
            "entity Membership {\n  status: active | expired | extended\n  \
             expires_at: Timestamp\n  \
             transitions status {\n    active -> expired\n    active -> extended\n    \
             terminal: expired, extended\n  }\n}\n\n\
             rule AutoExpire {\n  when: m: Membership.expires_at <= now\n  \
             requires: m.status = active\n  ensures: m.status = expired\n}\n\n\
             rule ManualExtend {\n  when: AdminExtends(admin, membership)\n  \
             requires: membership.status = active\n  ensures: membership.status = extended\n}\n",
        );
        assert!(has_finding(&r, "conflict"));
    }

    #[test]
    fn conflict_detected_when_effect_nested_in_branch() {
        // The conflicting `ensures` sits inside an `if`/`else`, so a
        // top-level-only walk of the rule body would miss it. The conflict must
        // still be found (branch-nesting invariance for conflict detection).
        let r = analyse_src(
            "entity Membership {\n  status: active | expired | extended\n  \
             expires_at: Timestamp\n  \
             transitions status {\n    active -> expired\n    active -> extended\n    \
             terminal: expired, extended\n  }\n}\n\n\
             rule AutoExpire {\n  when: m: Membership.expires_at <= now\n  \
             requires: m.status = active\n  ensures: m.status = expired\n}\n\n\
             rule ManualExtend {\n  when: AdminExtends(admin, membership, flag)\n  \
             requires: membership.status = active\n  \
             if flag:\n    ensures: membership.status = extended\n  \
             else:\n    ensures: membership.status = extended\n}\n",
        );
        assert!(has_finding(&r, "conflict"));
    }

    #[test]
    fn no_conflict_actor_choice() {
        let r = analyse_src(
            "entity LeaveRequest {\n  status: pending | approved | denied\n  \
             transitions status {\n    pending -> approved\n    pending -> denied\n    \
             terminal: approved, denied\n  }\n}\n\n\
             rule Approve {\n  when: ManagerApproves(manager, request)\n  \
             requires: request.status = pending\n  ensures: request.status = approved\n}\n\n\
             rule Deny {\n  when: ManagerDenies(manager, request)\n  \
             requires: request.status = pending\n  ensures: request.status = denied\n}\n",
        );
        assert!(!has_finding(&r, "conflict"));
    }

    // -- Invariant verification (enhancement 8) --

    #[test]
    fn invariant_violation_detected() {
        let r = analyse_src(
            "entity JobRole {\n  status: open | filled\n  \
             candidacies: Candidacy with role = this\n  \
             transitions status {\n    open -> filled\n    terminal: filled\n  }\n}\n\n\
             entity Candidacy {\n  status: active | hired | rejected\n  \
             role: JobRole\n  \
             transitions status {\n    active -> hired\n    active -> rejected\n    \
             terminal: hired, rejected\n  }\n}\n\n\
             rule Hire {\n  when: ManagerHires(manager, candidacy)\n  \
             requires: candidacy.status = active\n  \
             ensures: candidacy.status = hired\n}\n\n\
             invariant OneHirePerRole {\n  for a in Candidacies:\n    for b in Candidacies:\n      \
             a != b and a.role = b.role implies not (a.status = hired and b.status = hired)\n}\n",
        );
        assert!(has_finding(&r, "invariant_risk"));
    }

    #[test]
    fn invariant_guarded_no_violation() {
        let r = analyse_src(
            "entity JobRole {\n  status: open | filled\n  \
             candidacies: Candidacy with role = this\n  \
             transitions status {\n    open -> filled\n    terminal: filled\n  }\n}\n\n\
             entity Candidacy {\n  status: active | hired | rejected\n  \
             role: JobRole\n  \
             transitions status {\n    active -> hired\n    active -> rejected\n    \
             terminal: hired, rejected\n  }\n}\n\n\
             rule Hire {\n  when: ManagerHires(manager, candidacy)\n  \
             requires:\n    candidacy.status = active\n    candidacy.role.status = open\n  \
             ensures:\n    candidacy.status = hired\n    candidacy.role.status = filled\n}\n\n\
             invariant OneHirePerRole {\n  for a in Candidacies:\n    for b in Candidacies:\n      \
             a != b and a.role = b.role implies not (a.status = hired and b.status = hired)\n}\n",
        );
        assert!(!has_finding(&r, "invariant_risk"));
    }

    // -- External entity --

    #[test]
    fn external_entity_referenced_in_rules_info() {
        let ds = analyze_src(
            "external entity Client {\n  id: String\n}\n\n\
             rule IngestQuote {\n  when: RawQuoteReceived(data)\n  ensures:\n    Client.lookup(data.client_id)\n}\n",
        );
        let hint = ds.iter().find(|d| d.code == Some("allium.externalEntity.missingSourceHint"));
        assert!(hint.is_some());
        assert_eq!(hint.unwrap().severity, Severity::Info);
    }

    // -- Type references --

    #[test]
    fn undefined_type_reference() {
        let ds = analyze_src("entity Foo {\n  bar: MissingType\n}\n");
        assert!(has_code(&ds, "allium.type.undefinedReference"));
    }

    #[test]
    fn known_type_reference_ok() {
        let ds = analyze_src("entity Foo {\n  bar: String\n}\n");
        assert!(!has_code(&ds, "allium.type.undefinedReference"));
    }

    // -- Unreachable triggers --

    #[test]
    fn unreachable_trigger_reported() {
        let ds = analyze_src(
            "rule A {\n  when: ExternalEvent(x)\n  ensures: Done()\n}\n",
        );
        assert!(has_code(&ds, "allium.rule.unreachableTrigger"));
    }

    /// Helper for the cross-module unreachable-trigger tests: analyse `src`
    /// in multi-file mode with the given alias → trigger-names map.
    fn analyze_with_imports(
        src: &str,
        imports: &[(&str, &[&str])],
    ) -> Vec<Diagnostic> {
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let imported: HashMap<String, HashSet<String>> = imports
            .iter()
            .map(|(alias, triggers)| {
                (
                    alias.to_string(),
                    triggers.iter().map(|t| t.to_string()).collect(),
                )
            })
            .collect();
        analyze_with_cross_module(
            &result.module,
            &input,
            &HashSet::new(),
            &HashSet::new(),
            &imported,
            &HashMap::new(),
            &AmbiguousImports::default(),
            &ReverseContributions::default(),
            &HashMap::new(),
            &HashSet::new(),
        )
    }

    /// Helper for the ambiguous-import tests: analyse `src` in multi-file
    /// mode with the given ambiguous name → aliases and trigger → aliases
    /// maps. Trigger names in `triggers` are also registered as importable
    /// (reachable) from each listed alias, mirroring how the CLI builds both
    /// maps from the same targets.
    fn analyze_with_ambiguous(
        src: &str,
        names: &[(&str, &[&str])],
        triggers: &[(&str, &[&str])],
    ) -> Vec<Diagnostic> {
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let to_map = |entries: &[(&str, &[&str])]| -> HashMap<String, Vec<String>> {
            entries
                .iter()
                .map(|(name, aliases)| {
                    (
                        name.to_string(),
                        aliases.iter().map(|a| a.to_string()).collect(),
                    )
                })
                .collect()
        };
        let ambiguous = AmbiguousImports {
            names: to_map(names),
            triggers: to_map(triggers),
        };
        let mut imported: HashMap<String, HashSet<String>> = HashMap::new();
        for (trigger, aliases) in triggers {
            for alias in *aliases {
                imported
                    .entry(alias.to_string())
                    .or_default()
                    .insert(trigger.to_string());
            }
        }
        analyze_with_cross_module(
            &result.module,
            &input,
            &HashSet::new(),
            &HashSet::new(),
            &imported,
            &HashMap::new(),
            &ambiguous,
            &ReverseContributions::default(),
            &HashMap::new(),
            &HashSet::new(),
        )
    }

    #[test]
    fn qualified_trigger_suppressed_in_single_file_mode() {
        // Single-file analysis cannot see the imported module, so a
        // `use`-qualified subscription is never flagged (issue #19).
        let ds = analyze_src(
            "use \"./emitter.allium\" as emitter\n\nrule HandlePing {\n  when: emitter/Pinged(subject)\n  ensures: PingHandled(subject: subject)\n}\n",
        );
        assert!(!has_code(&ds, "allium.rule.unreachableTrigger"));
    }

    #[test]
    fn qualified_trigger_reachable_via_imported_module() {
        let ds = analyze_with_imports(
            "use \"./emitter.allium\" as emitter\n\nrule HandlePing {\n  when: emitter/Pinged(subject)\n  ensures: PingHandled(subject: subject)\n}\n",
            &[("emitter", &["Pinged"])],
        );
        assert!(!has_code(&ds, "allium.rule.unreachableTrigger"));
    }

    #[test]
    fn qualified_trigger_unreachable_when_imported_module_lacks_it() {
        let ds = analyze_with_imports(
            "use \"./emitter.allium\" as emitter\n\nrule HandlePing {\n  when: emitter/Pinged(subject)\n  ensures: PingHandled(subject: subject)\n}\n",
            &[("emitter", &["SomethingElse"])],
        );
        let flagged: Vec<&Diagnostic> = ds
            .iter()
            .filter(|d| d.code == Some("allium.rule.unreachableTrigger"))
            .collect();
        assert_eq!(flagged.len(), 1);
        assert!(flagged[0].message.contains("'emitter/Pinged'"));
        assert!(flagged[0].message.contains("imported module 'emitter'"));
    }

    #[test]
    fn qualified_trigger_suppressed_for_alias_outside_check_set() {
        // The alias's target did not resolve to a file in the check set
        // (external coordinate or missing file): reachability is unknowable.
        let ds = analyze_with_imports(
            "use \"github.com/allium-specs/oauth/abc\" as oauth\n\nrule Audit {\n  when: oauth/SessionCreated(session)\n  ensures: Logged(session: session)\n}\n",
            &[],
        );
        assert!(!has_code(&ds, "allium.rule.unreachableTrigger"));
    }

    #[test]
    fn unqualified_trigger_reachable_via_imported_module() {
        let ds = analyze_with_imports(
            "use \"./emitter.allium\" as emitter\n\nrule HandlePing {\n  when: Pinged(subject)\n  ensures: PingHandled(subject: subject)\n}\n",
            &[("emitter", &["Pinged"])],
        );
        assert!(!has_code(&ds, "allium.rule.unreachableTrigger"));
    }

    #[test]
    fn unqualified_trigger_still_flagged_when_no_import_emits_it() {
        let ds = analyze_with_imports(
            "use \"./emitter.allium\" as emitter\n\nrule HandlePing {\n  when: Pinged(subject)\n  ensures: PingHandled(subject: subject)\n}\n",
            &[("emitter", &["SomethingElse"])],
        );
        assert!(has_code(&ds, "allium.rule.unreachableTrigger"));
    }

    // -- Ambiguous unqualified imported references (issue #15) --

    #[test]
    fn ambiguous_trigger_subscription_warns() {
        let ds = analyze_with_ambiguous(
            "use \"./a.allium\" as a\nuse \"./b.allium\" as b\n\nrule HandlePing {\n  when: Pinged(subject)\n  ensures: PingHandled(subject: subject)\n}\n",
            &[],
            &[("Pinged", &["a", "b"])],
        );
        let diag = ds
            .iter()
            .find(|d| d.code == Some("allium.use.ambiguousReference"))
            .expect("ambiguous trigger subscription should warn");
        assert!(diag.message.contains("'a' and 'b'"), "message: {}", diag.message);
        assert!(diag.message.contains("a/Pinged"), "message: {}", diag.message);
        // The subscription is reachable, so it must not also be unreachable.
        assert!(!has_code(&ds, "allium.rule.unreachableTrigger"));
    }

    #[test]
    fn ambiguous_trigger_not_flagged_when_emitted_locally() {
        // A local emission resolves the subscription; imports are shadowed.
        let ds = analyze_with_ambiguous(
            "use \"./a.allium\" as a\nuse \"./b.allium\" as b\n\nrule Emit {\n  when: Start(x)\n  ensures: Pinged(subject: x)\n}\n\nrule HandlePing {\n  when: Pinged(subject)\n  ensures: PingHandled(subject: subject)\n}\n",
            &[],
            &[("Pinged", &["a", "b"])],
        );
        assert!(!has_code(&ds, "allium.use.ambiguousReference"));
    }

    #[test]
    fn qualified_trigger_subscription_not_flagged_as_ambiguous() {
        let ds = analyze_with_ambiguous(
            "use \"./a.allium\" as a\nuse \"./b.allium\" as b\n\nrule HandlePing {\n  when: a/Pinged(subject)\n  ensures: PingHandled(subject: subject)\n}\n",
            &[],
            &[("Pinged", &["a", "b"])],
        );
        assert!(!has_code(&ds, "allium.use.ambiguousReference"));
    }

    #[test]
    fn ambiguous_name_reference_warns() {
        let ds = analyze_with_ambiguous(
            "use \"./orders.allium\" as orders\nuse \"./billing.allium\" as billing\n\nrule Process {\n  when: OrderPlaced(order)\n  ensures: Invoice.created(id: order.id)\n}\n",
            &[("Invoice", &["billing", "orders"])],
            &[],
        );
        let diag = ds
            .iter()
            .find(|d| d.code == Some("allium.use.ambiguousReference"))
            .expect("ambiguous unqualified name should warn");
        assert!(
            diag.message.contains("'billing' and 'orders'"),
            "message: {}",
            diag.message
        );
        assert!(diag.message.contains("billing/Invoice"), "message: {}", diag.message);
    }

    #[test]
    fn ambiguous_name_shadowed_by_local_declaration() {
        let ds = analyze_with_ambiguous(
            "use \"./orders.allium\" as orders\nuse \"./billing.allium\" as billing\n\nentity Invoice {\n  id: String\n}\n\nrule Process {\n  when: OrderPlaced(order)\n  ensures: Invoice.created(id: order.id)\n}\n",
            &[("Invoice", &["billing", "orders"])],
            &[],
        );
        assert!(!has_code(&ds, "allium.use.ambiguousReference"));
    }

    #[test]
    fn ambiguous_name_flagged_once_per_name() {
        let ds = analyze_with_ambiguous(
            "use \"./orders.allium\" as orders\nuse \"./billing.allium\" as billing\n\nrule Process {\n  when: OrderPlaced(order)\n  ensures: Invoice.created(id: order.id)\n}\n\nrule Audit {\n  when: AuditRequested(req)\n  ensures: Invoice.created(id: req.id)\n}\n",
            &[("Invoice", &["billing", "orders"])],
            &[],
        );
        let count = ds
            .iter()
            .filter(|d| d.code == Some("allium.use.ambiguousReference"))
            .count();
        assert_eq!(count, 1, "expected a single warning per ambiguous name");
    }

    #[test]
    fn no_ambiguity_warnings_in_single_file_mode() {
        let ds = analyze_src(
            "use \"./orders.allium\" as orders\nuse \"./billing.allium\" as billing\n\nrule Process {\n  when: OrderPlaced(order)\n  ensures: Invoice.created(id: order.id)\n}\n",
        );
        assert!(!has_code(&ds, "allium.use.ambiguousReference"));
    }

    #[test]
    fn conditional_ensures_emission_registers() {
        // A trigger emitted on an `else` branch of an ensures conditional
        // reaches listeners (issue #19).
        let ds = analyze_src(
            "rule AdvertRouted {\n  when: AdvertReceived(envelope)\n  ensures:\n    if exists envelope:\n      Logged(envelope: envelope)\n    else:\n      SensorAdvertDecoded(advert: envelope)\n}\n\nrule HandleDecoded {\n  when: SensorAdvertDecoded(advert)\n  ensures: Done(advert: advert)\n}\n\nrule HandleLogged {\n  when: Logged(envelope)\n  ensures: Done2(envelope: envelope)\n}\n",
        );
        let unreachable: Vec<&Diagnostic> = ds
            .iter()
            .filter(|d| d.code == Some("allium.rule.unreachableTrigger"))
            .collect();
        // AdvertReceived itself has no emitter; the two branch-emitted
        // triggers must not be flagged.
        assert_eq!(unreachable.len(), 1);
        assert!(unreachable[0].message.contains("'AdvertReceived'"));
    }

    #[test]
    fn for_body_ensures_emission_registers() {
        let ds = analyze_src(
            "rule Fan {\n  when: Broadcast(msg)\n  ensures:\n    for user in Users:\n      Notified(user: user, msg: msg)\n}\n\nrule HandleNotified {\n  when: Notified(user, msg)\n  ensures: Done()\n}\n",
        );
        let unreachable: Vec<&Diagnostic> = ds
            .iter()
            .filter(|d| d.code == Some("allium.rule.unreachableTrigger"))
            .collect();
        assert_eq!(unreachable.len(), 1);
        assert!(unreachable[0].message.contains("'Broadcast'"));
    }

    #[test]
    fn collect_trigger_outputs_includes_provides_ensures_and_branches() {
        let input = "-- allium: 3\nsurface S {\n  provides:\n    Submit(x)\n}\n\nrule R {\n  when: Submit(x)\n  ensures:\n    if exists x:\n      Accepted(x: x)\n    else:\n      Rejected(x: x)\n}\n";
        let result = parse(input);
        let outputs = collect_trigger_outputs(&result.module);
        assert!(outputs.contains("Submit"));
        assert!(outputs.contains("Accepted"));
        assert!(outputs.contains("Rejected"));
    }

    // -- Unused fields --

    #[test]
    fn unused_field_reported() {
        let ds = analyze_src("entity A {\n  x: String\n  y: String\n}\n\nrule R {\n  when: Ping(a)\n  ensures: a.x = \"hi\"\n}\n");
        assert!(has_code(&ds, "allium.field.unused"));
        // y is unused, x is used
        let unused: Vec<_> = ds.iter().filter(|d| d.code == Some("allium.field.unused")).collect();
        assert!(unused.iter().any(|d| d.message.contains("A.y")));
        assert!(!unused.iter().any(|d| d.message.contains("A.x")));
    }

    #[test]
    fn field_used_by_sibling_derived_field_not_unused() {
        // #59: a field referenced (by bare name) inside another derived field's
        // expression on the same entity is a use.
        let ds = analyze_src("entity Widget {\n  count: Integer\n  is_positive: count > 0\n}\n");
        let unused: Vec<_> =
            ds.iter().filter(|d| d.code == Some("allium.field.unused")).collect();
        assert!(
            !unused.iter().any(|d| d.message.contains("Widget.count")),
            "count is referenced by is_positive and must not be flagged unused. Got: {:?}",
            unused.iter().map(|d| &d.message).collect::<Vec<_>>()
        );
        // is_positive is itself unreferenced — precision guard against over-suppression.
        assert!(
            unused.iter().any(|d| d.message.contains("Widget.is_positive")),
            "is_positive is unreferenced and should still warn. Got: {:?}",
            unused.iter().map(|d| &d.message).collect::<Vec<_>>()
        );
    }

    #[test]
    fn field_set_via_created_named_arg_not_unused() {
        // #60: a field populated via Entity.created(field: value) is a use. Key
        // and value are deliberately different names to isolate key-crediting.
        let ds = analyze_src(
            "entity Widget {\n  name: String\n}\n\nrule MakeWidget {\n  when: MakeWidget(label)\n  ensures: Widget.created(name: label)\n}\n",
        );
        let unused: Vec<_> =
            ds.iter().filter(|d| d.code == Some("allium.field.unused")).collect();
        assert!(
            !unused.iter().any(|d| d.message.contains("Widget.name")),
            "name is set by Widget.created(name: ...) and must not be flagged unused. Got: {:?}",
            unused.iter().map(|d| &d.message).collect::<Vec<_>>()
        );
    }

    #[test]
    fn field_named_like_a_rule_binding_still_unused() {
        // Scoping guard: a rule binding sharing a field's name must NOT mark the
        // field used. The #59 credit is scoped to entity derived-field
        // expressions, not to bare identifiers everywhere.
        let ds = analyze_src(
            "entity Widget {\n  order: String\n}\n\nrule R {\n  when: Ping(order)\n  ensures: Done()\n}\n",
        );
        let unused: Vec<_> =
            ds.iter().filter(|d| d.code == Some("allium.field.unused")).collect();
        assert!(
            unused.iter().any(|d| d.message.contains("Widget.order")),
            "a rule binding named 'order' must not suppress the unused field 'Widget.order'. Got: {:?}",
            unused.iter().map(|d| &d.message).collect::<Vec<_>>()
        );
    }

    // -- Nested-block traversal in reachability passes (Group A) --

    const DECIDE_BRANCH_SPEC: &str = "entity Widget {\n  status: pending | approved | rejected\n  transitions status {\n    pending -> approved\n    pending -> rejected\n    terminal: approved, rejected\n  }\n}\n\nrule Decide {\n  when: Decide(widget, ok)\n  requires: widget.status = pending\n  if ok:\n    ensures: widget.status = approved\n  else:\n    ensures: widget.status = rejected\n}\n";

    #[test]
    fn conditional_ensures_makes_branch_statuses_reachable() {
        // #58: a status assigned inside an if/else branch counts as assigned, so
        // it is not reported unreachable.
        let ds = analyze_src(DECIDE_BRANCH_SPEC);
        let unreachable: Vec<_> = ds
            .iter()
            .filter(|d| d.code == Some("allium.status.unreachableValue"))
            .collect();
        assert!(
            !unreachable.iter().any(|d| d.message.contains("approved")),
            "approved is assigned in the if-branch and must be reachable. Got: {:?}",
            unreachable.iter().map(|d| &d.message).collect::<Vec<_>>()
        );
        assert!(
            !unreachable.iter().any(|d| d.message.contains("rejected")),
            "rejected is assigned in the else-branch and must be reachable. Got: {:?}",
            unreachable.iter().map(|d| &d.message).collect::<Vec<_>>()
        );
    }

    #[test]
    fn conditional_ensures_transitions_are_witnessed_no_deadlock() {
        // #58 on the analyse side: the guarded branch assignments witness the
        // pending -> approved/rejected transitions, so pending is not a false
        // deadlock.
        let r = analyse_src(DECIDE_BRANCH_SPEC);
        assert!(
            !has_finding(&r, "deadlock"),
            "branch-witnessed exits from pending must clear the deadlock. Findings: {:?}",
            r.findings.iter().map(|f| f["summary"].clone()).collect::<Vec<_>>()
        );
    }

    const FOR_IN_PROVIDES_SPEC: &str = r#"external entity Person { name: String }

entity User {
    person: Person
    sessions: Session with user = this
}

entity Session {
    user: User
    status: active | ended
    transitions status { active -> ended  terminal: ended }
}

rule LogOut {
    when: UserLogsOut(session)
    requires: session.status = active
    ensures: session.status = ended
}

surface AccountManagement {
    facing person: Person
    context user: User where person = person
    exposes:
        for session in user.sessions:
            session.status
    provides:
        for session in user.sessions:
            UserLogsOut(session)
}
"#;

    #[test]
    fn trigger_provided_in_for_block_is_reachable() {
        // #61: a trigger provided inside a `for` block in `provides:` is a valid
        // provider, so a rule listening for it is not reported unreachable.
        let ds = analyze_src(FOR_IN_PROVIDES_SPEC);
        assert!(
            !ds.iter().any(|d| d.code == Some("allium.rule.unreachableTrigger")
                && d.message.contains("UserLogsOut")),
            "UserLogsOut is provided inside a for-block and must be reachable. Got: {:?}",
            ds.iter()
                .filter(|d| d.code == Some("allium.rule.unreachableTrigger"))
                .map(|d| &d.message)
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn trigger_provided_in_for_block_no_unreachable_finding() {
        // #61 on the analyse side: no unreachable_trigger finding either.
        let r = analyse_src(FOR_IN_PROVIDES_SPEC);
        assert!(
            !has_finding(&r, "unreachable_trigger"),
            "for-block-provided trigger must not yield an unreachable_trigger finding. Findings: {:?}",
            r.findings.iter().map(|f| f["summary"].clone()).collect::<Vec<_>>()
        );
    }

    // -- Names offered to importers --

    #[test]
    fn deferred_declarations_and_config_are_offered_to_importers() {
        let input = "-- allium: 3\nconfig {\n    page_size: Integer = 25\n}\n\ndeferred ExternalHelper\ndeferred Matching.suggest\n";
        let result = parse(input);
        let names = collect_referenced_trigger_names(&result.module);
        assert!(names.contains("config"), "a declared config block is referenceable as alias/config");
        assert!(names.contains("config.page_size"), "each config parameter is offered as config.<param>");
        assert!(!names.contains("config.page_count"), "an undeclared parameter is not offered");
        assert!(names.contains("ExternalHelper"), "a deferred declaration is referenceable by name");
        assert!(names.contains("Matching"), "a dotted deferred offers its root name");
    }

    #[test]
    fn a_module_without_config_or_deferred_offers_neither() {
        let input = "-- allium: 3\nentity Thing {\n    id: Integer\n}\n";
        let result = parse(input);
        let names = collect_referenced_trigger_names(&result.module);
        assert!(!names.contains("config"), "no config block, no config offering");
        assert!(!names.contains("ExternalHelper"));
    }

    #[test]
    fn surface_names_are_offered_to_importers() {
        let input = "-- allium: 3\nentity User {\n    name: String\n}\n\nsurface MergeWizard {\n    facing admin: User\n\n    context source: User\n}\n";
        let result = parse(input);
        let names = collect_referenced_trigger_names(&result.module);
        assert!(names.contains("MergeWizard"), "a declared surface is referenceable as alias/Surface (a related: link)");
        assert!(!names.contains("NoSuchSurface"), "a surface name the module never declares is not offered");
    }

    #[test]
    fn a_deferred_declared_against_another_modules_alias_is_not_offered() {
        // `deferred other/Foreign` records that `other` owns the construct;
        // the declaring module offers neither the name nor the alias.
        let input = "-- allium: 3\nuse \"./other.allium\" as other\n\ndeferred other/Foreign\n";
        let result = parse(input);
        let names = collect_referenced_trigger_names(&result.module);
        assert!(!names.contains("Foreign"), "a foreign deferred is not a local offering");
        assert!(!names.contains("other"), "the alias itself is not an offering");
    }

    // -- Emissions after the first ensures statement --

    const MULTI_EMISSION_SPEC: &str = r#"
surface Api {
    provides:
        Do1(x)
        Do2(x)
}

rule EmitsTwo {
    when: Do1(x)

    ensures:
        FirstEmitted(value: x)
        SecondEmitted(value: x)
}

rule EmitsAfterAssignment {
    when: Do2(x)

    ensures:
        x.field = 1
        AfterAssignEmitted(value: x)
}

rule ConsumesSecond {
    when: SecondEmitted(value)

    ensures: Done1(value: value)
}

rule ConsumesAfterAssign {
    when: AfterAssignEmitted(value)

    ensures: Done2(value: value)
}
"#;

    #[test]
    fn trigger_emitted_after_the_first_ensures_statement_is_reachable() {
        // An ensures block emits every trigger it calls, not only its first
        // statement. A local listener of a second-position or post-assignment
        // emission must not be reported unreachable.
        let ds = analyze_src(MULTI_EMISSION_SPEC);
        let false_positives: Vec<_> = ds
            .iter()
            .filter(|d| {
                d.code == Some("allium.rule.unreachableTrigger")
                    && (d.message.contains("SecondEmitted")
                        || d.message.contains("AfterAssignEmitted"))
            })
            .map(|d| &d.message)
            .collect();
        assert!(
            false_positives.is_empty(),
            "emissions after the first ensures statement are emissions. Got: {false_positives:?}"
        );
    }

    const OTHERWISE_EMISSION_SPEC: &str = r#"
surface Api {
    provides:
        Submit(form)
}

rule ValidatesForm {
    when: Submit(form)

    requires: form.name != null
        otherwise: ValidationFailed(form, "name_required")

    ensures: FormAccepted(form: form)
}

rule ShowsError {
    when: ValidationFailed(form, reason)

    ensures: ErrorShown(form: form)
}
"#;

    #[test]
    fn trigger_emitted_via_otherwise_is_reachable() {
        // `requires: ... otherwise: SomeError(...)` emits the error trigger on
        // the failing branch; a sibling rule listening for it must not be
        // reported unreachable.
        let ds = analyze_src(OTHERWISE_EMISSION_SPEC);
        let false_positives: Vec<_> = ds
            .iter()
            .filter(|d| {
                d.code == Some("allium.rule.unreachableTrigger")
                    && d.message.contains("ValidationFailed")
            })
            .map(|d| &d.message)
            .collect();
        assert!(
            false_positives.is_empty(),
            "an otherwise: emission is an emission. Got: {false_positives:?}"
        );
    }

    #[test]
    fn a_trigger_no_rule_emits_is_still_unreachable() {
        // Don't overcorrect: a listener of a trigger nothing emits or provides
        // must still be reported.
        let src = "rule Lonely {\n    when: NeverEmitted(x)\n\n    ensures: Done(x: x)\n}\n";
        let ds = analyze_src(src);
        assert!(
            ds.iter().any(|d| d.code == Some("allium.rule.unreachableTrigger")
                && d.message.contains("NeverEmitted")),
            "a trigger nothing emits must stay unreachable"
        );
    }

    // -- Unused entities --

    const PAYMENT_75: &str = "entity Order {\n  total: Integer\n}\n\n\
        entity Payment {\n  order: Order\n  amount: Integer\n  payer: String\n}\n\n";

    fn created_unknown_fields(ds: &[Diagnostic]) -> Vec<&str> {
        ds.iter()
            .filter(|d| d.code == Some("allium.created.unknownField"))
            .map(|d| d.message.as_str())
            .collect()
    }

    #[test]
    fn created_with_undeclared_field_warns() {
        let ds = analyze_src(&format!(
            "{PAYMENT_75}rule MakePayment {{\n  when: Pay(order, payer, amount)\n  \
             ensures: Payment.created(order: order, amount: amount, payerz: payer)\n}}\n"
        ));
        let found = created_unknown_fields(&ds);
        assert_eq!(found.len(), 1, "{ds:?}");
        assert!(found[0].contains("'payerz'") && found[0].contains("'Payment'"));
    }

    #[test]
    fn created_with_declared_fields_is_clean() {
        let ds = analyze_src(&format!(
            "{PAYMENT_75}rule MakePayment {{\n  when: Pay(order, payer, amount)\n  \
             ensures: Payment.created(order: order, amount: amount, payer: payer)\n}}\n"
        ));
        assert!(created_unknown_fields(&ds).is_empty(), "{ds:?}");
    }

    #[test]
    fn created_inside_for_and_if_is_checked() {
        let ds = analyze_src(&format!(
            "{PAYMENT_75}rule MakePayments {{\n  when: PayAll(orders, payer)\n  \
             for o in orders:\n    if o.total > 0:\n      \
             ensures: Payment.created(order: o, amount: o.total, payr: payer)\n}}\n"
        ));
        assert_eq!(created_unknown_fields(&ds).len(), 1, "{ds:?}");
    }

    #[test]
    fn created_on_variant_accepts_base_and_variant_fields() {
        let src = "entity Notification {\n  recipient: String\n  kind: Email | Sms\n}\n\n\
            variant Email : Notification {\n  subject: String\n}\n\n\
            variant Sms : Notification {\n  number: String\n}\n\n\
            rule Notify {\n  when: Send(to)\n  \
            ensures: Email.created(recipient: to, subject: \"hi\", numbr: \"1\")\n}\n";
        let ds = analyze_src(src);
        let found = created_unknown_fields(&ds);
        assert_eq!(found.len(), 1, "{ds:?}");
        assert!(found[0].contains("'numbr'") && found[0].contains("'Email'"));
    }

    #[test]
    fn created_on_unknown_or_qualified_entity_is_not_checked() {
        let ds = analyze_src(
            "use \"./b.allium\" as b\n\n\
             rule Make {\n  when: Go()\n  ensures:\n    \
             b/Thing.created(anything: 1)\n    Missing.created(whatever: 2)\n}\n",
        );
        assert!(created_unknown_fields(&ds).is_empty(), "{ds:?}");
    }

    const MONEY_75: &str = "value Money {\n  cents: Integer\n  currency: String\n}\n\n\
        entity Order {\n  total: Money\n  refund: Money?\n  lines: Set<Line>\n}\n\n\
        entity Line {\n  price: Money\n}\n\n";

    fn navigation_issues(ds: &[Diagnostic]) -> Vec<&str> {
        ds.iter()
            .filter(|d| d.code == Some("allium.navigation.unknownField"))
            .map(|d| d.message.as_str())
            .collect()
    }

    #[test]
    fn navigation_typo_through_value_field_warns() {
        let ds = analyze_src(&format!(
            "{MONEY_75}entity Payment {{\n  order: Order\n  amount: Money\n\n  \
             invariant PaymentWithinTotal {{\n    amount.cents <= order.total.centz\n  }}\n}}\n"
        ));
        assert_eq!(navigation_issues(&ds), ["'centz' is not a field of 'Money'."], "{ds:?}");
    }

    #[test]
    fn navigation_through_declared_fields_is_clean() {
        let ds = analyze_src(&format!(
            "{MONEY_75}entity Payment {{\n  order: Order\n  amount: Money\n  \
             over: amount.cents > order.total.cents\n  \
             refunded: this.order.refund?.cents\n\n  \
             invariant PaymentWithinTotal {{\n    amount.cents <= order.total.cents\n  }}\n}}\n"
        ));
        assert!(navigation_issues(&ds).is_empty(), "{ds:?}");
    }

    #[test]
    fn navigation_checks_derived_values_optionals_and_this() {
        let ds = analyze_src(&format!(
            "{MONEY_75}entity Payment {{\n  order: Order\n  \
             a: order.totl\n  b: order.refund.centz\n  c: this.ordr\n}}\n"
        ));
        assert_eq!(navigation_issues(&ds).len(), 3, "{ds:?}");
    }

    #[test]
    fn navigation_stops_at_collections_bindings_and_unknown_types() {
        // `lines` is a collection, `l` is a lambda binding that shadows
        // nothing known, `x` is a field of a primitive type, and `ext` is a
        // type this module does not declare.
        let ds = analyze_src(&format!(
            "{MONEY_75}entity Payment {{\n  order: Order\n  x: Integer\n  ext: Elsewhere\n  \
             n: order.lines.count\n  m: order.lines.any(l => l.price.cents > 0)\n  \
             p: x.whatever\n  q: ext.anything\n}}\n"
        ));
        assert!(navigation_issues(&ds).is_empty(), "{ds:?}");
    }

    #[test]
    fn navigation_does_not_resolve_a_shadowed_field_name() {
        let ds = analyze_src(&format!(
            "{MONEY_75}entity Payment {{\n  order: Order\n  \
             orders: Set<Order>\n  \
             ok: orders.all(order => order.anything)\n}}\n"
        ));
        assert!(navigation_issues(&ds).is_empty(), "{ds:?}");
    }

    #[test]
    fn navigation_skips_types_with_variants() {
        let ds = analyze_src(
            "entity Note {\n  to: String\n  kind: Email | Sms\n}\n\n\
             variant Email : Note {\n  subject: String\n}\n\n\
             variant Sms : Note {\n  number: String\n}\n\n\
             entity Outbox {\n  last: Note\n  s: last.subject\n}\n",
        );
        assert!(navigation_issues(&ds).is_empty(), "{ds:?}");
    }

    const TICKET_105: &str = "entity Ticket {\n  status: open | review | closed\n\n  \
        transitions status {\n    open -> review\n    open -> closed\n    review -> closed\n    \
        terminal: closed\n  }\n}\n\n\
        rule Open {\n  when: OpenRequested()\n  ensures: Ticket.created(status: open)\n}\n\n\
        rule Submit {\n  when: SubmitRequested(ticket)\n  requires: ticket.status = open\n  \
        ensures: ticket.status = review\n}\n\n";

    fn unwitnessed(ds: &[Diagnostic]) -> Vec<&str> {
        ds.iter()
            .filter(|d| d.code == Some("allium.status.unwitnessedTransition"))
            .map(|d| d.message.as_str())
            .collect()
    }

    #[test]
    fn declared_edge_with_no_producing_rule_warns() {
        let ds = analyze_src(&format!(
            "{TICKET_105}rule Close {{\n  when: CloseRequested(ticket)\n  \
             requires: ticket.status = review\n  ensures: ticket.status = closed\n}}\n"
        ));
        assert_eq!(
            unwitnessed(&ds),
            ["Declared transition 'open' → 'closed' on entity 'Ticket' is not produced by any rule."],
            "{ds:?}"
        );
    }

    #[test]
    fn guard_set_witnesses_each_of_its_edges() {
        let ds = analyze_src(&format!(
            "{TICKET_105}rule Close {{\n  when: CloseRequested(ticket)\n  \
             requires: ticket.status in {{open, review}}\n  ensures: ticket.status = closed\n}}\n"
        ));
        assert!(unwitnessed(&ds).is_empty(), "{ds:?}");
    }

    #[test]
    fn unguarded_assignment_witnesses_every_edge_into_its_target() {
        let ds = analyze_src(&format!(
            "{TICKET_105}rule ForceClose {{\n  when: ForceClose(ticket)\n  \
             ensures: ticket.status = closed\n}}\n"
        ));
        assert!(unwitnessed(&ds).is_empty(), "{ds:?}");
    }

    #[test]
    fn becomes_trigger_supplies_the_start_state() {
        let ds = analyze_src(&format!(
            "{TICKET_105}rule FastTrack {{\n  when: ticket: Ticket.status becomes open\n  \
             ensures: ticket.status = closed\n}}\n\n\
             rule Close {{\n  when: CloseRequested(ticket)\n  \
             requires: ticket.status = review\n  ensures: ticket.status = closed\n}}\n"
        ));
        assert!(unwitnessed(&ds).is_empty(), "{ds:?}");
    }

    #[test]
    fn non_literal_status_assignment_skips_the_entity() {
        let ds = analyze_src(&format!(
            "{TICKET_105}rule SetStatus {{\n  when: StatusSet(ticket, next)\n  \
             requires: ticket.status = review\n  ensures: ticket.status = next\n}}\n"
        ));
        assert!(unwitnessed(&ds).is_empty(), "{ds:?}");
    }

    #[test]
    fn graph_on_another_field_is_not_checked_here() {
        let ds = analyze_src(
            "entity Job {\n  status: queued | done\n  stage: draft | final\n\n  \
             transitions stage {\n    draft -> final\n    terminal: final\n  }\n}\n",
        );
        assert!(unwitnessed(&ds).is_empty(), "{ds:?}");
    }

    fn unknown_methods(ds: &[Diagnostic]) -> Vec<&str> {
        ds.iter()
            .filter(|d| d.code == Some("allium.collection.unknownMethod"))
            .map(|d| d.message.as_str())
            .collect()
    }

    #[test]
    fn unknown_dot_methods_on_collections_are_errors() {
        let ds = analyze_src(
            "entity Slot {\n  open: Boolean\n  label: String\n}\n\n\
             entity Board {\n  slots: List<Slot>\n  labels: Set<String>\n  \
             a: slots.exists(s => s.open)\n  b: slots.where(s => s.open)\n  \
             c: labels.contains(\"x\")\n  d: slots.map(s => s.label)\n  \
             e: slots.is_empty()\n  f: slots.filter(s => s.open)\n}\n",
        );
        assert_eq!(unknown_methods(&ds).len(), 6, "{ds:?}");
        assert!(ds.iter().any(|d| d.code == Some("allium.collection.unknownMethod")
            && d.severity == Severity::Error));
    }

    #[test]
    fn built_in_collection_methods_are_clean() {
        let ds = analyze_src(
            "entity Slot {\n  open: Boolean\n}\n\n\
             entity Board {\n  slots: List<Slot>\n  \
             a: slots.count\n  b: slots.any(s => s.open)\n  c: slots.all(s => s.open)\n  \
             d: slots.first\n  e: slots.last\n  f: slots.unique\n}\n",
        );
        assert!(unknown_methods(&ds).is_empty(), "{ds:?}");
    }

    #[test]
    fn collections_are_recognised_by_projection_relationship_and_entity_collection() {
        let ds = analyze_src(
            "entity Section {\n  document: Document\n  words: Integer\n  active: Boolean\n}\n\n\
             entity Document {\n  sections: Section with document = this\n  \
             live: sections where active = true\n  \
             a: sections.sum(s => s.words)\n  b: live.max(s => s.words)\n}\n\n\
             invariant Bounded {\n  Sections.exists(s => s.words > 0)\n}\n",
        );
        assert_eq!(unknown_methods(&ds).len(), 3, "{ds:?}");
    }

    #[test]
    fn uncertain_receivers_are_left_alone() {
        // A one-to-one relationship, a derived value with parameters on an
        // entity, a lambda binding and a field of a primitive type are not
        // known to be collections.
        let ds = analyze_src(
            "entity Invitation {\n  candidacy: Candidacy\n  expires_at: Timestamp\n}\n\n\
             entity Candidacy {\n  invitation: Invitation with candidacy = this\n  \
             replies: Invitation with candidacy = this\n  label: String\n  \
             a: invitation.expires_at\n  b: replies.whatever\n  \
             c: label.length\n}\n",
        );
        assert!(unknown_methods(&ds).is_empty(), "{ds:?}");
    }

    #[test]
    fn unused_entity_reported() {
        let ds = analyze_src("entity Orphan {\n  x: String\n}\n");
        assert!(has_code(&ds, "allium.entity.unused"));
    }

    #[test]
    fn entity_referenced_through_its_collection_is_used() {
        for (entity, collection) in [
            ("Sequence", "Sequences"),
            ("Address", "Addresses"),
            ("Candidacy", "Candidacies"),
            ("Survey", "Surveys"),
        ] {
            let ds = analyze_src(&format!(
                "entity {entity} {{\n  n: Integer\n}}\n\n\
                 invariant Positive {{\n  for s in {collection}:\n    s.n > 0\n}}\n"
            ));
            assert!(!has_code(&ds, "allium.entity.unused"), "{entity}/{collection}: {ds:?}");
        }
    }

    #[test]
    fn unrelated_plural_does_not_credit_an_entity() {
        let ds = analyze_src(
            "entity Sequence {\n  n: Integer\n}\n\n\
             invariant Positive {\n  for s in Sequencers:\n    s.n > 0\n}\n",
        );
        assert!(has_code(&ds, "allium.entity.unused"));
    }

    #[test]
    fn external_ref_suppresses_unused_entity() {
        let src = "entity InputEvent {\n  payload: String\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs: HashSet<String> = ["InputEvent".to_string()].into_iter().collect();
        let ds = analyze_with_external_refs(&result.module, &input, &refs);
        assert!(!has_code(&ds, "allium.entity.unused"));
    }

    #[test]
    fn external_ref_suppresses_unused_definition() {
        let src = "value Snapshot {\n  version: Integer\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs: HashSet<String> = ["Snapshot".to_string()].into_iter().collect();
        let ds = analyze_with_external_refs(&result.module, &input, &refs);
        assert!(!has_code(&ds, "allium.definition.unused"));
    }

    #[test]
    fn unreferenced_entity_still_warns_without_external_ref() {
        let src = "entity InputEvent {\n  payload: String\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs: HashSet<String> = ["SomethingElse".to_string()].into_iter().collect();
        let ds = analyze_with_external_refs(&result.module, &input, &refs);
        assert!(has_code(&ds, "allium.entity.unused"));
    }

    #[test]
    fn collect_qualified_refs_from_rule_clause() {
        let src = "use \"./core.allium\" as core\n\nrule Handle {\n  when: event: core/InputEvent\n  ensures: event.payload = \"ok\"\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs = collect_qualified_references(&result.module);
        assert!(refs.iter().any(|(q, n)| q == "core" && n == "InputEvent"));
    }

    #[test]
    fn collect_qualified_refs_from_field_type() {
        let src = "use \"./types.allium\" as types\n\nentity Order {\n  snapshot: types/EntitySnapshot\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs = collect_qualified_references(&result.module);
        assert!(refs.iter().any(|(q, n)| q == "types" && n == "EntitySnapshot"));
    }

    #[test]
    fn collect_qualified_refs_from_requires() {
        let src = "use \"./auth.allium\" as auth\n\nrule Guard {\n  when: request: Request\n  requires: request.token in auth/ValidTokens\n  ensures: request.granted = true\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs = collect_qualified_references(&result.module);
        assert!(refs.iter().any(|(q, n)| q == "auth" && n == "ValidTokens"));
    }

    #[test]
    fn collect_qualified_refs_from_for_block() {
        let src = "use \"./core.allium\" as core\n\nrule Batch {\n  when: batch: Batch\n  for item in core/ItemList:\n    ensures: item.processed = true\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs = collect_qualified_references(&result.module);
        assert!(refs.iter().any(|(q, n)| q == "core" && n == "ItemList"));
    }

    #[test]
    fn collect_qualified_refs_from_member_access() {
        let src = "use \"./core.allium\" as core\n\nentity Order {\n  limit: core/config.max_order_size\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs = collect_qualified_references(&result.module);
        assert!(refs.iter().any(|(q, n)| q == "core" && n == "config"));
    }

    #[test]
    fn collect_qualified_refs_multiple_from_same_module() {
        let src = "use \"./core.allium\" as core\n\nentity Handler {\n  input: core/InputEvent\n  output: core/OutputEvent\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs = collect_qualified_references(&result.module);
        assert!(refs.iter().any(|(q, n)| q == "core" && n == "InputEvent"));
        assert!(refs.iter().any(|(q, n)| q == "core" && n == "OutputEvent"));
    }

    #[test]
    fn collect_qualified_refs_multiple_modules() {
        let src = "use \"./core.allium\" as core\nuse \"./auth.allium\" as auth\n\nentity Handler {\n  event: core/InputEvent\n  session: auth/Session\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs = collect_qualified_references(&result.module);
        assert!(refs.iter().any(|(q, n)| q == "core" && n == "InputEvent"));
        assert!(refs.iter().any(|(q, n)| q == "auth" && n == "Session"));
    }

    #[test]
    fn collect_qualified_refs_empty_when_none() {
        let src = "entity Order {\n  total: Decimal\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs = collect_qualified_references(&result.module);
        assert!(refs.is_empty());
    }

    #[test]
    fn collect_qualified_refs_from_ensures() {
        let src = "use \"./core.allium\" as core\n\nrule Transition {\n  when: order: Order\n  ensures: order.status = core/Active\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs = collect_qualified_references(&result.module);
        assert!(refs.iter().any(|(q, n)| q == "core" && n == "Active"));
    }

    #[test]
    fn collect_qualified_refs_from_invariant() {
        let src = "use \"./limits.allium\" as limits\n\ninvariant MaxSize {\n  for o in Order: o.size <= limits/config.max_size\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs = collect_qualified_references(&result.module);
        assert!(refs.iter().any(|(q, n)| q == "limits" && n == "config"));
    }

    #[test]
    fn collect_qualified_refs_from_deferred() {
        let src = "use \"./billing.allium\" as billing\n\ndeferred billing/InvoiceWorkflow\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs = collect_qualified_references(&result.module);
        assert!(refs.iter().any(|(q, n)| q == "billing" && n == "InvoiceWorkflow"));
    }

    #[test]
    fn dotted_alias_member_is_not_a_qualified_reference() {
        let src = "use \"./core.allium\" as core\n\nsurface Dashboard {\n  facing user: User\n  exposes:\n    core.EntityMap\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs = collect_qualified_references(&result.module);
        assert!(!refs.iter().any(|(q, n)| q == "core" && n == "EntityMap"));
    }

    #[test]
    fn collect_all_idents_includes_unqualified_entity_ref() {
        let src = "use \"./core.allium\" as core\n\nrule Process {\n  when: r: Record\n  ensures: InputPartition.current_offset = r.offset\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let idents = collect_all_referenced_idents(&result.module);
        assert!(idents.contains("InputPartition"));
    }

    #[test]
    fn collect_declared_names_returns_entity_and_value_names() {
        let src = "entity Order {\n  x: String\n}\n\nvalue Money {\n  amount: Decimal\n}\n\nenum Status {\n  open\n  closed\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let names = collect_declared_names(&result.module);
        assert!(names.contains("Order"));
        assert!(names.contains("Money"));
        assert!(names.contains("Status"));
    }

    #[test]
    fn external_ref_only_suppresses_matching_name() {
        // Two entities declared, only one referenced externally
        let src = "entity Used {\n  x: String\n}\n\nentity Orphan {\n  y: String\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs: HashSet<String> = ["Used".to_string()].into_iter().collect();
        let ds = analyze_with_external_refs(&result.module, &input, &refs);
        assert!(!ds.iter().any(|d| d.code == Some("allium.entity.unused")
            && d.message.contains("Used")));
        assert!(ds.iter().any(|d| d.code == Some("allium.entity.unused")
            && d.message.contains("Orphan")));
    }

    #[test]
    fn external_ref_suppresses_unused_external_entity() {
        let src = "external entity PaymentGateway {\n  charge(amount: Decimal): Boolean\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs: HashSet<String> = ["PaymentGateway".to_string()].into_iter().collect();
        let ds = analyze_with_external_refs(&result.module, &input, &refs);
        assert!(!has_code(&ds, "allium.entity.unused"));
    }

    #[test]
    fn external_ref_suppresses_unused_enum() {
        let src = "enum Priority {\n  low\n  medium\n  high\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let refs: HashSet<String> = ["Priority".to_string()].into_iter().collect();
        let ds = analyze_with_external_refs(&result.module, &input, &refs);
        assert!(!has_code(&ds, "allium.definition.unused"));
    }

    #[test]
    fn empty_external_refs_same_as_plain_analyze() {
        let src = "entity Orphan {\n  x: String\n}\nvalue Unused {\n  y: Integer\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let plain = analyze(&result.module, &input);
        let with_empty = analyze_with_external_refs(&result.module, &input, &HashSet::new());
        assert_eq!(plain.len(), with_empty.len());
        for (a, b) in plain.iter().zip(with_empty.iter()) {
            assert_eq!(a.code, b.code);
            assert_eq!(a.message, b.message);
        }
    }

    // -- Unresolved use paths --

    #[test]
    fn resolved_use_path_no_warning() {
        let src = "use \"./core.allium\" as core\n\nentity Handler {\n  x: String\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let resolved: HashSet<String> = ["./core.allium".to_string()].into_iter().collect();
        let ds = analyze_with_cross_module(&result.module, &input, &HashSet::new(), &resolved, &HashMap::new(), &HashMap::new(), &AmbiguousImports::default(), &ReverseContributions::default(), &HashMap::new(), &HashSet::new());
        assert!(!has_code(&ds, "allium.use.unresolvedPath"));
    }

    #[test]
    fn unresolved_use_path_warns() {
        let src = "use \"./missing.allium\" as missing\n\nentity Handler {\n  x: String\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        // Only "./other.allium" is resolved — "./missing.allium" is not.
        let resolved: HashSet<String> = ["./other.allium".to_string()].into_iter().collect();
        let ds = analyze_with_cross_module(&result.module, &input, &HashSet::new(), &resolved, &HashMap::new(), &HashMap::new(), &AmbiguousImports::default(), &ReverseContributions::default(), &HashMap::new(), &HashSet::new());
        assert!(has_code(&ds, "allium.use.unresolvedPath"));
    }

    #[test]
    fn unresolved_use_path_skipped_in_single_file_mode() {
        // analyze_with_external_refs (no resolved set) skips the check.
        let src = "use \"./missing.allium\" as missing\n\nentity Handler {\n  x: String\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let ds = analyze_with_external_refs(&result.module, &input, &HashSet::new());
        assert!(!has_code(&ds, "allium.use.unresolvedPath"));
    }

    #[test]
    fn unresolved_use_path_fires_with_empty_resolved_set() {
        // analyze_with_cross_module with empty set = multi-file mode where
        // nothing resolved — should still flag unresolved paths.
        let src = "use \"./missing.allium\" as missing\n\nentity Handler {\n  x: String\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let ds = analyze_with_cross_module(&result.module, &input, &HashSet::new(), &HashSet::new(), &HashMap::new(), &HashMap::new(), &AmbiguousImports::default(), &ReverseContributions::default(), &HashMap::new(), &HashSet::new());
        assert!(has_code(&ds, "allium.use.unresolvedPath"));
    }

    #[test]
    fn unresolved_use_path_message_includes_path() {
        let src = "use \"./nowhere.allium\" as nowhere\n\nentity Handler {\n  x: String\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let resolved: HashSet<String> = ["./other.allium".to_string()].into_iter().collect();
        let ds = analyze_with_cross_module(&result.module, &input, &HashSet::new(), &resolved, &HashMap::new(), &HashMap::new(), &AmbiguousImports::default(), &ReverseContributions::default(), &HashMap::new(), &HashSet::new());
        let diag = ds.iter().find(|d| d.code == Some("allium.use.unresolvedPath")).unwrap();
        assert!(diag.message.contains("nowhere.allium"), "message should name the path: {}", diag.message);
    }

    #[test]
    fn unresolved_use_path_suppressible() {
        let src = "-- allium-ignore allium.use.unresolvedPath\nuse \"./missing.allium\" as missing\n\nentity Handler {\n  x: String\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let resolved: HashSet<String> = ["./other.allium".to_string()].into_iter().collect();
        let ds = analyze_with_cross_module(&result.module, &input, &HashSet::new(), &resolved, &HashMap::new(), &HashMap::new(), &AmbiguousImports::default(), &ReverseContributions::default(), &HashMap::new(), &HashSet::new());
        assert!(!has_code(&ds, "allium.use.unresolvedPath"));
    }

    #[test]
    fn multiple_use_paths_mixed_resolution() {
        let src = "use \"./found.allium\" as found\nuse \"./lost.allium\" as lost\n\nentity Handler {\n  x: String\n}\n";
        let input = format!("-- allium: 3\n{src}");
        let result = parse(&input);
        let resolved: HashSet<String> = ["./found.allium".to_string()].into_iter().collect();
        let ds = analyze_with_cross_module(&result.module, &input, &HashSet::new(), &resolved, &HashMap::new(), &HashMap::new(), &AmbiguousImports::default(), &ReverseContributions::default(), &HashMap::new(), &HashSet::new());
        let unresolved: Vec<_> = ds.iter()
            .filter(|d| d.code == Some("allium.use.unresolvedPath"))
            .collect();
        assert_eq!(unresolved.len(), 1, "only lost.allium should be unresolved");
        assert!(unresolved[0].message.contains("lost.allium"));
    }

    // -- Deferred location hints --

    #[test]
    fn deferred_missing_location_hint() {
        let ds = analyze_src("deferred Foo.bar\n");
        assert!(has_code(&ds, "allium.deferred.missingLocationHint"));
    }

    #[test]
    fn deferred_with_quoted_path_hint_ok() {
        let ds = analyze_src("deferred Foo.bar \"detailed/foo.allium\"\n");
        assert!(!has_code(&ds, "allium.deferred.missingLocationHint"));
    }

    #[test]
    fn deferred_with_see_comment_hint_ok() {
        // The `-- see:` convention shown in the language reference counts as a hint.
        let ds = analyze_src("deferred Foo.bar    -- see: detailed/foo.allium\n");
        assert!(!has_code(&ds, "allium.deferred.missingLocationHint"));
    }

    #[test]
    fn deferred_with_url_hint_ok() {
        let ds = analyze_src("deferred Foo.bar    -- https://example.com/foo.allium\n");
        assert!(!has_code(&ds, "allium.deferred.missingLocationHint"));
    }

    #[test]
    fn deferred_with_url_glued_to_path_warns() {
        // A URL marker with no space before it is part of the (unspaced) path, not a
        // hint — matching the TypeScript analyzer, whose name capture eats `Foohttps`
        // and leaves the suffix `://x`. Scanning the whole line would wrongly suppress.
        assert!(has_code(
            &analyze_src("deferred Foohttps://x\n"),
            "allium.deferred.missingLocationHint"
        ));
        assert!(has_code(
            &analyze_src("deferred Foohttp://x\n"),
            "allium.deferred.missingLocationHint"
        ));
    }

    #[test]
    fn deferred_with_non_hint_comment_warns() {
        // A trailing comment that is not a location hint must still warn; only the
        // `-- see:` marker (or a quoted path / URL) suppresses.
        let ds = analyze_src("deferred Foo.bar    -- TODO write this\n");
        assert!(has_code(&ds, "allium.deferred.missingLocationHint"));
    }

    #[test]
    fn deferred_expression_path_with_quote_suppresses() {
        // An expression-shaped line still forms a `DeferredDecl` for the flat
        // name (the leftover tokens error at declaration level), and the
        // replayed TypeScript capture puts the quote in the suffix — so the
        // warning stays suppressed, matching the TS analyzer's regex lane.
        let ds = analyze_src("deferred Foo(\"x\")\n");
        assert!(!has_code(&ds, "allium.deferred.missingLocationHint"));
        let ds = analyze_src("deferred Foo = \"x\"\n");
        assert!(!has_code(&ds, "allium.deferred.missingLocationHint"));
    }

    #[test]
    fn deferred_trailing_dot_warns_with_captured_name() {
        // The path grammar stops before the dangling `.`, so the declaration
        // still forms and the hint check runs; the TypeScript capture includes
        // the dot, so both sides warn under `Dangling.` (plus a parse error on
        // the leftover dot, identical in both front ends).
        let ds = analyze_src("deferred Dangling.\n");
        let hints: Vec<&Diagnostic> = ds
            .iter()
            .filter(|d| d.code == Some("allium.deferred.missingLocationHint"))
            .collect();
        assert_eq!(hints.len(), 1);
        assert!(hints[0].message.contains("'Dangling.'"));
    }

    #[test]
    fn deferred_lone_cr_is_a_line_boundary() {
        // JavaScript `m`-flag anchors treat a bare `\r` as a line terminator while
        // the Rust lexer reads it as ordinary whitespace, so lone-CR files parse
        // cleanly; the replayed match must split there too or the verdicts drift.
        let ds = analyze_src("deferred Foo\rdeferred Bar\n");
        let hints: Vec<&Diagnostic> = ds
            .iter()
            .filter(|d| d.code == Some("allium.deferred.missingLocationHint"))
            .collect();
        assert_eq!(hints.len(), 2, "both CR-separated declarations warn");
        // The hint marker on the next CR-line must not leak into Foo's suffix.
        let ds = analyze_src("deferred Foo\r-- see: x.allium\n");
        assert!(has_code(&ds, "allium.deferred.missingLocationHint"));
    }

    #[test]
    fn deferred_unmatchable_path_stays_silent() {
        // A parenthesised path fails the path grammar (`expected deferred
        // name`), so no `DeferredDecl` forms and no warning fires; the
        // TypeScript regex lane never matches the paren either. Both sides
        // surface the same parse error instead.
        let ds = analyze_src("deferred (Foo)\n");
        assert!(!has_code(&ds, "allium.deferred.missingLocationHint"));
    }

    #[test]
    fn deferred_qualified_path_warns_with_flat_name() {
        // A qualified path parses past the `/`, but the TypeScript capture stops
        // there; both warn, and the message carries the flat name (`billing`).
        let ds = analyze_src("deferred billing/InvoiceWorkflow\n");
        let hints: Vec<&Diagnostic> = ds
            .iter()
            .filter(|d| d.code == Some("allium.deferred.missingLocationHint"))
            .collect();
        assert_eq!(hints.len(), 1);
        assert!(hints[0].message.contains("'billing'"));
    }

    #[test]
    fn deferred_location_hint_is_per_line() {
        // `analyze_src` prepends a `-- allium: 3` header, so these are source lines
        // 2-4; only the bare middle declaration should warn. Exercises real per-line
        // suffix resolution across multiple deferred declarations.
        let ds = analyze_src(
            "deferred A.one    -- see: a.allium\ndeferred B.two\ndeferred C.three \"c.allium\"\n",
        );
        let hints: Vec<&Diagnostic> = ds
            .iter()
            .filter(|d| d.code == Some("allium.deferred.missingLocationHint"))
            .collect();
        assert_eq!(hints.len(), 1);
        assert!(hints[0].message.contains("B.two"));
    }

    // -- Invalid triggers --

    #[test]
    fn valid_trigger_ok() {
        let ds = analyze_src("rule A {\n  when: Ping(x)\n  ensures: Done()\n}\n");
        assert!(!has_code(&ds, "allium.rule.invalidTrigger"));
    }

    #[test]
    fn qualified_trigger_call_is_valid() {
        // `when: alias/Trigger(...)` subscribes to an imported spec's trigger
        // (language reference, "Responding to external triggers"); it must
        // not be rejected as an unsupported trigger form (issue #19).
        let ds = analyze_src(
            "use \"./emitter.allium\" as emitter\n\nrule HandlePing {\n  when: emitter/Pinged(subject)\n  ensures: PingHandled(subject: subject)\n}\n",
        );
        assert!(!has_code(&ds, "allium.rule.invalidTrigger"));
    }

    #[test]
    fn typed_trigger_param_reported_at_trigger() {
        // `when: AccountSeen(account: Account)` — external-stimulus trigger
        // params are bare names; the `name: value` form is invalid here
        // (allium-tools#42). The diagnostic must land on the trigger param, not
        // produce a misleading `undefinedBinding` on each body reference.
        let ds = analyze_src(
            "entity Account { name: String }\nentity Greeting { label: String }\n\nrule TypedParam {\n  when: AccountSeen(account: Account)\n  ensures: Greeting.created(label: account.name)\n}\n",
        );
        let invalid: Vec<&Diagnostic> = ds
            .iter()
            .filter(|d| d.code == Some("allium.rule.invalidTrigger"))
            .collect();
        assert_eq!(invalid.len(), 1, "exactly one invalidTrigger diagnostic");
        assert!(invalid[0].message.contains("'account'"));
        assert!(invalid[0].message.contains("bare names"));
        // The misplaced body diagnostic must be suppressed.
        assert!(
            !has_code(&ds, "allium.rule.undefinedBinding"),
            "typed trigger param must not also fire undefinedBinding on the body"
        );
    }

    #[test]
    fn untyped_trigger_param_ok() {
        // The bare-name form is the correct way to declare a trigger param.
        let ds = analyze_src(
            "entity Account { name: String }\nentity Greeting { label: String }\n\nrule UntypedParam {\n  when: AccountSeen(account)\n  ensures: Greeting.created(label: account.name)\n}\n",
        );
        assert!(!has_code(&ds, "allium.rule.invalidTrigger"));
        assert!(!has_code(&ds, "allium.rule.undefinedBinding"));
    }

    #[test]
    fn unbound_name_used_only_through_method_call_is_reported() {
        let ds = analyze_src(
            "entity Order { status: open | closed }\n\nrule Close {\n  when: CloseRequested(order)\n  requires: command_args.contains(\"--force\")\n  requires: flags.size > 0\n  requires: options.has_force()\n  ensures: order.status = closed\n}\n",
        );
        let mut names: Vec<&str> = ds
            .iter()
            .filter(|d| d.code == Some("allium.rule.undefinedBinding"))
            .map(|d| ["command_args", "flags", "options"].into_iter().find(|n| d.message.contains(&format!("'{n}'"))).unwrap())
            .collect();
        names.sort();
        assert_eq!(names, vec!["command_args", "flags", "options"]);
    }

    #[test]
    fn bound_names_and_entity_calls_through_method_call_not_reported() {
        let ds = analyze_src(
            "entity Order { status: open | closed }\nentity Note { text: String }\n\nrule Close {\n  when: CloseRequested(order, args)\n  let tags = order.tags\n  requires: args.contains(\"x\")\n  requires: tags.contains(\"y\")\n  ensures: Note.created(text: \"z\")\n}\n",
        );
        assert!(!has_code(&ds, "allium.rule.undefinedBinding"));
    }

    // -- List literal homogeneity --

    #[test]
    fn homogeneous_list_literal_ok() {
        let ds = analyze_src("default E e = { items: [\"a\", \"b\", \"c\"] }");
        assert!(!has_code(&ds, "allium.list.mixedElementTypes"));
    }

    #[test]
    fn empty_list_literal_ok() {
        let ds = analyze_src("default E e = { items: [] }");
        assert!(!has_code(&ds, "allium.list.mixedElementTypes"));
    }

    #[test]
    fn heterogeneous_list_literal_flagged() {
        let ds = analyze_src("default E e = { items: [\"a\", 5] }");
        assert!(has_code(&ds, "allium.list.mixedElementTypes"));
    }

    #[test]
    fn list_literal_of_identifiers_not_flagged() {
        // Non-literal elements have unknown type without a type system; never
        // false-positive on them.
        let ds = analyze_src("default E e = { items: [foo, bar] }");
        assert!(!has_code(&ds, "allium.list.mixedElementTypes"));
    }

    // -- Qualified default type aliases --

    #[test]
    fn qualified_default_known_alias_ok() {
        let ds = analyze_src(
            "use \"./p.allium\" as gp\n\ndefault gp/Policy my_policy = { id: \"x\" }",
        );
        assert!(!has_code(&ds, "allium.reference.undefinedImportedAlias"));
    }

    #[test]
    fn qualified_default_unknown_alias_flagged() {
        // `zz` is not imported — must be flagged by the unified reference check.
        let ds = analyze_src("default zz/Policy my_policy = { id: \"x\" }");
        assert!(has_code(&ds, "allium.reference.undefinedImportedAlias"));
    }

    // -- Default field-schema validation (drift) + rule 14c --

    #[test]
    fn default_unknown_field_flagged() {
        let ds = analyze_src(
            "entity Policy { id: String }\ndefault Policy p = { id: \"x\", naem: \"typo\" }",
        );
        assert!(has_code(&ds, "allium.default.unknownField"));
    }

    #[test]
    fn default_known_fields_ok() {
        let ds = analyze_src(
            "entity Policy { id: String\n  label: String }\ndefault Policy p = { id: \"x\", label: \"y\" }",
        );
        assert!(!has_code(&ds, "allium.default.unknownField"));
    }

    #[test]
    fn default_nested_object_unknown_field_flagged() {
        // Drift in a nested value-type literal is caught recursively.
        let ds = analyze_src(
            "value Predicate { clause_order: List<String> }\nentity Policy { id: String\n  predicate: Predicate }\ndefault Policy p = { id: \"x\", predicate: { bogus: 5 } }",
        );
        assert!(has_code(&ds, "allium.default.unknownField"));
    }

    #[test]
    fn empty_list_in_list_field_ok() {
        let ds = analyze_src(
            "entity E { tags: List<String> }\ndefault E e = { tags: [] }",
        );
        assert!(!has_code(&ds, "allium.list.emptyListNoElementType"));
    }

    #[test]
    fn empty_list_in_non_list_field_flagged() {
        let ds = analyze_src(
            "entity E { id: String }\ndefault E e = { id: [] }",
        );
        assert!(has_code(&ds, "allium.list.emptyListNoElementType"));
    }

    #[test]
    fn qualified_default_fields_not_validated() {
        // Imported type's schema isn't visible to a single-module pass; no
        // unknown-field false positives on a qualified default.
        let ds = analyze_src(
            "use \"./p.allium\" as gp\n\ndefault gp/Policy p = { anything: 1, goes: 2 }",
        );
        assert!(!has_code(&ds, "allium.default.unknownField"));
    }

    // -- Duplicate let --

    #[test]
    fn duplicate_let_binding() {
        let ds = analyze_src(
            "rule A {\n  when: Ping(x)\n  let a = 1\n  let a = 2\n  ensures: Done()\n}\n",
        );
        assert!(has_code(&ds, "allium.let.duplicateBinding"));
    }

    // -- Config references --

    #[test]
    fn config_undefined_reference() {
        let ds = analyze_src(
            "config {\n  max_retries: 3\n}\n\nrule A {\n  when: Ping(x)\n  requires: config.missing_param > 0\n  ensures: Done()\n}\n",
        );
        assert!(has_code(&ds, "allium.config.undefinedReference"));
    }

    #[test]
    fn config_undefined_reference_in_when_binding() {
        let ds = analyze_src(
            "config {\n  ttl: Duration = 5.minutes\n}\n\nentity Session {\n  started_at: Timestamp\n}\n\nrule Expire {\n  when: s: Session.started_at + config.missing_ttl <= now\n  ensures: s.removed()\n}\n",
        );
        assert!(has_code(&ds, "allium.config.undefinedReference"));
    }

    #[test]
    fn config_valid_reference_ok() {
        let ds = analyze_src(
            "config {\n  max_retries: 3\n}\n\nrule A {\n  when: Ping(x)\n  requires: config.max_retries > 0\n  ensures: Done()\n}\n",
        );
        assert!(!has_code(&ds, "allium.config.undefinedReference"));
    }

    // -- Reverse cross-module contributions --

    fn module_of(src: &str) -> Module {
        parse(&format!("-- allium: 3\n{src}")).module
    }

    #[test]
    fn reverse_contributions_credit_qualified_creation() {
        let imported = module_of("entity Ticket {\n  status: open | closed\n}\n");
        let importer = module_of(
            "use \"./t.allium\" as tickets\nrule Create {\n  when: Go()\n  ensures: tickets/Ticket.created(status: open)\n}\n",
        );
        let rc = collect_reverse_contributions(&importer, "tickets", &imported);
        assert!(rc.assigned_statuses.get("Ticket").is_some_and(|s| s.contains("open")));
        assert!(rc.witnessed_transitions.is_empty());
        assert!(rc.provided_triggers.is_empty());
    }

    #[test]
    fn reverse_contributions_credit_qualified_provides() {
        let imported = module_of("entity Ticket {\n  status: open | closed\n}\n");
        let importer = module_of(
            "use \"./t.allium\" as tickets\nsurface Intake {\n  provides:\n    tickets/OpenTicket()\n    tickets/CloseTicket(ticket)\n}\n",
        );
        let rc = collect_reverse_contributions(&importer, "tickets", &imported);
        assert!(rc.provided_triggers.contains("OpenTicket"));
        assert!(rc.provided_triggers.contains("CloseTicket"));
    }

    #[test]
    fn reverse_contributions_credit_witnessed_transition() {
        let imported = module_of(
            "entity Ticket {\n  status: closed | archived\n  transitions status {\n    closed -> archived\n    terminal: archived\n  }\n}\n\nsurface Desk {\n  provides:\n    ArchiveTicketRequested(ticket: Ticket)\n      when ticket.status = closed\n}\n",
        );
        let importer = module_of(
            "use \"./t.allium\" as tickets\nrule Archive {\n  when: tickets/ArchiveTicketRequested(ticket)\n  requires: ticket.status = closed\n  ensures: ticket.status = archived\n}\n",
        );
        let rc = collect_reverse_contributions(&importer, "tickets", &imported);
        assert!(rc
            .witnessed_transitions
            .get("Ticket")
            .is_some_and(|e| e.contains(&("closed".to_string(), "archived".to_string()))));
        // The transition target is also a plain assignment.
        assert!(rc.assigned_statuses.get("Ticket").is_some_and(|s| s.contains("archived")));
    }

    #[test]
    fn reverse_contributions_credit_importer_owned_trigger_via_qualified_context() {
        // #65: the importer owns the trigger and surface; the binding is typed
        // to the imported entity by the surface's qualified `context`. The
        // witnessed transition must still be credited.
        let imported = module_of(
            "entity Ticket {\n  status: closed | archived\n  transitions status {\n    closed -> archived\n    terminal: archived\n  }\n}\n",
        );
        let importer = module_of(
            "use \"./t.allium\" as tickets\nsurface Desk {\n  context t: tickets/Ticket\n  provides:\n    ArchiveTicketRequested(t)\n      when t.status = closed\n}\nrule Archive {\n  when: ArchiveTicketRequested(ticket)\n  requires: ticket.status = closed\n  ensures: ticket.status = archived\n}\n",
        );
        let rc = collect_reverse_contributions(&importer, "tickets", &imported);
        assert!(
            rc.witnessed_transitions
                .get("Ticket")
                .is_some_and(|e| e.contains(&("closed".to_string(), "archived".to_string()))),
            "importer-owned trigger typed via qualified context must witness the transition. Got: {:?}",
            rc.witnessed_transitions
        );
        assert!(rc.assigned_statuses.get("Ticket").is_some_and(|s| s.contains("archived")));
    }

    #[test]
    fn reverse_contributions_credit_becomes_transition_trigger_witness() {
        // The `becomes` transition-trigger form types the binding via its
        // qualified subject and pins the source state, so it needs no surface.
        let imported = module_of(
            "entity Ticket {\n  status: closed | archived\n  transitions status {\n    closed -> archived\n    terminal: archived\n  }\n}\n",
        );
        let importer = module_of(
            "use \"./t.allium\" as tickets\nrule Archive {\n  when: t: tickets/Ticket.status becomes closed\n  ensures: t.status = archived\n}\n",
        );
        let rc = collect_reverse_contributions(&importer, "tickets", &imported);
        assert!(rc
            .witnessed_transitions
            .get("Ticket")
            .is_some_and(|e| e.contains(&("closed".to_string(), "archived".to_string()))));
        assert!(rc.assigned_statuses.get("Ticket").is_some_and(|s| s.contains("archived")));
    }

    #[test]
    fn reverse_contributions_require_the_matching_alias() {
        let imported = module_of("entity Ticket {\n  status: open | closed\n}\n");
        let importer = module_of(
            "use \"./t.allium\" as tickets\nrule Create {\n  when: Go()\n  ensures: tickets/Ticket.created(status: open)\n}\n",
        );
        // Asked for a different alias — nothing should be credited.
        let rc = collect_reverse_contributions(&importer, "other", &imported);
        assert!(rc.is_empty());
    }

    #[test]
    fn reverse_contributions_credit_qualified_field_reference() {
        let imported =
            module_of("entity Ticket {\n  status: open | closed\n  due_at: Timestamp\n}\n");
        let importer = module_of(
            "use \"./t.allium\" as tickets\nrule Sweep {\n  when: t: tickets/Ticket.due_at <= now\n  requires: t.status = open\n  ensures: t.status = closed\n}\n",
        );
        // `due_at` is referenced only across the boundary, so it must be credited
        // for the matching alias and left alone for a different one.
        let rc = collect_reverse_contributions(&importer, "tickets", &imported);
        assert!(rc.referenced_fields.contains("due_at"));
        let other = collect_reverse_contributions(&importer, "other", &imported);
        assert!(!other.referenced_fields.contains("due_at"));
    }

    #[test]
    fn reverse_contributions_credit_field_read_through_a_lifecycle_trigger_binding() {
        let imported = module_of(
            "entity Ticket {\n  priority: Integer\n  severity: Integer\n  owner: String\n  status: open | closed\n}\n",
        );
        // `ticket` is bound by a lifecycle trigger on the imported entity and
        // `priority` is read only through it (#107). Each trigger form types
        // the binding, so each must credit the read — for the matching alias
        // only, and without crediting the entity's unread `owner`.
        for trigger in [
            "ticket: tickets/Ticket.created",
            "ticket: tickets/Ticket.severity becomes 5",
            "ticket: tickets/Ticket.status transitions_to closed",
        ] {
            let importer = module_of(&format!(
                "use \"./t.allium\" as tickets\nrule Escalate {{\n  when: {trigger}\n  requires: ticket.priority > 3\n  ensures: Escalated(ticket: ticket)\n}}\n",
            ));
            let rc = collect_reverse_contributions(&importer, "tickets", &imported);
            assert!(rc.referenced_fields.contains("priority"), "{trigger}");
            assert!(!rc.referenced_fields.contains("owner"), "{trigger}");
            let other = collect_reverse_contributions(&importer, "other", &imported);
            assert!(!other.referenced_fields.contains("priority"), "{trigger}");
        }
    }

    #[test]
    fn reverse_contributions_ignore_lifecycle_binding_to_a_name_that_is_no_entity() {
        let imported = module_of("entity Ticket {\n  priority: Integer\n}\n");
        // The alias resolves, but `Ledger` is not an entity of the imported
        // module, so the binding types nothing and the read credits nothing.
        let importer = module_of(
            "use \"./t.allium\" as tickets\nrule Escalate {\n  when: l: tickets/Ledger.created\n  requires: l.priority > 3\n  ensures: Escalated(ledger: l)\n}\n",
        );
        let rc = collect_reverse_contributions(&importer, "tickets", &imported);
        assert!(!rc.referenced_fields.contains("priority"));
    }

    #[test]
    fn reverse_contributions_credit_field_read_through_a_context_binding() {
        let imported =
            module_of("entity Shelf {\n  name: String\n  copies: Copy with shelf = this\n}\n");
        // `copies` is read as `shelf.copies`, where `shelf` is bound by the
        // surface's own `context` to an imported entity. That is the ordinary
        // way a surface reads an imported relationship — the qualified form
        // `shelves/Shelf.copies` never appears — so it must be credited just as
        // a qualified reference is.
        let importer = module_of(
            "use \"./s.allium\" as shelves\nsurface ShelfView {\n  context shelf: shelves/Shelf\n  exposes:\n    for c in shelf.copies:\n      c.title\n}\n",
        );
        let rc = collect_reverse_contributions(&importer, "shelves", &imported);
        assert!(rc.referenced_fields.contains("copies"));
        let other = collect_reverse_contributions(&importer, "other", &imported);
        assert!(!other.referenced_fields.contains("copies"));
    }

    #[test]
    fn reverse_contributions_credit_field_read_through_a_facing_binding() {
        let imported = module_of("entity Reader {\n  handle: String\n}\n");
        // `facing` types a binding the same way `context` does, so the credit
        // must not depend on which keyword introduced it.
        let importer = module_of(
            "use \"./r.allium\" as people\nsurface Desk {\n  facing reader: people/Reader\n  exposes:\n    reader.handle\n}\n",
        );
        let rc = collect_reverse_contributions(&importer, "people", &imported);
        assert!(rc.referenced_fields.contains("handle"));
    }

    #[test]
    fn reverse_contributions_credit_field_read_through_a_refined_binding() {
        let imported = module_of("entity Shelf {\n  name: String\n  copies: Copy\n}\n");
        // `context b: alias/E where …` types `b` exactly as the bare form does
        // (#76 family); the refinement must not cost the credit.
        let importer = module_of(
            "use \"./s.allium\" as shelves\nsurface ShelfView {\n  context shelf: shelves/Shelf where name = \"a\"\n  exposes:\n    shelf.copies\n}\n",
        );
        let rc = collect_reverse_contributions(&importer, "shelves", &imported);
        assert!(rc.referenced_fields.contains("copies"));
    }

    #[test]
    fn reverse_contributions_ignore_binding_to_a_name_that_is_no_entity() {
        let imported = module_of("entity Shelf {\n  copies: Copy\n}\n");
        // The alias resolves, but `Ledger` is not an entity of the imported
        // module, so the binding types nothing and the read credits nothing.
        let importer = module_of(
            "use \"./s.allium\" as shelves\nsurface ShelfView {\n  context led: shelves/Ledger\n  exposes:\n    led.copies\n}\n",
        );
        let rc = collect_reverse_contributions(&importer, "shelves", &imported);
        assert!(!rc.referenced_fields.contains("copies"));
    }

    #[test]
    fn reverse_contributions_credit_field_read_through_a_rule_trigger_binding() {
        let imported = module_of("entity Shelf {\n  copies: Copy with shelf = this\n}\n");
        // The read is in a rule, not a surface: `shelf` is bound by the rule's
        // trigger, which the importer's own surface typed by passing its
        // `context` binding as the argument (#65's shape, one channel over).
        let importer = module_of(
            "use \"./s.allium\" as shelves\nsurface Desk {\n  context shelf: shelves/Shelf\n  provides:\n    Audit(shelf)\n}\nrule DoAudit {\n  when: Audit(shelf)\n  ensures:\n    for c in shelf.copies:\n      Noted(copy: c)\n}\n",
        );
        let rc = collect_reverse_contributions(&importer, "shelves", &imported);
        assert!(rc.referenced_fields.contains("copies"));
        let other = collect_reverse_contributions(&importer, "other", &imported);
        assert!(!other.referenced_fields.contains("copies"));
    }

    #[test]
    fn reverse_contributions_ignore_a_field_the_importer_never_reads() {
        let imported =
            module_of("entity Shelf {\n  copies: Copy\n  catalogue_key: String\n}\n");
        // Precision: crediting one field of a bound entity must not credit the
        // entity's other fields, or the warning stops meaning anything.
        let importer = module_of(
            "use \"./s.allium\" as shelves\nsurface ShelfView {\n  context shelf: shelves/Shelf\n  exposes:\n    shelf.copies\n}\n",
        );
        let rc = collect_reverse_contributions(&importer, "shelves", &imported);
        assert!(rc.referenced_fields.contains("copies"));
        assert!(!rc.referenced_fields.contains("catalogue_key"));
    }

    #[test]
    fn reverse_contributions_filter_undeclared_status() {
        let imported = module_of("entity Ticket {\n  status: open | closed\n}\n");
        // `pending` is not a declared status value — must not be credited.
        let importer = module_of(
            "use \"./t.allium\" as tickets\nrule Create {\n  when: Go()\n  ensures: tickets/Ticket.created(status: pending)\n}\n",
        );
        let rc = collect_reverse_contributions(&importer, "tickets", &imported);
        assert!(rc.is_empty());
    }

    // -----------------------------------------------------------------------
    // Contract signatures (#106): the types a signature names are references,
    // and each must be declared (validation rule 42).
    // -----------------------------------------------------------------------

    /// The source text each diagnostic with `code` points at, in order.
    fn flagged_text<'a>(src: &'a str, ds: &[Diagnostic], code: &str) -> Vec<&'a str> {
        let mut spans: Vec<_> = ds
            .iter()
            .filter(|d| d.code == Some(code))
            .map(|d| (d.span.start, d.span.end))
            .collect();
        spans.sort();
        spans.into_iter().map(|(s, e)| &src[s..e]).collect()
    }

    fn check_full(src: &str) -> (String, Vec<Diagnostic>) {
        let input = format!("-- allium: 3\n{src}");
        let ds = analyze(&parse(&input).module, &input);
        (input, ds)
    }

    #[test]
    fn contract_types_from_issue_106_are_all_referenced() {
        let (_, ds) = check_full(
            "value Report {\n    path: String\n}\n\n\
             enum Mode { quick | full }\n\n\
             enum Kind { a | b }\n\n\
             contract Checker {\n\
             \x20   run_check: (mode: Mode) -> Report\n\
             \x20   list_kinds: () -> List<Kind>\n\
             }\n",
        );
        assert!(!has_code(&ds, "allium.definition.unused"), "{ds:?}");
        assert!(!has_code(&ds, "allium.type.undefinedReference"), "{ds:?}");
    }

    #[test]
    fn every_position_in_a_signature_references_the_type() {
        for signature in [
            "(t: Thing) -> String",
            "(a: String, t: Thing) -> String",
            "(ts: Set<Thing>) -> String",
            "() -> Thing",
            "() -> Thing?",
            "() -> List<Thing>",
            "() -> Map<String, Thing>",
            "() -> Set<List<Thing>>",
        ] {
            let (_, ds) = check_full(&format!(
                "value Thing {{\n    n: Integer\n}}\n\ncontract C {{\n    op: {signature}\n}}\n"
            ));
            assert!(
                !has_code(&ds, "allium.definition.unused"),
                "Thing in `{signature}` should count as a reference: {ds:?}"
            );
        }
    }

    #[test]
    fn enum_returned_by_a_signature_is_referenced() {
        let (_, ds) = check_full(
            "value Report {\n    path: String\n}\n\n\
             enum Mode { quick | full }\n\n\
             contract Checker {\n    run_check: (report: Report) -> Mode\n}\n",
        );
        assert!(!has_code(&ds, "allium.definition.unused"), "{ds:?}");
    }

    #[test]
    fn type_no_signature_names_is_still_unused() {
        // Crediting signature types must not credit everything in the module.
        let (src, ds) = check_full(
            "value Report {\n    path: String\n}\n\n\
             value Orphan {\n    path: String\n}\n\n\
             enum Stray { x | y }\n\n\
             contract Checker {\n    run_check: () -> Report\n}\n",
        );
        assert_eq!(
            flagged_text(&src, &ds, "allium.definition.unused"),
            ["Orphan", "Stray"]
        );
    }

    #[test]
    fn unused_message_names_the_kind_of_declaration() {
        let (_, ds) = check_full("value Orphan {\n    path: String\n}\n\nenum Stray { x | y }\n");
        let mut messages: Vec<_> = ds
            .iter()
            .filter(|d| d.code == Some("allium.definition.unused"))
            .map(|d| d.message.as_str())
            .collect();
        messages.sort();
        assert_eq!(
            messages,
            [
                "Enum 'Stray' is declared but not referenced elsewhere.",
                "Value 'Orphan' is declared but not referenced elsewhere.",
            ]
        );
    }

    #[test]
    fn undeclared_types_in_signatures_are_errors_at_the_name() {
        let (src, ds) = check_full(
            "value Report {\n    path: String\n}\n\n\
             contract Checker {\n\
             \x20   run_check: (mode: Moed) -> Reprot\n\
             \x20   list_kinds: (filter: Set<Filtre>) -> List<Knid>?\n\
             \x20   save: (report: Report) -> Report\n\
             }\n",
        );
        assert_eq!(
            flagged_text(&src, &ds, "allium.type.undefinedReference"),
            ["Moed", "Reprot", "Filtre", "Knid"]
        );
        assert!(ds
            .iter()
            .filter(|d| d.code == Some("allium.type.undefinedReference"))
            .all(|d| d.severity == Severity::Error));
    }

    #[test]
    fn undeclared_type_of_a_contract_field_is_an_error() {
        let (src, ds) = check_full("contract Auditable {\n    last_modified_by: Uzer\n}\n");
        assert_eq!(flagged_text(&src, &ds, "allium.type.undefinedReference"), ["Uzer"]);
    }

    #[test]
    fn builtin_and_declared_types_in_signatures_are_accepted() {
        let (_, ds) = check_full(
            "entity Order {\n    total: Decimal\n}\n\n\
             value Receipt {\n    ok: Boolean\n}\n\n\
             enum Outcome { done | failed }\n\n\
             contract Everything {\n\
             \x20   a: (x: Any, y: String, z: Integer) -> Void\n\
             \x20   b: (at: Timestamp, within: Duration, ok: Boolean) -> Decimal\n\
             \x20   c: (order: Order) -> Receipt?\n\
             \x20   d: () -> Set<Outcome>\n\
             }\n",
        );
        assert!(!has_code(&ds, "allium.type.undefinedReference"), "{ds:?}");
    }

    #[test]
    fn qualified_types_in_signatures_are_left_to_the_imported_module() {
        // `base/Report` is checked against base's declarations by the
        // cross-module pass, not reported as an undeclared local type.
        let (_, ds) = check_full(
            "use \"./base.allium\" as base\n\n\
             contract Store {\n    load: (key: String) -> base/Report\n}\n",
        );
        assert!(!has_code(&ds, "allium.type.undefinedReference"), "{ds:?}");
    }

    // -----------------------------------------------------------------------
    // Dotted alias references resolve by scope, not spelling (#137).
    //
    // Each case is a pair over the same spec. `{b}` is the name a binding
    // form introduces and `{u}` the name used as `{u}.name`. With both `team`,
    // the binding shadows the alias `team` and `team.name` is member access.
    // With the binding renamed to `other`, `team.name` can only mean the
    // alias, and must be reported exactly once, at `team.name`. The pair
    // proves each binding form is what silences the check.
    // -----------------------------------------------------------------------

    const ALIAS_HEADER: &str = "-- allium: 3\nuse \"./teams.allium\" as team\n\n";

    fn dotted_alias_text(body: &str) -> Vec<String> {
        let src = format!("{ALIAS_HEADER}{body}");
        let ds = analyze(&parse(&src).module, &src);
        ds.iter()
            .filter(|d| d.code == Some("allium.reference.dottedAlias"))
            .map(|d| src[d.span.start..d.span.end].to_string())
            .collect()
    }

    const BINDING_FORMS: &[(&str, &str)] = &[
        ("entity field", "entity Member {\n    {b}: String\n    label: String = {u}.name\n}\n"),
        ("value field", "value Badge {\n    {b}: String\n    label: String = {u}.name\n}\n"),
        (
            "base entity field seen from a variant",
            "entity Member {\n    {b}: String\n    kind: Lead\n}\n\nvariant Lead : Member {\n    label: String = {u}.name\n}\n",
        ),
        (
            "variant's own field",
            "entity Member {\n    kind: Lead\n}\n\nvariant Lead : Member {\n    {b}: String\n    label: String = {u}.name\n}\n",
        ),
        (
            "derived value parameter",
            "entity Member {\n    label({b}): String = {u}.name\n}\n",
        ),
        (
            "trigger parameter",
            "rule Rename {\n    when: Renamed({b}, new_name)\n    ensures: {u}.name = new_name\n}\n",
        ),
        (
            "trigger binding",
            "entity Squad {\n    name: String\n}\n\nrule Created {\n    when: {b}: Squad.created\n    ensures: {u}.name = \"new\"\n}\n",
        ),
        (
            "rule let",
            "rule Rename {\n    when: Renamed(squad, new_name)\n    let {b} = squad\n    ensures: {u}.name = new_name\n}\n",
        ),
        (
            "let inside an ensures block",
            "rule Rename {\n    when: Renamed(squad, new_name)\n    ensures:\n        let {b} = squad\n        {u}.name = new_name\n}\n",
        ),
        (
            "for block variable",
            "rule Rename {\n    when: Renamed(squads, new_name)\n    for {b} in squads:\n        ensures: {u}.name = new_name\n}\n",
        ),
        (
            "for expression variable",
            "rule Rename {\n    when: Renamed(squads, new_name)\n    ensures:\n        for {b} in squads:\n            {u}.name = new_name\n}\n",
        ),
        (
            "lambda parameter",
            "rule Rename {\n    when: Renamed(squads, new_name)\n    requires: squads.any({b} => {u}.name != new_name)\n    ensures: Renamed2(squads)\n}\n",
        ),
        (
            "surface facing binding",
            "surface Desk {\n    facing {b}: Squad\n    exposes:\n        {u}.name\n}\n",
        ),
        (
            "surface context binding",
            "surface Desk {\n    facing viewer: Admin\n    context {b}: Squad\n    exposes:\n        {u}.name\n}\n",
        ),
        (
            "surface assignment",
            "surface Desk {\n    facing viewer: Admin\n    {b}: viewer.squad\n    exposes:\n        {u}.name\n}\n",
        ),
        (
            "given binding",
            "given {\n    {b}: Squad\n}\n\nrule Rename {\n    when: Renamed(new_name)\n    ensures: {u}.name = new_name\n}\n",
        ),
        (
            "default instance",
            "entity Squad {\n    name: String\n}\n\ndefault Squad {b} = { name: \"core\" }\n\nrule Rename {\n    when: Renamed(new_name)\n    ensures: {u}.name = new_name\n}\n",
        ),
        (
            "provides input in its when guard",
            "surface Desk {\n    facing viewer: Admin\n    provides:\n        Rename(viewer, {b}) when {u}.name != \"\"\n}\n",
        ),
        (
            "top-level invariant for variable",
            "entity Squad {\n    name: String\n}\n\ninvariant Named {\n    for {b} in Squads:\n        {u}.name != \"\"\n}\n",
        ),
    ];

    fn binding_case(template: &str, bound: &str, used: &str) -> String {
        template.replace("{b}", bound).replace("{u}", used)
    }

    #[test]
    fn a_binding_spelled_like_an_alias_shadows_it() {
        for (form, template) in BINDING_FORMS {
            assert_eq!(
                dotted_alias_text(&binding_case(template, "team", "team")),
                Vec::<String>::new(),
                "{form}: `team.name` is member access on the bound `team`"
            );
        }
    }

    #[test]
    fn without_the_binding_the_dotted_alias_is_reported() {
        for (form, template) in BINDING_FORMS {
            assert_eq!(
                dotted_alias_text(&binding_case(template, "other", "team")),
                ["team.name"],
                "{form}: with the binding renamed, `team.name` means the alias"
            );
        }
    }

    // A binding shadows the alias only within its scope.

    #[test]
    fn for_variable_does_not_shadow_after_the_loop() {
        assert_eq!(
            dotted_alias_text(
                "rule Rename {\n    when: Renamed(squads, new_name)\n    for team in squads:\n        ensures: team.name = new_name\n    ensures: team.Team = new_name\n}\n"
            ),
            ["team.Team"]
        );
    }

    #[test]
    fn lambda_parameter_does_not_shadow_outside_the_lambda() {
        assert_eq!(
            dotted_alias_text(
                "rule Rename {\n    when: Renamed(squads, new_name)\n    requires: squads.any(team => team.name = new_name) and team.Active\n    ensures: Done(squads)\n}\n"
            ),
            ["team.Active"]
        );
    }

    #[test]
    fn trigger_parameter_does_not_shadow_in_another_rule() {
        assert_eq!(
            dotted_alias_text(
                "rule A {\n    when: Renamed(team)\n    ensures: team.name = \"a\"\n}\n\n\
                 rule B {\n    when: Pinged(squad)\n    ensures: team.Name = \"b\"\n}\n"
            ),
            ["team.Name"]
        );
    }

    #[test]
    fn let_in_one_branch_does_not_shadow_in_its_sibling() {
        assert_eq!(
            dotted_alias_text(
                "rule Rename {\n    when: Renamed(squad, flag)\n    if flag:\n        let team = squad\n        ensures: team.name = \"x\"\n    else:\n        ensures: team.Name = \"y\"\n}\n"
            ),
            ["team.Name"]
        );
    }

    #[test]
    fn let_inside_an_ensures_block_shadows_only_what_follows_it() {
        assert_eq!(
            dotted_alias_text(
                "rule Rename {\n    when: Renamed(squad)\n    ensures:\n        team.Before = 1\n        let team = squad\n        team.name = \"x\"\n}\n"
            ),
            ["team.Before"]
        );
    }

    #[test]
    fn field_of_one_entity_does_not_shadow_in_another() {
        assert_eq!(
            dotted_alias_text(
                "entity Member {\n    team: String\n    label: String = team.name\n}\n\n\
                 entity Badge {\n    title: String\n    label: String = team.Name\n}\n"
            ),
            ["team.Name"]
        );
    }

    #[test]
    fn predicate_bodies_are_not_reported() {
        // Inside `where`, `with` and `for … where`, an unqualified name may be
        // a field of the element; without its type the check cannot prove
        // `team` is the alias, so it reports nothing there.
        assert_eq!(
            dotted_alias_text(
                "entity Member {\n    squads: Squad with team.owner = this\n    active: squads where team.active\n}\n\n\
                 rule Sweep {\n    when: Swept(squads)\n    for s in squads where team.stale:\n        ensures: s.removed()\n}\n"
            ),
            Vec::<String>::new()
        );
    }

    #[test]
    fn variant_of_an_unknown_base_is_not_reported() {
        // The base's fields are unknown, so `team` may be one of them.
        assert_eq!(
            dotted_alias_text("variant Lead : team/Member {\n    label: String = team.name\n}\n"),
            Vec::<String>::new()
        );
    }

    // -----------------------------------------------------------------------
    // ALP-30: meaning no longer comes from plural names. A relationship states
    // its cardinality in its type, and an entity's name in value position
    // means all its instances. The v3 plural forms keep their meaning and are
    // reported with the form to write instead.
    // -----------------------------------------------------------------------

    const SLOTS: &str = "entity Candidacy {\n    status: open | closed\n    {field}\n}\n\n\
        entity InterviewSlot {\n    candidacy: Candidacy\n    status: proposed | confirmed\n}\n\n\
        entity Invitation {\n    candidacy: Candidacy\n}\n\n\
        entity Person {\n    candidacy: Candidacy\n}\n";

    fn relationship(field: &str) -> (String, Vec<Diagnostic>) {
        check_full(&SLOTS.replace("{field}", field))
    }

    fn messages<'a>(ds: &'a [Diagnostic], code: &str) -> Vec<&'a str> {
        ds.iter().filter(|d| d.code == Some(code)).map(|d| d.message.as_str()).collect()
    }

    #[test]
    fn a_relationship_that_states_its_cardinality_draws_nothing() {
        for field in [
            "slots: Set<InterviewSlot> with candidacy = this",
            "invitation: Invitation? with candidacy = this",
            "staff: Set<Person> with candidacy = this",
            "lead: Person? with candidacy = this",
        ] {
            let (_, ds) = relationship(field);
            assert!(
                !ds.iter().any(|d| d
                    .code
                    .is_some_and(|c| c.starts_with("allium.relationship.") || c == "allium.type.undefinedReference")),
                "{field}: {ds:?}"
            );
        }
    }

    #[test]
    fn a_bare_relationship_is_deprecated_with_the_type_its_name_implied() {
        let cases = [
            ("slots: InterviewSlot with candidacy = this", "write `Set<InterviewSlot>`."),
            ("invitation: Invitation with candidacy = this", "write `Invitation?`."),
            (
                "staff: Person with candidacy = this",
                "write `Person?` for at most one or `Set<Person>` for any number.",
            ),
        ];
        for (field, advice) in cases {
            let (src, ds) = relationship(field);
            let target = field.split(": ").nth(1).unwrap().split(' ').next().unwrap();
            assert_eq!(flagged_text(&src, &ds, "allium.relationship.implicitCardinality"), [target], "{field}");
            let m = messages(&ds, "allium.relationship.implicitCardinality");
            assert!(m[0].contains(advice), "{field}: {}", m[0]);
            assert!(m[0].contains("ALP-30"), "{field}: the message must explain itself: {}", m[0]);
        }
    }

    #[test]
    fn a_relationship_is_at_most_one_or_a_set() {
        for (field, ty) in [
            ("slots: List<InterviewSlot> with candidacy = this", "List<InterviewSlot>"),
            ("slots: Sequence<InterviewSlot> with candidacy = this", "Sequence<InterviewSlot>"),
            ("slots: Set<InterviewSlot>? with candidacy = this", "Set<InterviewSlot>?"),
        ] {
            let (src, ds) = relationship(field);
            assert_eq!(flagged_text(&src, &ds, "allium.relationship.invalidType"), [ty], "{field}");
        }
    }

    #[test]
    fn a_relationship_target_must_be_declared() {
        let (src, ds) = relationship("slots: Set<InterviewSlots> with candidacy = this");
        assert_eq!(flagged_text(&src, &ds, "allium.type.undefinedReference"), ["InterviewSlots"]);
        let (src, ds) = relationship("slots: Slot? with candidacy = this");
        assert_eq!(flagged_text(&src, &ds, "allium.type.undefinedReference"), ["Slot"]);
    }

    #[test]
    fn a_reverse_relationship_is_read_the_same_way() {
        let (src, ds) = check_full(
            "entity ShardGroup {\n    name: String\n}\n\n\
             entity Shard {\n    group: ShardGroup\n    ShardGroup.shards: Shard with group = this\n    ShardGroup.primary: Shard? with group = this\n}\n",
        );
        assert_eq!(flagged_text(&src, &ds, "allium.relationship.implicitCardinality"), ["Shard"]);
        assert!(messages(&ds, "allium.relationship.implicitCardinality")[0].contains("'shards'"));
    }

    #[test]
    fn variant_relationships_are_read_the_same_way() {
        let (src, ds) = check_full(
            "entity Node {\n    kind: Leaf\n}\n\n\
             variant Leaf : Node {\n    tags: Tag with node = this\n}\n\n\
             entity Tag {\n    node: Node\n}\n",
        );
        assert_eq!(flagged_text(&src, &ds, "allium.relationship.implicitCardinality"), ["Tag"]);
    }

    #[test]
    fn a_set_relationship_is_a_collection_and_an_optional_one_is_not() {
        let (src, ds) = relationship(
            "slots: Set<InterviewSlot> with candidacy = this\n    \
             invitation: Invitation? with candidacy = this\n    \
             busy: Boolean = slots.overlapping(status)\n    \
             sent: Boolean = invitation.delivered",
        );
        assert_eq!(flagged_text(&src, &ds, "allium.collection.unknownMethod"), ["overlapping"]);
    }

    const USERS: &str = "entity User {\n    active: Boolean\n}\n\n\
        entity Person {\n    active: Boolean\n}\n\n\
        rule Sweep {\n    when: SweepRequested()\n    {body}\n}\n";

    fn collection(body: &str) -> (String, Vec<Diagnostic>) {
        check_full(&USERS.replace("{body}", body))
    }

    #[test]
    fn an_entity_name_as_a_value_means_all_its_instances() {
        for body in [
            "for u in User where active:\n        ensures: u.active = false",
            "let n = User.count\n    ensures: Report.created(total: n)",
            "requires: User.any(u => u.active)\n    ensures: Done()",
            "let live = User where active\n    ensures: Done(live)",
        ] {
            let (_, ds) = collection(body);
            assert!(
                !ds.iter().any(|d| d.code.is_some_and(|c| c.starts_with("allium.collection."))),
                "{body}: {ds:?}"
            );
        }
    }

    #[test]
    fn a_plural_entity_name_is_deprecated_wherever_it_appears() {
        for body in [
            "for u in Users where active:\n        ensures: u.active = false",
            "let n = Users.count\n    ensures: Report.created(total: n)",
            "requires: Users.any(u => u.active)\n    ensures: Done()",
            "let live = Users where active\n    ensures: Done(live)",
            "requires: someone in Users\n    ensures: Done()",
            "ensures: Report.created(group: Users)",
        ] {
            let (src, ds) = collection(body);
            assert_eq!(flagged_text(&src, &ds, "allium.collection.pluralName"), ["Users"], "{body}");
            let m = messages(&ds, "allium.collection.pluralName");
            assert!(m[0].contains("Write `User`"), "{body}: {}", m[0]);
        }
    }

    #[test]
    fn an_undeclared_name_in_a_collection_position_is_unknown() {
        for body in [
            "for p in People:\n        ensures: p.active = false",
            "let n = People.count\n    ensures: Report.created(total: n)",
            "let live = People where active\n    ensures: Done(live)",
            "requires: someone in People\n    ensures: Done()",
        ] {
            let (src, ds) = collection(body);
            assert_eq!(flagged_text(&src, &ds, "allium.collection.unknownEntity"), ["People"], "{body}");
        }
    }

    #[test]
    fn plural_looking_names_that_are_declared_or_called_are_left_alone() {
        // A declared entity named like a plural is that entity.
        let (_, ds) = check_full(
            "entity Setting {\n    on: Boolean\n}\n\n\
             entity Settings {\n    on: Boolean\n}\n\n\
             rule R {\n    when: Go()\n    for s in Settings:\n        ensures: s.on = true\n}\n",
        );
        assert!(!has_code(&ds, "allium.collection.pluralName"), "{ds:?}");
        // A trigger whose name looks plural is a call, not a collection.
        let (_, ds) = collection("ensures: Users()");
        assert!(!has_code(&ds, "allium.collection.pluralName"), "{ds:?}");
        assert!(!has_code(&ds, "allium.collection.unknownEntity"), "{ds:?}");
    }
}

