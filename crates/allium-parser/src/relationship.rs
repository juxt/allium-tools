//! Relationship cardinality (ALP-30).
//!
//! A relationship (`name: R with predicate`) takes its cardinality from its
//! declared type: `T?` is at most one, `Set<T>` any number. The bare form
//! `T with ...` is deprecated; it keeps the meaning v3 gave it, which the
//! field name decided, and the checker reports it with the explicit form to
//! write instead. The plural rules in this module exist only to read that
//! deprecated form and the deprecated plural entity collections (`Users`).

use crate::ast::Expr;

/// How many related entities a relationship holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cardinality {
    /// `T?`, or a bare `T` whose name reads as singular.
    AtMostOne,
    /// `Set<T>`, or a bare `T` whose name reads as plural.
    Many,
    /// A bare `T` whose name reads as neither.
    Undecided,
}

/// A relationship field's declared type, read by ALP-30.
#[derive(Debug, Clone, Copy)]
pub enum RelationshipType<'a> {
    /// `T?` or `Set<T>`: the cardinality is written in the type.
    Declared { target: &'a Expr, cardinality: Cardinality },
    /// Bare `T`: deprecated, cardinality read from the field name.
    Implicit { target: &'a Expr, cardinality: Cardinality },
    /// Any other type, such as `List<T>`: not a relationship type.
    Invalid { ty: &'a Expr },
}

impl<'a> RelationshipType<'a> {
    pub fn cardinality(&self) -> Option<Cardinality> {
        match self {
            Self::Declared { cardinality, .. } | Self::Implicit { cardinality, .. } => {
                Some(*cardinality)
            }
            Self::Invalid { .. } => None,
        }
    }

    pub fn target(&self) -> Option<&'a Expr> {
        match self {
            Self::Declared { target, .. } | Self::Implicit { target, .. } => Some(target),
            Self::Invalid { .. } => None,
        }
    }
}

/// Read a field's value as a relationship, if it is one (`... with ...`).
pub fn relationship_type<'a>(field: &str, value: &'a Expr) -> Option<RelationshipType<'a>> {
    let Expr::With { source, .. } = value else { return None };
    let source = source.as_ref();
    Some(match source {
        Expr::TypeOptional { inner, .. } if is_type_name(inner) => RelationshipType::Declared {
            target: inner,
            cardinality: Cardinality::AtMostOne,
        },
        Expr::GenericType { name, args, .. }
            if matches!(name.as_ref(), Expr::Ident(id) if id.name == "Set")
                && args.len() == 1
                && is_type_name(&args[0]) =>
        {
            RelationshipType::Declared { target: &args[0], cardinality: Cardinality::Many }
        }
        _ if is_type_name(source) => RelationshipType::Implicit {
            target: source,
            cardinality: implicit_cardinality(field, type_name(source).unwrap_or_default()),
        },
        _ => RelationshipType::Invalid { ty: source },
    })
}

fn is_type_name(expr: &Expr) -> bool {
    matches!(expr, Expr::Ident(_) | Expr::QualifiedName(_))
}

/// The unqualified name of a type reference (`Slot`, `alias/Slot`).
pub fn type_name(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Ident(id) => Some(&id.name),
        Expr::QualifiedName(q) => Some(&q.name),
        _ => None,
    }
}

/// The v3 reading of a bare relationship: a field named as a regular plural
/// of its target's snake_case name, or of that name's last word, is a
/// collection (`slots: InterviewSlot`); one named as the singular is at most
/// one (`invitation: Invitation`, `slot: InterviewSlot`). Any other name was
/// never defined by the rule and is left undecided.
fn implicit_cardinality(field: &str, target: &str) -> Cardinality {
    let snake = to_snake_case(target);
    let last = snake.rsplit('_').next().unwrap_or(&snake).to_string();
    let bases = [snake, last];
    if bases.iter().any(|b| entity_collection_names(b).iter().any(|p| p == field)) {
        Cardinality::Many
    } else if bases.iter().any(|b| b == field) {
        Cardinality::AtMostOne
    } else {
        Cardinality::Undecided
    }
}

/// The regular plurals v3 accepted for an entity's collection (`Users`,
/// `Addresses`, `Candidacies`). Used only to recognise deprecated forms.
pub fn entity_collection_names(entity: &str) -> Vec<String> {
    let mut out = vec![format!("{entity}s"), format!("{entity}es")];
    let mut chars = entity.chars().rev();
    if let (Some('y'), Some(prev)) = (chars.next(), chars.next()) {
        if !"aeiouAEIOU".contains(prev) {
            out.push(format!("{}ies", &entity[..entity.len() - 1]));
        }
    }
    out
}

fn to_snake_case(name: &str) -> String {
    let mut out = String::new();
    for (i, c) in name.chars().enumerate() {
        if c.is_uppercase() {
            if i > 0 {
                out.push('_');
            }
            out.extend(c.to_lowercase());
        } else {
            out.push(c);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{BlockItemKind, Decl};

    fn field(decl: &str) -> (String, Expr) {
        let src = format!("-- allium: 3\nentity E {{\n    {decl}\n}}\n");
        let module = crate::parse(&src).module;
        let Decl::Block(b) = &module.declarations[0] else { panic!("no entity") };
        let BlockItemKind::Assignment { name, value } = &b.items[0].kind else {
            panic!("no field")
        };
        (name.name.clone(), value.clone())
    }

    fn read(decl: &str) -> (&'static str, Option<Cardinality>, Option<String>) {
        let (name, value) = field(decl);
        let rel = relationship_type(&name, &value).expect("a relationship");
        let kind = match rel {
            RelationshipType::Declared { .. } => "declared",
            RelationshipType::Implicit { .. } => "implicit",
            RelationshipType::Invalid { .. } => "invalid",
        };
        (kind, rel.cardinality(), rel.target().and_then(type_name).map(str::to_string))
    }

    #[test]
    fn the_type_declares_the_cardinality_whatever_the_name() {
        use Cardinality::*;
        let t = Some("Slot".to_string());
        assert_eq!(read("slot: Slot? with owner = this"), ("declared", Some(AtMostOne), t.clone()));
        assert_eq!(read("slots: Slot? with owner = this"), ("declared", Some(AtMostOne), t.clone()));
        assert_eq!(read("slot: Set<Slot> with owner = this"), ("declared", Some(Many), t.clone()));
        assert_eq!(read("feedback: Set<Slot> with owner = this"), ("declared", Some(Many), t));
        assert_eq!(
            read("slots: Set<lib/Slot> with owner = this"),
            ("declared", Some(Many), Some("Slot".to_string()))
        );
    }

    #[test]
    fn a_bare_type_reads_its_cardinality_from_the_name() {
        use Cardinality::*;
        assert_eq!(read("slots: InterviewSlot with owner = this").1, Some(Many));
        assert_eq!(read("interview_slots: InterviewSlot with owner = this").1, Some(Many));
        assert_eq!(read("candidacies: Candidacy with owner = this").1, Some(Many));
        assert_eq!(read("slot: InterviewSlot with owner = this").1, Some(AtMostOne));
        assert_eq!(read("invitation: Invitation with owner = this").1, Some(AtMostOne));
        assert_eq!(read("feedback: Feedback with owner = this").1, Some(AtMostOne));
        assert_eq!(read("staff: Person with owner = this").1, Some(Undecided));
        assert_eq!(read("people: Person with owner = this").1, Some(Undecided));
        assert_eq!(read("staff: Person with owner = this").0, "implicit");
    }

    #[test]
    fn other_types_are_not_relationship_types() {
        for decl in [
            "slots: List<Slot> with owner = this",
            "slots: Sequence<Slot> with owner = this",
            "slots: Set<Slot>? with owner = this",
        ] {
            assert_eq!(read(decl).0, "invalid", "{decl}");
        }
    }

    #[test]
    fn fields_without_with_are_not_relationships() {
        for decl in ["slot: Slot", "slots: Set<Slot>", "open: slots where status = open"] {
            let (name, value) = field(decl);
            assert!(relationship_type(&name, &value).is_none(), "{decl}");
        }
    }

    #[test]
    fn entity_collection_names_cover_regular_plurals() {
        assert_eq!(entity_collection_names("User"), ["Users", "Useres"]);
        assert!(entity_collection_names("Candidacy").contains(&"Candidacies".to_string()));
        assert!(!entity_collection_names("Survey").contains(&"Surveies".to_string()));
    }
}
