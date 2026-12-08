//! Names of constants, binders and universe parameters.
//!
//! A name is an immutable shared string. Hierarchical names (`Nat.add`) are plain strings for
//! now; the type is opaque so a structured or interned representation can replace it later.

use std::fmt;
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Name(Rc<str>);

impl Name {
    pub fn new(s: &str) -> Name {
        Name(Rc::from(s))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// The name used for binders that are never referred to by name (arrows).
    pub fn anonymous() -> Name {
        Name::new("_")
    }

    pub fn is_anonymous(&self) -> bool {
        self.as_str() == "_"
    }
}

impl From<&str> for Name {
    fn from(s: &str) -> Name {
        Name::new(s)
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", &*self.0)
    }
}
