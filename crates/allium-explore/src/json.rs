//! A minimal JSON writer, so the ledger has a machine-readable form without new dependencies.

#[derive(Clone, Debug)]
pub enum J {
    Null,
    Bool(bool),
    Num(u64),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
}

impl J {
    pub fn s(x: impl Into<String>) -> J {
        J::Str(x.into())
    }

    pub fn obj(pairs: Vec<(&str, J)>) -> J {
        J::Obj(pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
    }

    pub fn strs<I: IntoIterator<Item = S>, S: Into<String>>(xs: I) -> J {
        J::Arr(xs.into_iter().map(|x| J::Str(x.into())).collect())
    }

    pub fn opt<T>(x: Option<T>, f: impl FnOnce(T) -> J) -> J {
        x.map_or(J::Null, f)
    }

    pub fn write(&self, out: &mut String, indent: usize) {
        let pad = |n: usize| "  ".repeat(n);
        match self {
            J::Null => out.push_str("null"),
            J::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            J::Num(n) => out.push_str(&n.to_string()),
            J::Str(s) => escape(s, out),
            J::Arr(xs) if xs.is_empty() => out.push_str("[]"),
            J::Obj(xs) if xs.is_empty() => out.push_str("{}"),
            J::Arr(xs) => {
                out.push_str("[\n");
                for (i, x) in xs.iter().enumerate() {
                    out.push_str(&pad(indent + 1));
                    x.write(out, indent + 1);
                    if i + 1 < xs.len() {
                        out.push(',');
                    }
                    out.push('\n');
                }
                out.push_str(&pad(indent));
                out.push(']');
            }
            J::Obj(xs) => {
                out.push_str("{\n");
                for (i, (k, x)) in xs.iter().enumerate() {
                    out.push_str(&pad(indent + 1));
                    escape(k, out);
                    out.push_str(": ");
                    x.write(out, indent + 1);
                    if i + 1 < xs.len() {
                        out.push(',');
                    }
                    out.push('\n');
                }
                out.push_str(&pad(indent));
                out.push('}');
            }
        }
    }

    pub fn pretty(&self) -> String {
        let mut s = String::new();
        self.write(&mut s, 0);
        s.push('\n');
        s
    }
}

fn escape(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escapes_and_nests() {
        let j = J::obj(vec![("a", J::s("x\"y\n")), ("b", J::Arr(vec![J::Num(1), J::Null]))]);
        assert_eq!(j.pretty(), "{\n  \"a\": \"x\\\"y\\n\",\n  \"b\": [\n    1,\n    null\n  ]\n}\n");
    }
}
