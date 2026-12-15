//! States as flat rows of small integers.
//!
//! The search keeps every state it has seen and compares each new state with them, so how a
//! state is stored decides much of its cost. A state of the machine is a `State.mk` record whose
//! fields are first-order values or finite functions (`balance : Account -> Money`,
//! `seen : IdempotencyKey -> Prop`). Within one instance the shape of every field is fixed: the
//! keys of each function and the type of each value. So a state is stored as a [`Row`]: the
//! values of every field, functions spelled out key by key in a fixed order, each value replaced
//! by its number in a table of the values met so far ([`Atoms`]). Two states are equal exactly
//! when their rows are, a row hashes as a short run of integers, and copying one copies a few
//! words.
//!
//! [`Codec`] holds the layout of one instance and converts both ways:
//! * [`Codec::encode`] reads a state the machine computed into a row. Most steps change one or
//!   two fields; a field the step left as it was is still the very value [`Codec::decode`] made
//!   for the state before, so its part of the row is copied without being looked at.
//! * [`Codec::decode`] makes the machine's value of a row, to run the next steps and the claims.
//! * [`Codec::data`] gives a row as [`Data`], for traces and rendering.
//!
//! The layout follows the normal form of [`Machine::to_data`] exactly (keys in the order of
//! [`Data`], a proposition as its truth value), so a row and the [`Data`] it decodes to carry
//! the same information.

use crate::exec::{Cid, Data, Machine, Purpose, Table, R, V};
use crate::fx::FxHashMap;
use std::rc::Rc;

/// A state: one atom per value, field after field.
pub type Row = Rc<[u32]>;

/// Every first-order value met in one instance, numbered in the order met.
#[derive(Default)]
pub struct Atoms {
    ids: FxHashMap<Data, u32>,
    data: Vec<Data>,
    /// The machine's value of each atom, made once.
    vals: Vec<V>,
}

impl Atoms {
    fn intern(&mut self, mach: &Machine, d: Data) -> u32 {
        if let Some(i) = self.ids.get(&d) {
            return *i;
        }
        let i = self.data.len() as u32;
        self.vals.push(mach.from_data(&d));
        self.data.push(d.clone());
        self.ids.insert(d, i);
        i
    }
}

/// The shape of a field's type within an instance.
enum Shape {
    /// One value: a truth value where the type is a proposition, otherwise a first-order value.
    Value { prop: bool },
    /// A finite function: its keys in [`Data`] order, each with the shape of its value (the
    /// type of the value may depend on the key: `balance(a) : Money(ccy(a))`).
    Fun { keys: Rc<[Data]>, key_vals: Vec<V>, cods: Vec<Shape>, width: usize },
}

impl Shape {
    /// Mirrors [`Machine::to_data`] on the field's type.
    fn of(mach: &mut Machine, ty: &V) -> R<Shape> {
        match ty {
            V::Sort(true) => Ok(Shape::Value { prop: true }),
            V::Pi(dom, clo) if !mach.is_prop(ty)? => {
                let mut entries = Vec::new();
                for k in mach.values_of(dom, Purpose::Key)? {
                    let kd = mach.to_data_untyped(&k)?;
                    let cod = mach.inst(clo, k.clone());
                    entries.push((kd, k, Shape::of(mach, &cod)?));
                }
                entries.sort_by(|a, b| a.0.cmp(&b.0));
                let width = entries.iter().map(|(_, _, s)| s.width()).sum();
                let mut keys = Vec::new();
                let mut key_vals = Vec::new();
                let mut cods = Vec::new();
                for (kd, k, s) in entries {
                    keys.push(kd);
                    key_vals.push(k);
                    cods.push(s);
                }
                Ok(Shape::Fun { keys: keys.into(), key_vals, cods, width })
            }
            _ => Ok(Shape::Value { prop: false }),
        }
    }

    fn width(&self) -> usize {
        match self {
            Shape::Value { .. } => 1,
            Shape::Fun { width, .. } => *width,
        }
    }
}

/// The layout of the states of one instance, and the atoms met so far.
pub struct Codec {
    state_mk: Cid,
    /// Per field: its shape, or why its type cannot be laid out (reported when a state is read).
    fields: Vec<R<Shape>>,
    /// Per field: where its atoms start in a row.
    offsets: Vec<usize>,
    width: usize,
    atoms: Atoms,
    /// Remembered outcomes of steps and claims for the current exploration ([`crate::memo`]).
    pub(crate) memo: Option<crate::memo::Memo>,
}

impl Codec {
    /// The layout for the current instance, from the types of the fields of `State.mk`.
    pub fn new(mach: &mut Machine, state_mk: Cid, field_tys: &[V]) -> Codec {
        let fields: Vec<R<Shape>> = field_tys.iter().map(|t| Shape::of(mach, t)).collect();
        let mut offsets = Vec::with_capacity(fields.len());
        let mut width = 0;
        for f in &fields {
            offsets.push(width);
            width += f.as_ref().map_or(0, Shape::width);
        }
        Codec { state_mk, fields, offsets, width, atoms: Atoms::default(), memo: None }
    }

    /// The row of a state the machine computed. `before` is the state the step started from
    /// (its row, and the field values [`Codec::decode`] made of it), where there is one.
    pub fn encode(&mut self, mach: &mut Machine, v: &V, before: Option<(&[u32], &[V])>) -> R<Row> {
        let V::Head(k, sp) = v else {
            return Err(format!("a state that is not a `State.mk` record: {}", describe(v)));
        };
        if *k != self.state_mk || sp.len() != self.fields.len() {
            return Err("a state that is not a `State.mk` record".into());
        }
        let mut row = Vec::with_capacity(self.width);
        for (i, f) in sp.iter().enumerate() {
            let shape = self.fields[i].as_ref().map_err(Clone::clone)?;
            match before {
                // Unchanged by the step: the very value decoded from the state before.
                Some((row0, vals0)) if same(f, &vals0[i]) => {
                    let at = self.offsets[i];
                    row.extend_from_slice(&row0[at..at + shape.width()]);
                }
                _ => encode_value(mach, &mut self.atoms, shape, f, &mut row)?,
            }
        }
        Ok(row.into())
    }

    /// The machine's value of a row: the `State.mk` record, and its fields.
    pub fn decode(&self, row: &[u32]) -> (V, Vec<V>) {
        let mut fields = Vec::with_capacity(self.fields.len());
        let mut at = 0;
        for f in &self.fields {
            fields.push(match f {
                Ok(shape) => decode_value(&self.atoms, shape, row, &mut at),
                // Never reached: `encode` refuses a state with such a field, so it has no row.
                Err(e) => V::Stuck(Rc::from(e.as_str())),
            });
        }
        (V::Head(self.state_mk, Rc::new(fields.clone())), fields)
    }

    /// A row as data, field by field: what [`Machine::to_data`] gives for the same state.
    pub fn data(&self, row: &[u32]) -> Vec<Data> {
        (0..self.fields.len()).map(|i| self.field_data(row, i)).collect()
    }

    /// Per position of a row: the field it belongs to and the keys that lead to it (none for a
    /// field that is one value).
    pub fn slot_paths(&self) -> Vec<(usize, Vec<Data>)> {
        fn walk(shape: &Shape, field: usize, path: &mut Vec<Data>, out: &mut Vec<(usize, Vec<Data>)>) {
            match shape {
                Shape::Value { .. } => out.push((field, path.clone())),
                Shape::Fun { keys, cods, .. } => {
                    for (k, c) in keys.iter().zip(cods) {
                        path.push(k.clone());
                        walk(c, field, path, out);
                        path.pop();
                    }
                }
            }
        }
        let mut out = Vec::with_capacity(self.width);
        for (i, f) in self.fields.iter().enumerate() {
            if let Ok(shape) = f {
                walk(shape, i, &mut Vec::new(), &mut out);
            }
        }
        out
    }

    /// The value an atom stands for.
    pub fn atom(&self, a: u32) -> &Data {
        &self.atoms.data[a as usize]
    }

    /// How many positions a row has.
    pub fn width(&self) -> usize {
        self.width
    }

    /// How many atoms have been met.
    pub fn atom_count(&self) -> usize {
        self.atoms.data.len()
    }

    /// The atom of a value, numbering it if it is new.
    pub fn intern(&mut self, mach: &Machine, d: Data) -> u32 {
        self.atoms.intern(mach, d)
    }

    /// The positions of field `i` in a row. Two rows agree on the field exactly where they agree
    /// at these positions (values are numbered one to one).
    pub fn field_range(&self, i: usize) -> std::ops::Range<usize> {
        let at = self.offsets[i];
        at..at + self.fields[i].as_ref().map_or(0, Shape::width)
    }

    /// One field of a row, as data.
    pub fn field_data(&self, row: &[u32], i: usize) -> Data {
        let Ok(shape) = &self.fields[i] else { return Data::Proof };
        let mut at = self.offsets[i];
        data_value(&self.atoms, shape, row, &mut at)
    }
}

/// Is this field value the very one decoded from the state before (not merely equal)?
fn same(a: &V, b: &V) -> bool {
    match (a, b) {
        (V::Table(x), V::Table(y)) => Rc::ptr_eq(x, y),
        _ => false,
    }
}

fn describe(v: &V) -> String {
    match v {
        V::Stuck(r) => r.to_string(),
        _ => "an unexpected value".into(),
    }
}

fn encode_value(mach: &mut Machine, atoms: &mut Atoms, shape: &Shape, v: &V, row: &mut Vec<u32>) -> R<()> {
    match shape {
        Shape::Value { prop: true } => {
            let b = mach.decide(v)?;
            row.push(atoms.intern(mach, Data::Truth(b)));
        }
        Shape::Value { prop: false } => {
            let d = mach.to_data_untyped(v)?;
            row.push(atoms.intern(mach, d));
        }
        Shape::Fun { keys, key_vals, cods, .. } => {
            // A table laid out by `decode` has these very keys: read its values directly.
            let table = match v {
                V::Table(t) if Rc::ptr_eq(&t.keys, keys) => Some(t.clone()),
                _ => None,
            };
            for (j, cod) in cods.iter().enumerate() {
                let x = match &table {
                    Some(t) => t.vals[j].clone(),
                    None => mach.apply(v.clone(), key_vals[j].clone()),
                };
                encode_value(mach, atoms, cod, &x, row)?;
            }
        }
    }
    Ok(())
}

fn decode_value(atoms: &Atoms, shape: &Shape, row: &[u32], at: &mut usize) -> V {
    match shape {
        Shape::Value { .. } => {
            let v = atoms.vals[row[*at] as usize].clone();
            *at += 1;
            v
        }
        Shape::Fun { keys, cods, .. } => {
            let vals = cods.iter().map(|c| decode_value(atoms, c, row, at)).collect();
            V::Table(Rc::new(Table { keys: keys.clone(), vals }))
        }
    }
}

fn data_value(atoms: &Atoms, shape: &Shape, row: &[u32], at: &mut usize) -> Data {
    match shape {
        Shape::Value { .. } => {
            let d = atoms.data[row[*at] as usize].clone();
            *at += 1;
            d
        }
        Shape::Fun { keys, cods, .. } => {
            Data::Fun(keys.iter().zip(cods).map(|(k, c)| (k.clone(), data_value(atoms, c, row, at))).collect())
        }
    }
}
