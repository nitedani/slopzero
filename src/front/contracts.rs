//! Path-sensitive contract checks. Only a concrete replay may emit a counterexample.

use crate::finding::Span;
use crate::model::{FileId, FunctionId};
use crate::study::model_check::{Domain, Val};
use oxc_ast::ast::*;
use oxc_span::GetSpan;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Tag {
    Requires,
    Ensures,
    Decreases,
    LoopInvariant,
    Assert,
}

pub(crate) struct Clause<'a> {
    pub tag: Tag,
    pub source: String,
    pub span: Span,
    pub expr: Option<&'a Expression<'a>>,
    pub literals: BTreeSet<Val>,
}

pub(crate) enum Body<'a> {
    Block(&'a [Statement<'a>], u32),
    Expr(&'a Expression<'a>),
}

pub(crate) struct Routine<'a> {
    pub file: FileId,
    pub name: String,
    pub params: Vec<(String, Option<Domain>)>,
    pub body: Body<'a>,
    pub clauses: Vec<usize>,
    pub sites: BTreeMap<u32, Vec<usize>>,
    pub writes: Vec<(u32, String)>,
    pub calls: BTreeMap<u32, (FunctionId, Span)>,
    pub fields: Vec<(String, &'a Expression<'a>)>,
    pub constants: Vec<(&'a str, &'a Expression<'a>)>,
    pub samples: BTreeSet<Val>,
}

#[derive(Default)]
pub(crate) struct Contracts<'a> {
    pub routines: BTreeMap<FunctionId, Routine<'a>>,
    pub clauses: Vec<Clause<'a>>,
}

pub(crate) struct Failure {
    pub file: FileId,
    pub span: Span,
    pub target: FunctionId,
    pub clause: usize,
    pub inputs: String,
    pub detail: String,
}

// Overflow makes the path unknown. It must never turn an inequality into a proof.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Q(i128, i128);

impl Q {
    const ZERO: Self = Self(0, 1);
    const ONE: Self = Self(1, 1);
    fn new(n: i128, d: i128) -> Option<Self> {
        if d == 0 {
            return None;
        }
        let (mut a, mut b) = (n.checked_abs()?, d.checked_abs()?);
        while b != 0 {
            (a, b) = (b, a % b)
        }
        let g = a * d.signum();
        Some(Self(n / g, d / g))
    }
    fn number(x: f64) -> Option<Self> {
        if !x.is_finite() {
            return None;
        }
        if x == 0. {
            return Some(Self::ZERO);
        }
        let bits = x.abs().to_bits();
        let mantissa = (bits & ((1 << 52) - 1)) | (1 << 52);
        let exp = ((bits >> 52) as i32) - 1023 - 52;
        let n = i128::from(mantissa) * (if x < 0. { -1 } else { 1 });
        if exp >= 0 {
            Self::new(n.checked_mul(2i128.checked_pow(exp as u32)?)?, 1)
        } else {
            Self::new(n, 2i128.checked_pow((-exp) as u32)?)
        }
    }
    fn add(self, r: Self) -> Option<Self> {
        Self::new(self.0.checked_mul(r.1)?.checked_add(r.0.checked_mul(self.1)?)?, self.1.checked_mul(r.1)?)
    }
    fn mul(self, r: Self) -> Option<Self> {
        Self::new(self.0.checked_mul(r.0)?, self.1.checked_mul(r.1)?)
    }
    fn neg(self) -> Self {
        Self(-self.0, self.1)
    }
    fn inv(self) -> Option<Self> {
        Self::new(self.1, self.0)
    }
    fn value(self) -> f64 {
        self.0 as f64 / self.1 as f64
    }
}

#[derive(Clone, Debug)]
struct Linear {
    terms: BTreeMap<usize, Q>,
    offset: Q,
}
impl Linear {
    fn constant(offset: Q) -> Self {
        Self { terms: BTreeMap::new(), offset }
    }
    fn var(i: usize) -> Self {
        Self { terms: BTreeMap::from([(i, Q::ONE)]), offset: Q::ZERO }
    }
    fn scale(mut self, q: Q) -> Option<Self> {
        if q == Q::ZERO {
            return Some(Self::constant(q));
        }
        self.offset = self.offset.mul(q)?;
        for a in self.terms.values_mut() {
            *a = a.mul(q)?
        }
        Some(self)
    }
    fn plus(mut self, r: &Self) -> Option<Self> {
        self.offset = self.offset.add(r.offset)?;
        for (&i, &a) in &r.terms {
            let v = self.terms.entry(i).or_insert(Q::ZERO);
            *v = v.add(a)?;
            if *v == Q::ZERO {
                self.terms.remove(&i);
            }
        }
        Some(self)
    }
    fn eval(&self, point: &[Q]) -> Option<Q> {
        self.terms.iter().try_fold(self.offset, |sum, (&i, &a)| sum.add(a.mul(point[i])?))
    }
}

// Each row means lhs <= 0, or lhs < 0 for an open half-space.
#[derive(Clone)]
struct Row {
    lhs: Linear,
    strict: bool,
}

#[derive(Clone, Copy)]
struct Bound {
    at: Q,
    strict: bool,
}
impl Bound {
    fn accepts(self, q: Q) -> Option<bool> {
        let delta = q.add(self.at.neg())?.0;
        Some(delta > 0 || (delta == 0 && !self.strict))
    }
    fn tighten(slot: &mut Option<Self>, new: Self) -> Option<()> {
        if let Some(old) = slot {
            let delta = new.at.add(old.at.neg())?.0;
            if delta < 0 || (delta == 0 && old.strict) {
                return Some(());
            }
        }
        *slot = Some(new);
        Some(())
    }
}

fn between(lo: Option<Bound>, neg_hi: Option<Bound>) -> Option<Q> {
    let inside = |x: Q| -> Option<bool> {
        Some(lo.map(|b| b.accepts(x)).unwrap_or(Some(true))? && neg_hi.map(|b| b.accepts(x.neg())).unwrap_or(Some(true))?)
    };
    if inside(Q::ZERO)? {
        return Some(Q::ZERO);
    }
    for (bound, sign) in [(lo, 1), (neg_hi, -1)] {
        if let Some(b) = bound {
            let Q(n, d) = b.at;
            let x = Q(n.div_euclid(d).checked_add(i128::from(b.strict || n % d != 0))?.checked_mul(sign)?, 1);
            if inside(x)? {
                return Some(x);
            }
            let edge = if sign > 0 { b.at } else { b.at.neg() };
            if inside(edge)? {
                return Some(edge);
            }
        }
    }
    let middle = lo?.at.add(neg_hi?.at.neg())?.mul(Q(1, 2))?;
    inside(middle)?.then_some(middle)
}

// Fourier-Motzkin projection, retaining each pair of bounds to reconstruct a rational witness.
fn solve(rows: &[Row], n: usize) -> Option<Vec<Q>> {
    let mut system = rows.to_vec();
    let mut bounds = Vec::new();
    for i in 0..n {
        let (mut lower, mut upper, mut rest) = (Vec::new(), Vec::new(), Vec::new());
        for mut row in system {
            if row.lhs.terms.is_empty() {
                if row.lhs.offset.0 > 0 || (row.strict && row.lhs.offset == Q::ZERO) {
                    return None;
                }
            } else if let Some(a) = row.lhs.terms.remove(&i) {
                row.lhs = row.lhs.scale(Q::new(a.1, a.0.abs())?)?;
                if a.0 < 0 { lower.push(row) } else { upper.push(row) }
            } else {
                rest.push(row)
            }
        }
        if lower.len() * upper.len() + rest.len() > 4096 {
            return None;
        }
        for l in &lower {
            for u in &upper {
                rest.push(Row { lhs: l.lhs.clone().plus(&u.lhs)?, strict: l.strict || u.strict });
            }
        }
        bounds.push((lower, upper));
        system = rest;
    }
    if system.iter().any(|r| r.lhs.offset.0 > 0 || (r.strict && r.lhs.offset == Q::ZERO)) {
        return None;
    }
    let mut point = vec![Q::ZERO; n];
    for (i, (lower, upper)) in bounds.into_iter().enumerate().rev() {
        let limit = |rows: Vec<Row>| -> Option<Option<Bound>> {
            let mut slot = None;
            for r in rows {
                Bound::tighten(&mut slot, Bound { at: r.lhs.eval(&point)?, strict: r.strict })?;
            }
            Some(slot)
        };
        point[i] = between(limit(lower)?, limit(upper)?)?;
    }
    Some(point)
}

#[derive(Clone, Debug)]
enum Value {
    Known(Val),
    Object(Rc<RefCell<Val>>),
    Symbol(Linear),
    Unknown,
}
impl Value {
    fn concrete(v: Val) -> Self {
        if matches!(v, Val::Arr(_) | Val::Obj(_)) { Self::Object(Rc::new(RefCell::new(v))) } else { Self::Known(v) }
    }
    fn snapshot(&self) -> Self {
        match self {
            Self::Object(v) => Self::Known(v.borrow().clone()),
            _ => self.clone(),
        }
    }
    fn number(x: f64) -> Self {
        Self::Known(Val::num(x))
    }
    fn boolean(b: bool) -> Self {
        Self::Known(Val::Bool(b))
    }
    fn known(&self) -> Option<&Val> {
        if let Self::Known(v) = self { Some(v) } else { None }
    }
    fn num(&self) -> Option<f64> {
        if let Val::Num(n) = self.known()? { Some(n.0) } else { None }
    }
    fn linear(&self) -> Option<Linear> {
        match self {
            Self::Symbol(l) => Some(l.clone()),
            _ => Some(Linear::constant(Q::number(self.num()?)?)),
        }
    }
    fn show(&self) -> String {
        self.snapshot().known().map_or_else(|| "?".into(), ToString::to_string)
    }
    fn key(&self) -> Option<String> {
        match self.known()? {
            Val::Str(s) => Some(s.clone()),
            Val::Num(n) => Some(n.0.to_string()),
            _ => None,
        }
    }
    fn read(&self, key: &str) -> Option<Self> {
        let v = match self.snapshot().known()? {
            Val::Obj(map) => map.get(key).cloned().unwrap_or(Val::Undefined),
            Val::Arr(a) if key == "length" => Val::num(a.len() as f64),
            Val::Arr(a) => a.get(key.parse::<usize>().ok()?).cloned().unwrap_or(Val::Undefined),
            Val::Str(s) if key == "length" => Val::num(s.encode_utf16().count() as f64),
            Val::Str(s) => s
                .encode_utf16()
                .nth(key.parse::<usize>().ok()?)
                .map(|u| String::from_utf16(&[u]).ok().map(Val::Str))
                .unwrap_or(Some(Val::Undefined))?,
            _ => return None,
        };
        Some(Self::Known(v))
    }
}

type Vars = BTreeMap<String, Value>;
struct Frame {
    id: FunctionId,
    vars: Vars,
    old: Vars,
    spec: bool,
    metrics: Vec<(usize, Value)>,
}

enum Flow {
    Next,
    Return(Value),
    Break,
    Continue,
}

#[derive(Default)]
struct Search {
    todo: Vec<Vec<bool>>,
    candidates: BTreeSet<Vec<Val>>,
    failures: BTreeMap<(FileId, u32, usize), Failure>,
}

struct Run<'a, 's> {
    db: &'s Contracts<'a>,
    search: &'s mut Search,
    root: FunctionId,
    inputs: &'s [Val],
    symbolic: bool,
    outside_contract: bool,
    choices: Vec<bool>,
    step: usize,
    rows: Vec<Row>,
    dimensions: usize,
    fuel: usize,
    depth: usize,
}

fn inputs(f: &Routine, args: &[Value]) -> String {
    f.params.iter().zip(args).map(|((name, _), v)| format!("{name} = {}", v.show())).collect::<Vec<_>>().join(", ")
}

impl<'a> Contracts<'a> {
    pub fn check(&self) -> Vec<Failure> {
        let mut search = Search::default();
        for (&id, f) in &self.routines {
            if f.clauses.is_empty()
                && f.sites.is_empty()
                && !f.calls.values().any(|(target, _)| {
                    self.routines.get(target).is_some_and(|t| t.clauses.iter().any(|&i| self.clauses[i].tag == Tag::Requires))
                })
            {
                continue;
            }
            let domains: Vec<_> = f.params.iter().map(|(_, dom)| samples(dom.as_ref(), &f.samples)).collect();
            let seed: Vec<_> = domains.iter().map(|vs| vs.first().cloned().unwrap_or(Val::Undefined)).collect();
            search.candidates.clear();
            let flags: Vec<_> = domains
                .iter()
                .enumerate()
                .filter(|(_, vs)| vs.contains(&Val::Bool(false)) && vs.contains(&Val::Bool(true)))
                .map(|(i, _)| i)
                .take(6)
                .collect();
            for mask in 0..1usize << flags.len() {
                let mut initial = seed.clone();
                for (bit, &i) in flags.iter().enumerate() {
                    if matches!(seed[i], Val::Bool(_)) || mask != 0 {
                        initial[i] = Val::Bool(mask & (1 << bit) != 0);
                    }
                }
                search.todo = vec![vec![]];
                for _ in 0..512 {
                    let Some(choices) = search.todo.pop() else { break };
                    self.run(&mut search, id, &initial, Some(choices));
                }
            }
            let mut cases = std::mem::take(&mut search.candidates);
            for (i, vs) in domains.iter().enumerate() {
                for v in vs {
                    let mut a = seed.clone();
                    a[i] = v.clone();
                    cases.insert(a);
                }
            }
            let count = domains.iter().fold(1usize, |n, vs| n.saturating_mul(vs.len())).min(2048);
            for mut k in 0..count {
                let mut args = Vec::new();
                for vs in &domains {
                    args.push(vs[k % vs.len()].clone());
                    k /= vs.len();
                }
                cases.insert(args);
            }
            for args in cases {
                if f.params.iter().zip(&args).all(|((_, d), v)| d.as_ref().is_none_or(|d| accepts(d, v))) {
                    self.run(&mut search, id, &args, None);
                }
            }
        }
        search.failures.into_values().collect()
    }
    fn run(&self, search: &mut Search, root: usize, inputs: &[Val], plan: Option<Vec<bool>>) {
        let symbolic = plan.is_some();
        let mut run = Run {
            db: self,
            search,
            root,
            inputs,
            symbolic,
            outside_contract: false,
            choices: plan.unwrap_or_default(),
            step: 0,
            rows: Vec::new(),
            dimensions: inputs.len(),
            fuel: 4096,
            depth: 0,
        };
        let args = inputs
            .iter()
            .enumerate()
            .map(|(i, v)| if symbolic && matches!(v, Val::Num(_)) { Value::Symbol(Linear::var(i)) } else { Value::concrete(v.clone()) })
            .collect();
        run.invoke(root, args, None);
        if symbolic {
            run.candidate();
        }
    }
}

fn accepts(d: &Domain, v: &Val) -> bool {
    match d {
        Domain::Number => matches!(v, Val::Num(_)),
        Domain::String => matches!(v, Val::Str(_)),
        Domain::Bool => matches!(v, Val::Bool(_)),
        Domain::Literals(vs) => vs.contains(v),
        Domain::Union(ds) => ds.iter().any(|d| accepts(d, v)),
        Domain::Null => *v == Val::Null,
        Domain::Undefined => *v == Val::Undefined,
        Domain::Array(d, _) => matches!(v,Val::Arr(a) if a.iter().all(|v| accepts(d,v))),
        Domain::Object(fields) => matches!(v,Val::Obj(o) if fields.iter().all(|(k,d)|o.get(k).is_some_and(|v|accepts(d,v)))),
        Domain::Tuple(ds) => matches!(v,Val::Arr(a) if a.len()==ds.len() && a.iter().zip(ds).all(|(v,d)|accepts(d,v))),
    }
}

fn samples(d: Option<&Domain>, extra: &BTreeSet<Val>) -> Vec<Val> {
    let mut values = match d {
        None => vec![
            Val::num(0.),
            Val::num(1.),
            Val::num(-1.),
            Val::num(2.),
            Val::Bool(false),
            Val::Bool(true),
            Val::Str(String::new()),
            Val::Null,
            Val::Undefined,
            Val::Arr(vec![]),
            Val::Arr(vec![Val::num(1.)]),
        ],
        Some(d) => d.enumerate(64),
    };
    for v in extra.iter().take(128) {
        if d.is_none_or(|d| accepts(d, v)) {
            values.push(v.clone())
        }
        match v {
            Val::Num(n) if d.is_none_or(|d| accepts(d, v)) => values.extend([Val::num(n.0 - 1.), Val::num(n.0 + 1.)]),
            Val::Str(s) if d.is_none_or(|d| accepts(d, v)) => values.extend([Val::Str(format!("{s}a")), Val::Str(format!("a{s}"))]),
            _ => {}
        }
    }
    if values.is_empty() {
        values.push(Val::Undefined)
    }
    values
}

impl<'a> Run<'a, '_> {
    fn candidate(&mut self) {
        if let Some(point) = solve(&self.rows, self.dimensions) {
            let mut args = self.inputs.to_vec();
            for (v, q) in args.iter_mut().zip(point) {
                if matches!(v, Val::Num(_)) {
                    *v = Val::num(q.value());
                }
            }
            self.search.candidates.insert(args);
        }
    }

    fn fail(&mut self, target: usize, i: usize, site: Option<(FileId, Span)>, detail: String) {
        if self.outside_contract {
            return;
        }
        if self.symbolic {
            self.candidate();
            return;
        }
        let (file, span) = site.unwrap_or((self.db.routines[&target].file, self.db.clauses[i].span));
        self.search.failures.entry((file, span.start, i)).or_insert_with(|| {
            let args = self.inputs.iter().cloned().map(Value::Known).collect::<Vec<_>>();
            Failure { file, span, target, clause: i, inputs: inputs(&self.db.routines[&self.root], &args), detail }
        });
    }

    fn branch(&mut self, lhs: Linear, strict: bool) -> Option<bool> {
        if lhs.terms.is_empty() {
            return Some(lhs.offset.0 < 0 || (!strict && lhs.offset.0 == 0));
        }
        let opposite = Row { lhs: lhs.clone().scale(Q::ONE.neg())?, strict: !strict };
        let yes = Row { lhs, strict };
        let pick = if let Some(&v) = self.choices.get(self.step) {
            v
        } else {
            self.rows.push(yes.clone());
            let possible = solve(&self.rows, self.dimensions).is_some();
            self.rows.pop();
            if possible {
                self.rows.push(opposite.clone());
                if solve(&self.rows, self.dimensions).is_some() {
                    let mut alt = self.choices.clone();
                    alt.push(false);
                    self.search.todo.push(alt);
                }
                self.rows.pop();
            }
            self.choices.push(possible);
            possible
        };
        self.step += 1;
        self.rows.push(if pick { yes } else { opposite });
        Some(pick)
    }

    fn truth(&mut self, v: &Value) -> Option<bool> {
        if matches!(v, Value::Object(_)) {
            return Some(true);
        }
        if let Some(v) = v.known() {
            return Some(v.truthy());
        }
        self.compare(BinaryOperator::StrictInequality, v, &Value::number(0.))
    }

    fn compare(&mut self, op: BinaryOperator, x: &Value, y: &Value) -> Option<bool> {
        use BinaryOperator::*;
        if let (Value::Object(a), Value::Object(b)) = (x, y)
            && matches!(op, Equality | StrictEquality | Inequality | StrictInequality)
        {
            return Some(Rc::ptr_eq(a, b) == matches!(op, Equality | StrictEquality));
        }
        if let (Some(a), Some(b)) = (x.snapshot().known(), y.snapshot().known()) {
            if matches!(op, Equality | Inequality | StrictEquality | StrictInequality) {
                if matches!(a, Val::Obj(_) | Val::Arr(_)) && matches!(b, Val::Obj(_) | Val::Arr(_)) {
                    return None;
                }
                let eq = if let (Some(a), Some(b)) = (x.num(), y.num()) {
                    a == b
                } else if matches!(op, Equality | Inequality) && std::mem::discriminant(a) != std::mem::discriminant(b) {
                    if matches!(a, Val::Null | Val::Undefined) || matches!(b, Val::Null | Val::Undefined) {
                        matches!(a, Val::Null | Val::Undefined) && matches!(b, Val::Null | Val::Undefined)
                    } else {
                        coerce(a)? == coerce(b)?
                    }
                } else {
                    a == b
                };
                return Some(eq == matches!(op, Equality | StrictEquality));
            }
            if op == In {
                let k = x.key()?;
                return match b {
                    Val::Obj(o) => Some(
                        o.contains_key(&k)
                            || matches!(
                                k.as_str(),
                                "constructor"
                                    | "toString"
                                    | "valueOf"
                                    | "toLocaleString"
                                    | "hasOwnProperty"
                                    | "isPrototypeOf"
                                    | "propertyIsEnumerable"
                                    | "__proto__"
                                    | "__defineGetter__"
                                    | "__defineSetter__"
                                    | "__lookupGetter__"
                                    | "__lookupSetter__"
                            ),
                    ),
                    Val::Arr(a) => Some(k == "length" || k.parse::<usize>().is_ok_and(|i| i < a.len())),
                    _ => None,
                };
            }
            let ord = if let (Val::Str(a), Val::Str(b)) = (a, b) {
                Some(a.encode_utf16().cmp(b.encode_utf16()))
            } else {
                coerce(a)?.partial_cmp(&coerce(b)?)
            };
            return Some(ord.is_some_and(|o| match op {
                LessThan => o.is_lt(),
                LessEqualThan => o.is_le(),
                GreaterThan => o.is_gt(),
                GreaterEqualThan => o.is_ge(),
                _ => false,
            }));
        }
        let diff = x.linear()?.plus(&y.linear()?.scale(Q::ONE.neg())?)?;
        match op {
            LessThan | LessEqualThan => self.branch(diff, op == LessThan),
            GreaterThan | GreaterEqualThan => self.branch(diff.scale(Q::ONE.neg())?, op == GreaterThan),
            Equality | Inequality | StrictEquality | StrictInequality => {
                let eq = self.branch(diff.clone(), false)? && self.branch(diff.scale(Q::ONE.neg())?, false)?;
                Some(eq == matches!(op, Equality | StrictEquality))
            }
            _ => None,
        }
    }

    fn binary(&mut self, op: BinaryOperator, x: &Value, y: &Value) -> Option<Value> {
        use BinaryOperator::*;
        if matches!(
            op,
            Equality | Inequality | StrictEquality | StrictInequality | LessThan | LessEqualThan | GreaterThan | GreaterEqualThan | In
        ) {
            return self.compare(op, x, y).map(Value::boolean);
        }
        if let (Some(a), Some(b)) = (x.known(), y.known()) {
            if op == Addition && (matches!(a, Val::Str(_)) || matches!(b, Val::Str(_))) {
                let mut s = x.key()?;
                s.push_str(&y.key()?);
                return (s.len() <= 16384).then_some(Value::Known(Val::Str(s)));
            }
            let (a, b) = (coerce(a)?, coerce(b)?);
            return Some(Value::number(match op {
                Addition => a + b,
                Subtraction => a - b,
                Multiplication => a * b,
                Division => a / b,
                Remainder => a % b,
                Exponential => a.powf(b),
                _ => return None,
            }));
        }
        let (Some(a), Some(b)) = (x.linear(), y.linear()) else { return None };
        let l = match op {
            Addition => a.plus(&b)?,
            Subtraction => a.plus(&b.scale(Q::ONE.neg())?)?,
            Multiplication if a.terms.is_empty() => b.scale(a.offset)?,
            Multiplication if b.terms.is_empty() => a.scale(b.offset)?,
            Division if b.terms.is_empty() => a.scale(b.offset.inv()?)?,
            _ => return Some(Value::Unknown),
        };
        Some(Value::Symbol(l))
    }

    fn invoke(&mut self, id: usize, args: Vec<Value>, caller: Option<(&Frame, Span)>) -> Option<Value> {
        if self.depth >= 12 {
            return None;
        }
        let f = self.db.routines.get(&id)?;
        let mut frame = Frame { id, vars: Vars::new(), old: Vars::new(), spec: false, metrics: Vec::new() };
        for &(name, expr) in &f.constants {
            if let Some(v) = self.eval(&mut frame, expr) {
                frame.vars.insert(name.into(), v);
            }
        }
        if !f.fields.is_empty() && caller.is_none() {
            let mut fields = BTreeMap::new();
            for (name, e) in &f.fields {
                fields.insert(name.clone(), self.eval(&mut frame, e)?.known()?.clone());
            }
            frame.vars.insert("this".into(), Value::concrete(Val::Obj(fields)));
        }
        for (i, (name, _)) in f.params.iter().enumerate() {
            frame.vars.insert(name.clone(), args.get(i).cloned().unwrap_or(Value::Known(Val::Undefined)));
        }
        frame.old = frame.vars.iter().map(|(k, v)| (k.clone(), v.snapshot())).collect();
        let mut valid = true;
        for &i in &f.clauses {
            if self.db.clauses[i].tag == Tag::Requires && !self.holds(&mut frame, i)? {
                valid = false;
                if let Some((parent, span)) = caller {
                    self.fail(id, i, Some((self.db.routines[&parent.id].file, span)), format!("{}({})", f.name, inputs(f, &args)));
                }
            }
        }
        for &i in &f.clauses {
            if self.db.clauses[i].tag != Tag::Decreases {
                continue;
            }
            let v = self.clause(&mut frame, i)?;
            if let Some((parent, _)) = caller.filter(|(p, _)| p.id == id) {
                let before = &parent.metrics.iter().find(|(j, _)| *j == i)?.1;
                self.measure(&frame, i, before, &v)?;
                if self.symbolic || !self.compare(BinaryOperator::LessThan, &v, before)? {
                    return None;
                }
            }
            if valid && !self.compare(BinaryOperator::GreaterEqualThan, &v, &Value::number(0.))? {
                self.fail(id, i, None, format!("negative measure {}", v.show()));
            }
            frame.metrics.push((i, v));
        }
        if !valid && caller.is_none() {
            return None;
        }
        let outside = self.outside_contract;
        self.outside_contract |= !valid;
        self.depth += 1;
        let result = match &f.body {
            Body::Expr(expr) => self.eval(&mut frame, expr),
            Body::Block(stmts, end) => self.block(&mut frame, stmts, *end).and_then(|flow| match flow {
                Flow::Return(v) => Some(v),
                Flow::Next => Some(Value::Known(Val::Undefined)),
                _ => None,
            }),
        };
        self.depth -= 1;
        self.outside_contract = outside;
        if !valid {
            return result;
        }
        let result = result?;
        frame.vars.insert("$result".into(), result.clone());
        for &i in &f.clauses {
            if self.db.clauses[i].tag == Tag::Ensures && self.holds(&mut frame, i) == Some(false) {
                self.fail(id, i, None, format!("\\result = {}", result.show()));
            }
        }
        Some(result)
    }

    fn measure(&mut self, f: &Frame, i: usize, old: &Value, next: &Value) -> Option<()> {
        if !self.compare(BinaryOperator::GreaterEqualThan, next, &Value::number(0.))?
            || !self.compare(BinaryOperator::LessThan, next, old)?
        {
            self.fail(f.id, i, None, format!("measure {} -> {}", old.show(), next.show()));
        }
        Some(())
    }

    fn clause(&mut self, f: &mut Frame, i: usize) -> Option<Value> {
        let expr = self.db.clauses[i].expr?;
        let spec = std::mem::replace(&mut f.spec, true);
        let v = self.eval(f, expr);
        f.spec = spec;
        v
    }

    fn holds(&mut self, f: &mut Frame, i: usize) -> Option<bool> {
        let v = self.clause(f, i)?;
        self.truth(&v)
    }

    fn eval(&mut self, f: &mut Frame, expr: &Expression) -> Option<Value> {
        self.fuel = self.fuel.checked_sub(1)?;
        match expr.get_inner_expression() {
            Expression::Identifier(id) => match id.name.as_str() {
                "undefined" => Some(Value::Known(Val::Undefined)),
                "NaN" => Some(Value::number(f64::NAN)),
                "Infinity" => Some(Value::number(f64::INFINITY)),
                name => f.vars.get(name).cloned(),
            },
            Expression::ThisExpression(_) => f.vars.get("this").cloned(),
            Expression::BooleanLiteral(b) => Some(Value::boolean(b.value)),
            Expression::NumericLiteral(n) => Some(Value::number(n.value)),
            Expression::NullLiteral(_) => Some(Value::Known(Val::Null)),
            Expression::StringLiteral(s) => Some(Value::Known(Val::Str(s.value.as_str()?.into()))),
            Expression::BinaryExpression(b) => {
                let x = self.eval(f, &b.left)?;
                let y = self.eval(f, &b.right)?;
                self.binary(b.operator, &x, &y)
            }
            Expression::UnaryExpression(u) => {
                let x = self.eval(f, &u.argument)?;
                match u.operator {
                    UnaryOperator::LogicalNot => Some(Value::boolean(!self.truth(&x)?)),
                    UnaryOperator::UnaryNegation => self.binary(BinaryOperator::Subtraction, &Value::number(0.), &x),
                    UnaryOperator::UnaryPlus => {
                        if x.num().is_some() || matches!(x, Value::Symbol(_)) {
                            Some(x)
                        } else {
                            Some(Value::number(coerce(x.known()?)?))
                        }
                    }
                    UnaryOperator::Typeof => {
                        let kind = match &x {
                            Value::Known(Val::Num(_)) | Value::Symbol(_) => "number",
                            Value::Known(Val::Str(_)) => "string",
                            Value::Known(Val::Bool(_)) => "boolean",
                            Value::Known(Val::Undefined) => "undefined",
                            Value::Known(_) | Value::Object(_) => "object",
                            _ => return None,
                        };
                        Some(Value::Known(Val::Str(kind.into())))
                    }
                    _ => None,
                }
            }
            Expression::LogicalExpression(l) => {
                let x = self.eval(f, &l.left)?;
                let right = match l.operator {
                    LogicalOperator::And => self.truth(&x)?,
                    LogicalOperator::Or => !self.truth(&x)?,
                    LogicalOperator::Coalesce => matches!(x, Value::Known(Val::Null | Val::Undefined)),
                };
                if right { self.eval(f, &l.right) } else { Some(x) }
            }
            Expression::ConditionalExpression(c) => {
                let test = self.eval(f, &c.test)?;
                let branch = if self.truth(&test)? { &c.consequent } else { &c.alternate };
                self.eval(f, branch)
            }
            Expression::StaticMemberExpression(m) => self.eval(f, &m.object)?.read(m.property.name.as_str()),
            Expression::ComputedMemberExpression(m) => {
                let obj = self.eval(f, &m.object)?;
                obj.read(&self.eval(f, &m.expression)?.key()?)
            }
            Expression::ArrayExpression(a) => {
                let mut vals = Vec::new();
                for e in &a.elements {
                    vals.push(self.eval(f, e.as_expression()?)?.known()?.clone())
                }
                Some(Value::concrete(Val::Arr(vals)))
            }
            Expression::ObjectExpression(o) => {
                let mut vals = BTreeMap::new();
                for p in &o.properties {
                    let ObjectPropertyKind::ObjectProperty(p) = p else { return None };
                    vals.insert(p.key.static_name()?.as_str()?.to_owned(), self.eval(f, &p.value)?.known()?.clone());
                }
                Some(Value::concrete(Val::Obj(vals)))
            }
            Expression::CallExpression(c) => self.call(f, c),
            Expression::AssignmentExpression(a) => {
                let place = self.place(f, &a.left)?;
                let old = f.vars.get(&place.0).cloned();
                let mut v = self.eval(f, &a.right)?;
                if a.operator != AssignmentOperator::Assign {
                    let mut x = old?;
                    for key in &place.1 {
                        x = x.read(key)?
                    }
                    v = self.binary(a.operator.to_binary_operator()?, &x, &v)?;
                }
                assign(f, place, v.clone())?;
                Some(v)
            }
            Expression::UpdateExpression(u) => {
                let place = match &u.argument {
                    SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => (id.name.to_string(), vec![]),
                    SimpleAssignmentTarget::StaticMemberExpression(m) => self.member(f, &m.object, m.property.name.to_string())?,
                    SimpleAssignmentTarget::ComputedMemberExpression(m) => {
                        let k = self.eval(f, &m.expression)?.key()?;
                        self.member(f, &m.object, k)?
                    }
                    _ => return None,
                };
                let mut x = f.vars.get(&place.0)?.clone();
                for k in &place.1 {
                    x = x.read(k)?
                }
                if x.known().is_some() && x.num().is_none() {
                    return None;
                }
                let delta = if u.operator == UpdateOperator::Increment { 1. } else { -1. };
                let y = self.binary(BinaryOperator::Addition, &x, &Value::number(delta))?;
                assign(f, place, y.clone())?;
                Some(if u.prefix { y } else { x })
            }
            _ => None,
        }
    }

    fn place(&mut self, f: &mut Frame, a: &AssignmentTarget) -> Option<(String, Vec<String>)> {
        match a {
            AssignmentTarget::AssignmentTargetIdentifier(id) => Some((id.name.to_string(), vec![])),
            AssignmentTarget::StaticMemberExpression(m) => self.member(f, &m.object, m.property.name.to_string()),
            AssignmentTarget::ComputedMemberExpression(m) => {
                let key = self.eval(f, &m.expression)?.key()?;
                self.member(f, &m.object, key)
            }
            _ => None,
        }
    }

    fn member(&mut self, f: &mut Frame, obj: &Expression, key: String) -> Option<(String, Vec<String>)> {
        let mut place = match obj.get_inner_expression() {
            Expression::Identifier(id) => (id.name.to_string(), vec![]),
            Expression::ThisExpression(_) => ("this".into(), vec![]),
            Expression::StaticMemberExpression(m) => self.member(f, &m.object, m.property.name.to_string())?,
            Expression::ComputedMemberExpression(m) => {
                let k = self.eval(f, &m.expression)?.key()?;
                self.member(f, &m.object, k)?
            }
            _ => return None,
        };
        place.1.push(key);
        Some(place)
    }

    fn call(&mut self, f: &mut Frame, c: &CallExpression) -> Option<Value> {
        let args = c.arguments.iter().map(|a| a.as_expression()).collect::<Option<Vec<_>>>()?;
        let callee = c.callee.get_inner_expression();
        if f.spec
            && let Expression::Identifier(id) = callee
        {
            match (id.name.as_str(), args.as_slice()) {
                ("$old", [expr]) => {
                    let current = std::mem::replace(&mut f.vars, f.old.clone());
                    let v = self.eval(f, expr);
                    f.vars = current;
                    return v;
                }
                ("forall" | "exists", [Expression::Identifier(index), lo, hi, pred]) => {
                    let lo = self.eval(f, lo)?.num()?;
                    let hi = self.eval(f, hi)?.num()?;
                    if lo.fract() != 0. || hi.fract() != 0. || hi - lo > 1024. || hi.abs() > 9e15 || lo.abs() > 9e15 {
                        return None;
                    }
                    let all = id.name == "forall";
                    let mut result = Some(all);
                    let name = index.name.to_string();
                    let prev = f.vars.get(&name).cloned();
                    let entry = f.old.get(&name).cloned();
                    for i in lo as i64..hi as i64 {
                        f.vars.insert(name.clone(), Value::number(i as f64));
                        f.old.insert(name.clone(), Value::number(i as f64));
                        let b = self.eval(f, pred).and_then(|v| self.truth(&v));
                        if b != Some(all) {
                            result = b;
                            break;
                        }
                    }
                    if let Some(v) = entry {
                        f.old.insert(name.clone(), v);
                    } else {
                        f.old.remove(&name);
                    }
                    if let Some(v) = prev {
                        f.vars.insert(name, v);
                    } else {
                        f.vars.remove(&name);
                    }
                    return result.map(Value::boolean);
                }
                _ => {}
            }
        }
        let args = args.into_iter().map(|e| self.eval(f, e)).collect::<Option<Vec<_>>>()?;
        if !f.spec
            && let Some(&(target, span)) = self.db.routines[&f.id].calls.get(&c.span.start)
        {
            return self.invoke(target, args, Some((f, span)));
        }
        let Expression::StaticMemberExpression(m) = callee else { return None };
        let method = m.property.name.as_str();
        if matches!(&m.object,Expression::Identifier(id) if id.name=="Math" && !f.vars.contains_key("Math")) {
            return self.math(method, &args);
        }
        let obj = self.eval(f, &m.object)?;
        match (obj.snapshot().known()?, method, args.as_slice()) {
            (Val::Str(s), op, [Value::Known(Val::Str(sub))]) => Some(Value::boolean(match op {
                "startsWith" => s.starts_with(sub),
                "endsWith" => s.ends_with(sub),
                "includes" => s.contains(sub),
                _ => return None,
            })),
            (Val::Arr(a), "includes", [v]) => Some(Value::boolean(a.contains(v.known()?))),
            _ => None,
        }
    }

    fn math(&mut self, name: &str, args: &[Value]) -> Option<Value> {
        let x = args.first()?;
        if args.iter().any(|v| !matches!(v, Value::Known(Val::Num(_)) | Value::Symbol(_))) {
            return None;
        }
        match name {
            "min" | "max" => {
                let mut best = x;
                for v in &args[1..] {
                    if v.num().is_some_and(f64::is_nan) || best.num().is_some_and(f64::is_nan) {
                        return Some(Value::number(f64::NAN));
                    }
                    let op = if name == "min" { BinaryOperator::LessThan } else { BinaryOperator::GreaterThan };
                    if self.compare(op, v, best)? {
                        best = v
                    }
                }
                Some(best.clone())
            }
            "abs" => {
                if self.compare(BinaryOperator::LessThan, x, &Value::number(0.))? {
                    self.binary(BinaryOperator::Subtraction, &Value::number(0.), x)
                } else {
                    Some(x.clone())
                }
            }
            "floor" => Some(Value::number(x.num()?.floor())),
            "ceil" => Some(Value::number(x.num()?.ceil())),
            "trunc" => Some(Value::number(x.num()?.trunc())),
            _ => None,
        }
    }

    fn block(&mut self, f: &mut Frame, stmts: &[Statement], end: u32) -> Option<Flow> {
        for stmt in stmts {
            let flow = self.statement(f, stmt)?;
            if !matches!(flow, Flow::Next) {
                return Some(flow);
            }
        }
        self.assertions(f, end)?;
        Some(Flow::Next)
    }

    fn assertions(&mut self, f: &mut Frame, pos: u32) -> Option<()> {
        if let Some(sites) = self.db.routines[&f.id].sites.get(&pos) {
            for &i in sites {
                if self.db.clauses[i].tag == Tag::Assert && !self.holds(f, i)? {
                    self.fail(f.id, i, None, "assertion is false".into());
                }
            }
        }
        Some(())
    }

    fn declare(&mut self, f: &mut Frame, d: &VariableDeclaration) -> Option<()> {
        for v in &d.declarations {
            let BindingPattern::BindingIdentifier(name) = &v.id else { return None };
            let value = match &v.init {
                Some(Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)) => Value::Unknown,
                Some(e) => self.eval(f, e)?,
                None => Value::Known(Val::Undefined),
            };
            f.vars.insert(name.name.to_string(), value);
        }
        Some(())
    }

    fn statement(&mut self, f: &mut Frame, s: &Statement) -> Option<Flow> {
        self.fuel = self.fuel.checked_sub(1)?;
        self.assertions(f, s.span().start)?;
        match s {
            Statement::BlockStatement(b) => {
                let saved = f.vars.clone();
                let result = self.block(f, &b.body, b.span.end - 1);
                for s in &b.body {
                    if let Statement::VariableDeclaration(d) = s
                        && d.kind != VariableDeclarationKind::Var
                    {
                        for v in &d.declarations {
                            if let BindingPattern::BindingIdentifier(id) = &v.id {
                                let name = id.name.as_str();
                                if let Some(old) = saved.get(name) {
                                    f.vars.insert(name.into(), old.clone());
                                } else {
                                    f.vars.remove(name);
                                }
                            }
                        }
                    }
                }
                return result;
            }
            Statement::VariableDeclaration(d) => self.declare(f, d)?,
            Statement::ExpressionStatement(e) => {
                self.eval(f, &e.expression)?;
            }
            Statement::ReturnStatement(r) => {
                return Some(Flow::Return(match &r.argument {
                    Some(e) => self.eval(f, e)?,
                    None => Value::Known(Val::Undefined),
                }));
            }
            Statement::IfStatement(b) => {
                let test = self.eval(f, &b.test)?;
                if self.truth(&test)? {
                    return self.statement(f, &b.consequent);
                }
                if let Some(alt) = &b.alternate {
                    return self.statement(f, alt);
                }
            }
            Statement::SwitchStatement(sw) => {
                let disc = self.eval(f, &sw.discriminant)?;
                let mut start = None;
                for (i, c) in sw.cases.iter().enumerate() {
                    if let Some(test) = &c.test {
                        let test = self.eval(f, test)?;
                        if self.compare(BinaryOperator::StrictEquality, &disc, &test)? {
                            start = Some(i);
                            break;
                        }
                    } else {
                        start = Some(i)
                    }
                }
                for case in &sw.cases[start.unwrap_or(sw.cases.len())..] {
                    match self.block(f, &case.consequent, case.span.end)? {
                        Flow::Next => {}
                        Flow::Break => break,
                        other => return Some(other),
                    }
                }
            }
            Statement::BreakStatement(b) if b.label.is_none() => return Some(Flow::Break),
            Statement::ContinueStatement(c) if c.label.is_none() => return Some(Flow::Continue),
            Statement::ForStatement(l) => {
                if let Some(init) = &l.init {
                    if let ForStatementInit::VariableDeclaration(d) = init {
                        self.declare(f, d)?;
                    } else {
                        self.eval(f, init.as_expression()?)?;
                    }
                }
                return self.loop_body(f, l.span, l.test.as_ref(), l.update.as_ref(), &l.body);
            }
            Statement::WhileStatement(l) => return self.loop_body(f, l.span, Some(&l.test), None, &l.body),
            Statement::ExportDeclaration(e) => {
                if let Declaration::VariableDeclaration(d) = &e.declaration {
                    self.declare(f, d)?
                }
            }
            Statement::ExportDefaultDeclaration(e) => {
                if let Some(expr) = e.declaration.as_expression() {
                    self.eval(f, expr)?;
                }
            }
            Statement::EmptyStatement(_)
            | Statement::FunctionDeclaration(_)
            | Statement::ClassDeclaration(_)
            | Statement::ImportDeclaration(_)
            | Statement::TSTypeAliasDeclaration(_)
            | Statement::TSInterfaceDeclaration(_)
            | Statement::ExportNamedDeclaration(_) => {}
            _ => return None,
        }
        Some(Flow::Next)
    }

    fn loop_body(
        &mut self,
        f: &mut Frame,
        span: oxc_span::Span,
        test: Option<&Expression>,
        update: Option<&Expression>,
        body: &Statement,
    ) -> Option<Flow> {
        let routine = &self.db.routines[&f.id];
        let sites = routine.sites.get(&span.start).map(Vec::as_slice).unwrap_or_default();
        let invariants = || sites.iter().copied().filter(|&i| self.db.clauses[i].tag == Tag::LoopInvariant);
        let metrics = || sites.iter().copied().filter(|&i| self.db.clauses[i].tag == Tag::Decreases);
        for i in invariants() {
            if !self.holds(f, i)? {
                self.fail(f.id, i, None, "false on loop entry".into());
            }
        }
        for i in metrics() {
            let v = self.clause(f, i)?;
            if !self.compare(BinaryOperator::GreaterEqualThan, &v, &Value::number(0.))? {
                self.fail(f.id, i, None, format!("negative measure {}", v.show()));
            }
        }
        // Check an arbitrary loop head satisfying the invariant, then take either the step or the exit.
        if self.symbolic {
            for (pos, name) in &routine.writes {
                if (span.start..span.end).contains(pos)
                    && let Some(v) = f.vars.get_mut(name)
                {
                    *v = Value::Symbol(Linear::var(self.dimensions));
                    self.dimensions += 1;
                }
            }
            for i in invariants() {
                if !self.holds(f, i)? {
                    return None;
                }
            }
        }
        loop {
            if let Some(t) = test {
                let guard = self.eval(f, t)?;
                if !self.truth(&guard)? {
                    return Some(Flow::Next);
                }
            }
            let mut before = Vec::new();
            for i in metrics() {
                let v = self.clause(f, i)?;
                if !self.compare(BinaryOperator::GreaterEqualThan, &v, &Value::number(0.))? {
                    self.fail(f.id, i, None, format!("negative measure {}", v.show()));
                }
                before.push((i, v));
            }
            match self.statement(f, body)? {
                Flow::Break => return Some(Flow::Next),
                ret @ Flow::Return(_) => return Some(ret),
                _ => {}
            }
            if let Some(u) = update {
                self.eval(f, u)?;
            }
            for i in invariants() {
                if !self.holds(f, i)? {
                    self.fail(f.id, i, None, "false after loop step".into());
                }
            }
            for (i, old) in before {
                let v = self.clause(f, i)?;
                self.measure(f, i, &old, &v)?;
            }
            if self.symbolic {
                return None;
            }
        }
    }
}

fn coerce(v: &Val) -> Option<f64> {
    match v {
        Val::Num(n) => Some(n.0),
        Val::Bool(b) => Some(u8::from(*b) as f64),
        Val::Null => Some(0.),
        Val::Undefined => Some(f64::NAN),
        Val::Str(s) if s.trim().is_empty() => Some(0.),
        Val::Str(s) => s.trim().parse().ok(),
        _ => None,
    }
}

fn assign(f: &mut Frame, (name, keys): (String, Vec<String>), v: Value) -> Option<()> {
    if keys.is_empty() {
        f.vars.insert(name, v);
        return Some(());
    }
    let Value::Object(target) = f.vars.get(&name)? else { return None };
    let mut target = target.borrow_mut();
    let mut slot = &mut *target;
    for k in keys {
        slot = match slot {
            Val::Obj(o) => o.entry(k).or_insert(Val::Undefined),
            Val::Arr(a) => a.get_mut(k.parse::<usize>().ok()?)?,
            _ => return None,
        };
    }
    *slot = v.known()?.clone();
    Some(())
}
