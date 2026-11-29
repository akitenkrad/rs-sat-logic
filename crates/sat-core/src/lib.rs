//! Shared helpers for every step: DIMACS parsing and model checking.
//!
//! Literals are DIMACS integers here (`3`, `-7`). Each solver converts them
//! to its own internal encoding.

use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::Path;

/// A formula in conjunctive normal form: a conjunction of clauses, each a
/// disjunction of DIMACS literals. Variables are numbered `1..=num_vars`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Cnf {
    pub num_vars: usize,
    pub clauses: Vec<Vec<i32>>,
}

impl Cnf {
    /// An empty CNF (the constant *true*) over `num_vars` variables.
    pub fn new(num_vars: usize) -> Cnf {
        Cnf {
            num_vars,
            clauses: Vec::new(),
        }
    }

    /// Allocate a fresh variable and return it as a positive literal.
    pub fn new_var(&mut self) -> i32 {
        self.num_vars += 1;
        self.num_vars as i32
    }

    /// Append a clause; `num_vars` grows if the clause mentions a larger variable.
    pub fn add_clause(&mut self, clause: impl Into<Vec<i32>>) {
        let clause = clause.into();
        for &lit in &clause {
            assert!(lit != 0, "0 is not a literal");
            self.num_vars = self.num_vars.max(lit.unsigned_abs() as usize);
        }
        self.clauses.push(clause);
    }

    /// Total number of literal occurrences, a rough measure of formula size.
    pub fn num_literals(&self) -> usize {
        self.clauses.iter().map(Vec::len).sum()
    }
}

/// The value of literal `lit` under `model` (`model[v]` is variable `v + 1`).
pub fn lit_value(model: &[bool], lit: i32) -> bool {
    let v = model[lit.unsigned_abs() as usize - 1];
    if lit > 0 { v } else { !v }
}

/// Render `cnf` in DIMACS: a `p cnf V C` header, then one clause per line ending in `0`.
pub fn to_dimacs_string(cnf: &Cnf) -> String {
    let mut out = format!("p cnf {} {}\n", cnf.num_vars, cnf.clauses.len());
    for clause in &cnf.clauses {
        for lit in clause {
            write!(out, "{lit} ").unwrap();
        }
        out.push_str("0\n");
    }
    out
}

/// Write `cnf` to `path` in DIMACS format (see [`to_dimacs_string`]).
pub fn write_dimacs(cnf: &Cnf, path: impl AsRef<Path>) -> io::Result<()> {
    fs::write(path, to_dimacs_string(cnf))
}

/// Read a DIMACS CNF file. Comment lines start with `c`; the header is `p cnf V C`.
pub fn parse_dimacs(path: &str) -> Cnf {
    let text = fs::read_to_string(path).unwrap_or_else(|e| panic!("cannot read {path}: {e}"));
    let mut num_vars = 0;
    let mut clauses = Vec::new();
    let mut current = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if line.starts_with('p') {
            num_vars = line.split_whitespace().nth(2).unwrap().parse().unwrap();
            continue;
        }
        for tok in line.split_whitespace() {
            let lit: i32 = tok.parse().unwrap();
            if lit == 0 {
                clauses.push(std::mem::take(&mut current));
            } else {
                num_vars = num_vars.max(lit.unsigned_abs() as usize);
                current.push(lit);
            }
        }
    }
    Cnf { num_vars, clauses }
}

/// `model[v]` is the value of DIMACS variable `v + 1`. True if every clause has a true literal.
pub fn check_model(cnf: &Cnf, model: &[bool]) -> bool {
    cnf.clauses.iter().all(|c| c.iter().any(|&l| lit_value(model, l)))
}

/// Decide satisfiability by trying all `2^num_vars` assignments in order.
///
/// This is the definition of satisfiability turned into code, so it serves as
/// an independent reference for small formulas (at most about 25 variables).
pub fn brute_force_sat(cnf: &Cnf) -> Option<Vec<bool>> {
    all_assignments(cnf.num_vars).find(|m| check_model(cnf, m))
}

/// Count the models of `cnf` by trying all `2^num_vars` assignments.
pub fn brute_force_count(cnf: &Cnf) -> u64 {
    all_assignments(cnf.num_vars).filter(|m| check_model(cnf, m)).count() as u64
}

/// Every assignment of `n` variables, in binary counting order
/// (variable 1 is the least significant bit).
pub fn all_assignments(n: usize) -> impl Iterator<Item = Vec<bool>> {
    assert!(n < 64, "too many variables to enumerate");
    (0..1u64 << n).map(move |bits| (0..n).map(|v| bits >> v & 1 == 1).collect())
}

/// Result of [`count_models`]: the number of models and the size of the search tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModelCount {
    /// Number of total assignments that satisfy every clause.
    pub models: u128,
    /// Number of branching decisions made by the counter.
    pub decisions: u64,
}

/// Count all models of `cnf` with a DPLL-style search (#SAT).
///
/// Unit propagation fixes forced literals; when every clause is satisfied with
/// `f` variables still free, those free variables contribute `2^f` models at
/// once. The decision count measures the search tree and, unlike running time,
/// does not depend on the machine. Branching always picks the smallest free
/// variable, so the count is deterministic.
pub fn count_models(cnf: &Cnf) -> ModelCount {
    let mut assign = vec![0i8; cnf.num_vars];
    let mut decisions = 0;
    let models = count_rec(cnf, &mut assign, &mut decisions);
    ModelCount { models, decisions }
}

fn count_rec(cnf: &Cnf, assign: &mut [i8], decisions: &mut u64) -> u128 {
    let saved = assign.to_vec();
    if !propagate(cnf, assign) {
        assign.copy_from_slice(&saved);
        return 0;
    }
    let result = match branch_variable(cnf, assign) {
        None => {
            let free = assign.iter().filter(|&&a| a == 0).count();
            1u128 << free
        }
        Some(v) => {
            let mut total = 0;
            for value in [1, -1] {
                *decisions += 1;
                let before = assign.to_vec();
                assign[v] = value;
                total += count_rec(cnf, assign, decisions);
                assign.copy_from_slice(&before);
            }
            total
        }
    };
    assign.copy_from_slice(&saved);
    result
}

/// Apply unit propagation to a fixpoint. Returns `false` on a falsified clause.
fn propagate(cnf: &Cnf, assign: &mut [i8]) -> bool {
    loop {
        let mut changed = false;
        for clause in &cnf.clauses {
            let (mut satisfied, mut free, mut last) = (false, 0, 0);
            for &l in clause {
                match assign[l.unsigned_abs() as usize - 1] {
                    0 => {
                        free += 1;
                        last = l;
                    }
                    a if (a > 0) == (l > 0) => {
                        satisfied = true;
                        break;
                    }
                    _ => {}
                }
            }
            if satisfied {
                continue;
            }
            match free {
                0 => return false,
                1 => {
                    assign[last.unsigned_abs() as usize - 1] = if last > 0 { 1 } else { -1 };
                    changed = true;
                }
                _ => {}
            }
        }
        if !changed {
            return true;
        }
    }
}

/// The smallest free variable occurring in a not-yet-satisfied clause, if any.
fn branch_variable(cnf: &Cnf, assign: &[i8]) -> Option<usize> {
    let mut best: Option<usize> = None;
    for clause in &cnf.clauses {
        let satisfied = clause.iter().any(|&l| {
            let a = assign[l.unsigned_abs() as usize - 1];
            a != 0 && (a > 0) == (l > 0)
        });
        if satisfied {
            continue;
        }
        for &l in clause {
            let v = l.unsigned_abs() as usize - 1;
            if assign[v] == 0 && best.is_none_or(|b| v < b) {
                best = Some(v);
            }
        }
    }
    best
}

/// Print the result in the SAT-competition style and verify a model if there is one.
pub fn report(cnf: &Cnf, model: Option<Vec<bool>>, secs: f64, stats: &[(&str, u64)]) {
    for (name, value) in stats {
        println!("c {name}: {value}");
    }
    println!("c time: {secs:.3} s");
    match model {
        Some(m) => {
            let ok = check_model(cnf, &m);
            println!("c model check: {}", if ok { "OK" } else { "FAILED" });
            println!("s SATISFIABLE");
        }
        None => println!("s UNSATISFIABLE"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cnf(num_vars: usize, clauses: &[&[i32]]) -> Cnf {
        Cnf {
            num_vars,
            clauses: clauses.iter().map(|c| c.to_vec()).collect(),
        }
    }

    #[test]
    fn dimacs_round_trip() {
        let f = cnf(3, &[&[1, -2], &[2, 3], &[-1]]);
        assert_eq!(to_dimacs_string(&f), "p cnf 3 3\n1 -2 0\n2 3 0\n-1 0\n");
        let path = std::env::temp_dir().join(format!("sat-core-test-{}.cnf", std::process::id()));
        write_dimacs(&f, &path).unwrap();
        let back = parse_dimacs(path.to_str().unwrap());
        std::fs::remove_file(&path).unwrap();
        assert_eq!(back, f);
    }

    #[test]
    fn builder_tracks_variables() {
        let mut f = Cnf::new(2);
        let x = f.new_var();
        assert_eq!(x, 3);
        f.add_clause([1, -5]);
        assert_eq!(f.num_vars, 5);
        assert_eq!(f.num_literals(), 2);
    }

    #[test]
    fn counter_agrees_with_brute_force() {
        let examples = [
            cnf(3, &[&[1, 2], &[-1, 3]]),
            cnf(4, &[&[1, 2, 3, 4]]),
            cnf(2, &[&[1], &[-1]]),
            cnf(5, &[&[1, -2], &[2, -3], &[3, -1], &[4, 5], &[-4, -5]]),
            cnf(3, &[]),
        ];
        for f in &examples {
            assert_eq!(count_models(f).models, brute_force_count(f) as u128);
            assert_eq!(brute_force_sat(f).is_some(), brute_force_count(f) > 0);
        }
    }
}
