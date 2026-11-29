//! Building CNF formulas on top of oxisat's [`Cnf`], and writing them as DIMACS.
//!
//! oxisat already has the formula type ([`Cnf`]: `num_vars` and a list of
//! clauses of [`Lit`]), the parser ([`oxisat::dimacs::parse_str`]) and the model
//! checker ([`oxisat::check_model`]). What it lacks for writing encodings is a
//! way to hand out fresh variables and collect clauses, and a DIMACS writer.
//! [`CnfExt`] adds the former to [`Cnf`] itself, so no second formula type is
//! needed; [`to_dimacs_string`] and [`write_dimacs`] add the latter.
//!
//! Variables are 0-based ([`Var`]`(0)` is DIMACS variable 1), as in oxisat.

use oxisat::{Cnf, Lit, Var};
use std::fmt::Write as _;
use std::io;
use std::path::Path;

/// An empty CNF (the constant *true*) whose variables `0..n` are already reserved.
///
/// Encoders usually reserve their *decision variables* first, so that their
/// numbering is a simple formula, and let auxiliary variables come after them.
pub fn cnf_with_vars(n: usize) -> Cnf {
    Cnf {
        num_vars: n,
        clauses: Vec::new(),
    }
}

/// Variable allocation and clause collection on oxisat's [`Cnf`].
pub trait CnfExt {
    /// Hand out a fresh variable (the next index).
    fn new_var(&mut self) -> Var;

    /// Hand out `n` fresh variables.
    fn new_vars(&mut self, n: usize) -> Vec<Var> {
        (0..n).map(|_| self.new_var()).collect()
    }

    /// Append a clause; `num_vars` grows if the clause mentions a larger variable.
    fn add_clause(&mut self, clause: impl AsRef<[Lit]>);

    /// Force a literal to be true: the unit clause `[l]`.
    fn add_unit(&mut self, l: Lit) {
        self.add_clause([l]);
    }

    /// `a → b`, i.e. the clause `¬a ∨ b`.
    fn add_implies(&mut self, a: Lit, b: Lit) {
        self.add_clause([!a, b]);
    }

    /// Total number of literal occurrences, a rough measure of formula size.
    fn num_literals(&self) -> usize;
}

impl CnfExt for Cnf {
    fn new_var(&mut self) -> Var {
        let v = Var(self.num_vars as u32);
        self.num_vars += 1;
        v
    }

    fn add_clause(&mut self, clause: impl AsRef<[Lit]>) {
        let clause = clause.as_ref();
        if let Some(max) = clause.iter().map(|l| l.var().index() + 1).max() {
            self.num_vars = self.num_vars.max(max);
        }
        self.clauses.push(clause.to_vec());
    }

    fn num_literals(&self) -> usize {
        self.clauses.iter().map(Vec::len).sum()
    }
}

/// The positive literal of DIMACS variable `d` (1-based), for hand-written examples.
pub fn dimacs_lit(d: i32) -> Lit {
    Lit::from_dimacs(d).expect("0 is not a DIMACS literal")
}

/// A CNF from DIMACS-numbered clauses, for hand-written examples and tests.
pub fn cnf_from_dimacs(num_vars: usize, clauses: &[&[i32]]) -> Cnf {
    let mut cnf = cnf_with_vars(num_vars);
    for c in clauses {
        cnf.add_clause(c.iter().map(|&d| dimacs_lit(d)).collect::<Vec<_>>());
    }
    cnf
}

/// Render `cnf` in DIMACS: a `p cnf V C` header, then one clause per line ending in `0`.
pub fn to_dimacs_string(cnf: &Cnf) -> String {
    let mut out = format!("p cnf {} {}\n", cnf.num_vars, cnf.clauses.len());
    for clause in &cnf.clauses {
        for l in clause {
            write!(out, "{} ", l.to_dimacs()).unwrap();
        }
        out.push_str("0\n");
    }
    out
}

/// Write `cnf` to `path` in DIMACS format (see [`to_dimacs_string`]).
pub fn write_dimacs(cnf: &Cnf, path: impl AsRef<Path>) -> io::Result<()> {
    std::fs::write(path, to_dimacs_string(cnf))
}

/// `x3` or `¬x3` (1-based, as in DIMACS).
pub fn lit_name(l: Lit) -> String {
    if l.sign() {
        format!("¬x{}", l.var().index() + 1)
    } else {
        format!("x{}", l.var().index() + 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use oxisat::dimacs::parse_str;

    #[test]
    fn dimacs_round_trip_through_oxisat() {
        let f = cnf_from_dimacs(3, &[&[1, -2], &[2, 3], &[-1]]);
        let text = to_dimacs_string(&f);
        assert_eq!(text, "p cnf 3 3\n1 -2 0\n2 3 0\n-1 0\n");
        assert_eq!(parse_str(&text).unwrap(), f);
        let path = std::env::temp_dir().join(format!("encode-test-{}.cnf", std::process::id()));
        write_dimacs(&f, &path).unwrap();
        let back = parse_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(back, f);
    }

    #[test]
    fn builder_tracks_variables() {
        let mut f = cnf_with_vars(2);
        let x = f.new_var();
        assert_eq!(x, Var(2));
        f.add_clause([dimacs_lit(1), dimacs_lit(-5)]);
        assert_eq!(f.num_vars, 5);
        assert_eq!(f.num_literals(), 2);
        assert_eq!(lit_name(dimacs_lit(-5)), "¬x5");
    }
}
