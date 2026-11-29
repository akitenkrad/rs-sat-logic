//! Cardinality constraints over a list of literals.
//!
//! "At most one of `x1 … xm` is true" has two classic encodings:
//!
//! - **pairwise**: `¬xi ∨ ¬xj` for every pair — no new variables, `m(m-1)/2`
//!   clauses;
//! - **sequential counter** (Sinz 2005): auxiliary `s1 … s(m-1)` where `si`
//!   means "some of `x1 … xi` is true" — `m - 1` new variables and `3m - 4`
//!   clauses.
//!
//! Both are correct in the same sense: an assignment of the `xi` extends to a
//! model of the clauses iff at most one `xi` is true.

use sat_core::Cnf;

/// Which at-most-one encoding to use.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AmoEncoding {
    Pairwise,
    Sequential,
}

/// At least one of `lits` is true: a single clause.
pub fn at_least_one(cnf: &mut Cnf, lits: &[i32]) {
    cnf.add_clause(lits.to_vec());
}

/// At most one of `lits` is true.
pub fn at_most_one(cnf: &mut Cnf, lits: &[i32], encoding: AmoEncoding) {
    match encoding {
        AmoEncoding::Pairwise => amo_pairwise(cnf, lits),
        AmoEncoding::Sequential => amo_sequential(cnf, lits),
    }
}

/// Exactly one of `lits` is true: at-least-one plus at-most-one.
pub fn exactly_one(cnf: &mut Cnf, lits: &[i32], encoding: AmoEncoding) {
    at_least_one(cnf, lits);
    at_most_one(cnf, lits, encoding);
}

/// `¬xi ∨ ¬xj` for all `i < j`: no two can be true together.
pub fn amo_pairwise(cnf: &mut Cnf, lits: &[i32]) {
    for (i, &x) in lits.iter().enumerate() {
        for &y in &lits[i + 1..] {
            cnf.add_clause([-x, -y]);
        }
    }
}

/// Sinz's sequential counter. With `si` ≈ "one of `x1..xi` is true":
///
/// - `xi → si` (a true `xi` is counted),
/// - `s(i-1) → si` (once counted, stays counted),
/// - `xi → ¬s(i-1)` (a second true literal is forbidden).
pub fn amo_sequential(cnf: &mut Cnf, lits: &[i32]) {
    let m = lits.len();
    if m <= 1 {
        return;
    }
    let s: Vec<i32> = (0..m - 1).map(|_| cnf.new_var()).collect();
    cnf.add_clause([-lits[0], s[0]]);
    for i in 1..m - 1 {
        cnf.add_clause([-lits[i], s[i]]);
        cnf.add_clause([-s[i - 1], s[i]]);
        cnf.add_clause([-lits[i], -s[i - 1]]);
    }
    cnf.add_clause([-lits[m - 1], -s[m - 2]]);
}

#[cfg(test)]
mod tests {
    use super::*;
    use sat_core::{all_assignments, brute_force_sat};

    /// For every assignment of the `m` base variables, the clauses (with those
    /// values fixed by unit clauses) are satisfiable iff the cardinality holds.
    fn check(m: usize, encoding: AmoEncoding, exactly: bool) {
        let lits: Vec<i32> = (1..=m as i32).collect();
        let mut base = Cnf::new(m);
        if exactly {
            exactly_one(&mut base, &lits, encoding);
        } else {
            at_most_one(&mut base, &lits, encoding);
        }
        for values in all_assignments(m) {
            let mut fixed = base.clone();
            for (i, &v) in values.iter().enumerate() {
                fixed.add_clause([if v { i as i32 + 1 } else { -(i as i32 + 1) }]);
            }
            let ones = values.iter().filter(|&&v| v).count();
            let expected = if exactly { ones == 1 } else { ones <= 1 };
            assert_eq!(brute_force_sat(&fixed).is_some(), expected, "{encoding:?} {values:?}");
        }
    }

    #[test]
    fn encodings_are_correct() {
        for m in 0..=6 {
            for encoding in [AmoEncoding::Pairwise, AmoEncoding::Sequential] {
                check(m, encoding, false);
                if m > 0 {
                    check(m, encoding, true);
                }
            }
        }
    }

    #[test]
    fn sizes_match_the_formulas() {
        for m in 2..=50usize {
            let lits: Vec<i32> = (1..=m as i32).collect();
            let mut pw = Cnf::new(m);
            amo_pairwise(&mut pw, &lits);
            assert_eq!(pw.clauses.len(), m * (m - 1) / 2);
            let mut seq = Cnf::new(m);
            amo_sequential(&mut seq, &lits);
            assert_eq!(seq.clauses.len(), 3 * m - 4);
            assert_eq!(seq.num_vars, m + m - 1);
        }
    }
}
