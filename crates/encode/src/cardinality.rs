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
//! model of the clauses iff at most one `xi` is true. The sequential counter
//! generalises to "at most `k`" ([`at_most_k`]).

use crate::cnf::CnfExt;
use oxisat::{Cnf, Lit};

/// Which at-most-one encoding to use.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AmoEncoding {
    Pairwise,
    Sequential,
}

/// At least one of `lits` is true: a single clause.
pub fn at_least_one(cnf: &mut Cnf, lits: &[Lit]) {
    cnf.add_clause(lits);
}

/// At most one of `lits` is true.
pub fn at_most_one(cnf: &mut Cnf, lits: &[Lit], encoding: AmoEncoding) {
    match encoding {
        AmoEncoding::Pairwise => amo_pairwise(cnf, lits),
        AmoEncoding::Sequential => amo_sequential(cnf, lits),
    }
}

/// Exactly one of `lits` is true: at-least-one plus at-most-one.
pub fn exactly_one(cnf: &mut Cnf, lits: &[Lit], encoding: AmoEncoding) {
    at_least_one(cnf, lits);
    at_most_one(cnf, lits, encoding);
}

/// `¬xi ∨ ¬xj` for all `i < j`: no two can be true together.
pub fn amo_pairwise(cnf: &mut Cnf, lits: &[Lit]) {
    for (i, &x) in lits.iter().enumerate() {
        for &y in &lits[i + 1..] {
            cnf.add_clause([!x, !y]);
        }
    }
}

/// Sinz's sequential counter. With `si` ≈ "one of `x1..xi` is true":
///
/// - `xi → si` (a true `xi` is counted),
/// - `s(i-1) → si` (once counted, stays counted),
/// - `xi → ¬s(i-1)` (a second true literal is forbidden).
pub fn amo_sequential(cnf: &mut Cnf, lits: &[Lit]) {
    let m = lits.len();
    if m <= 1 {
        return;
    }
    let s: Vec<Lit> = cnf.new_vars(m - 1).into_iter().map(|v| v.pos_lit()).collect();
    cnf.add_implies(lits[0], s[0]);
    for i in 1..m - 1 {
        cnf.add_implies(lits[i], s[i]);
        cnf.add_implies(s[i - 1], s[i]);
        cnf.add_clause([!lits[i], !s[i - 1]]);
    }
    cnf.add_clause([!lits[m - 1], !s[m - 2]]);
}

/// At most `k` of `lits` are true, with a sequential counter (Sinz 2005).
///
/// Auxiliary `s[i][j]` means "at least `j + 1` of `lits[0..=i]` are true".
/// It uses `(n - 1) k` auxiliary variables.
pub fn at_most_k(cnf: &mut Cnf, lits: &[Lit], k: usize) {
    let n = lits.len();
    if k >= n {
        return;
    }
    if k == 0 {
        for &l in lits {
            cnf.add_unit(!l);
        }
        return;
    }
    let s: Vec<Vec<Lit>> = (0..n - 1).map(|_| cnf.new_vars(k).into_iter().map(|v| v.pos_lit()).collect()).collect();
    // Prefix of length 1: only "at least 1" can hold.
    cnf.add_implies(lits[0], s[0][0]);
    for &sj in &s[0][1..] {
        cnf.add_unit(!sj);
    }
    for i in 1..n - 1 {
        // Counts never decrease along the prefix ...
        for (&prev, &cur) in s[i - 1].iter().zip(&s[i]) {
            cnf.add_implies(prev, cur);
        }
        // ... and a true lits[i] adds one.
        cnf.add_implies(lits[i], s[i][0]);
        for j in 1..k {
            cnf.add_clause([!lits[i], !s[i - 1][j - 1], s[i][j]]);
        }
        // Overflow: k already counted and lits[i] true.
        cnf.add_clause([!lits[i], !s[i - 1][k - 1]]);
    }
    cnf.add_clause([!lits[n - 1], !s[n - 2][k - 1]]);
}

/// At least `k` of `lits` are true: at most `n - k` of their negations are true.
pub fn at_least_k(cnf: &mut Cnf, lits: &[Lit], k: usize) {
    let n = lits.len();
    if k == 0 {
        return;
    }
    if k > n {
        cnf.add_clause([]);
        return;
    }
    if k == 1 {
        at_least_one(cnf, lits);
        return;
    }
    let neg: Vec<Lit> = lits.iter().map(|&l| !l).collect();
    at_most_k(cnf, &neg, n - k);
}

/// Exactly `k` of `lits` are true.
pub fn exactly_k(cnf: &mut Cnf, lits: &[Lit], k: usize) {
    at_most_k(cnf, lits, k);
    at_least_k(cnf, lits, k);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::brute::{all_assignments, brute_force_sat};
    use crate::cnf::cnf_with_vars;
    use crate::solve::{count_models, first_vars};

    fn lits(m: usize) -> Vec<Lit> {
        first_vars(m).into_iter().map(|v| v.pos_lit()).collect()
    }

    /// For every assignment of the `m` base variables, the clauses (with those
    /// values fixed by unit clauses) are satisfiable iff the cardinality holds.
    fn check(m: usize, encoding: AmoEncoding, exactly: bool) {
        let xs = lits(m);
        let mut base = cnf_with_vars(m);
        if exactly {
            exactly_one(&mut base, &xs, encoding);
        } else {
            at_most_one(&mut base, &xs, encoding);
        }
        for values in all_assignments(m) {
            let mut fixed = base.clone();
            for (i, &v) in values.iter().enumerate() {
                fixed.add_unit(if v { xs[i] } else { !xs[i] });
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
            let xs = lits(m);
            let mut pw = cnf_with_vars(m);
            amo_pairwise(&mut pw, &xs);
            assert_eq!(pw.clauses.len(), m * (m - 1) / 2);
            let mut seq = cnf_with_vars(m);
            amo_sequential(&mut seq, &xs);
            assert_eq!(seq.clauses.len(), 3 * m - 4);
            assert_eq!(seq.num_vars, m + m - 1);
        }
    }

    fn binom(n: usize, k: usize) -> usize {
        (0..k).fold(1, |acc, i| acc * (n - i) / (i + 1))
    }

    #[test]
    fn at_most_k_has_the_right_model_counts() {
        let count = |n: usize, add: &dyn Fn(&mut Cnf, &[Lit])| {
            let mut f = cnf_with_vars(n);
            add(&mut f, &lits(n));
            count_models(&f, &first_vars(n), 1 << n)
        };
        for n in 1..=6 {
            for k in 0..=n + 1 {
                let exact = if k <= n { binom(n, k) } else { 0 };
                let at_most: usize = (0..=k.min(n)).map(|j| binom(n, j)).sum();
                let at_least: usize = (k..=n).map(|j| binom(n, j)).sum();
                assert_eq!(count(n, &|f, x| exactly_k(f, x, k)), exact, "n={n} k={k}");
                assert_eq!(count(n, &|f, x| at_most_k(f, x, k)), at_most, "n={n} k={k}");
                assert_eq!(count(n, &|f, x| at_least_k(f, x, k)), at_least, "n={n} k={k}");
            }
        }
    }
}
