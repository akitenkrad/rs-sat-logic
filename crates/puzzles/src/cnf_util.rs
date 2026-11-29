//! Shared CNF helpers for the puzzle encoders.
//!
//! * [`CnfBuilder`]: a variable allocator plus clause list, with the standard
//!   cardinality constraints (at-most-one, exactly-one, at-most-k, ...).
//! * [`count_models`] / [`enumerate_models`]: count solutions by repeatedly
//!   solving and adding a *blocking clause* that forbids the last answer.
//! * [`propagate_units`]: unit propagation alone, without any decisions.
//! * [`SplitMix64`]: a tiny deterministic PRNG for generators.
//!
//! Literals are DIMACS integers: variable `v` is `v as i32`, its negation `-v`.

use sat_core::Cnf;

/// A growing CNF formula with a variable allocator.
///
/// Encoders usually reserve the puzzle's *decision variables* first with
/// [`CnfBuilder::with_vars`] (so that their numbering is a simple formula),
/// and then let the cardinality helpers allocate auxiliary variables after them.
#[derive(Debug, Default)]
pub struct CnfBuilder {
    num_vars: usize,
    clauses: Vec<Vec<i32>>,
}

impl CnfBuilder {
    /// An empty formula with no variables.
    pub fn new() -> Self {
        Self::default()
    }

    /// An empty formula whose variables `1..=n` are already reserved.
    pub fn with_vars(n: usize) -> Self {
        CnfBuilder {
            num_vars: n,
            clauses: Vec::new(),
        }
    }

    /// Allocate a fresh variable and return it as a positive literal.
    pub fn new_var(&mut self) -> i32 {
        self.num_vars += 1;
        self.num_vars as i32
    }

    /// Allocate `n` fresh variables.
    pub fn new_vars(&mut self, n: usize) -> Vec<i32> {
        (0..n).map(|_| self.new_var()).collect()
    }

    /// Number of variables allocated so far.
    pub fn num_vars(&self) -> usize {
        self.num_vars
    }

    /// Number of clauses added so far.
    pub fn num_clauses(&self) -> usize {
        self.clauses.len()
    }

    /// Add one clause (a disjunction of literals).
    pub fn add_clause(&mut self, clause: Vec<i32>) {
        debug_assert!(clause.iter().all(|&l| l != 0 && l.unsigned_abs() as usize <= self.num_vars));
        self.clauses.push(clause);
    }

    /// Force a literal to be true.
    pub fn add_unit(&mut self, lit: i32) {
        self.add_clause(vec![lit]);
    }

    /// `a -> b`, i.e. the clause `(-a | b)`.
    pub fn add_implies(&mut self, a: i32, b: i32) {
        self.add_clause(vec![-a, b]);
    }

    /// At least one literal is true: a single clause.
    pub fn at_least_one(&mut self, lits: &[i32]) {
        self.add_clause(lits.to_vec());
    }

    /// At most one literal is true, pairwise: `(-a | -b)` for every pair.
    /// No auxiliary variables, `n(n-1)/2` binary clauses.
    pub fn at_most_one(&mut self, lits: &[i32]) {
        for i in 0..lits.len() {
            for j in i + 1..lits.len() {
                self.add_clause(vec![-lits[i], -lits[j]]);
            }
        }
    }

    /// At most one literal is true, with a sequential counter (Sinz 2005).
    /// Auxiliary `s_i` means "one of `lits[0..=i]` is true";
    /// `n - 1` auxiliary variables and about `3n` clauses.
    pub fn at_most_one_seq(&mut self, lits: &[i32]) {
        let n = lits.len();
        if n <= 1 {
            return;
        }
        let s = self.new_vars(n - 1);
        self.add_implies(lits[0], s[0]);
        for i in 1..n - 1 {
            self.add_implies(lits[i], s[i]);
            self.add_implies(s[i - 1], s[i]);
            self.add_clause(vec![-lits[i], -s[i - 1]]);
        }
        self.add_clause(vec![-lits[n - 1], -s[n - 2]]);
    }

    /// Exactly one literal is true: at-least-one plus pairwise at-most-one.
    pub fn exactly_one(&mut self, lits: &[i32]) {
        self.at_least_one(lits);
        self.at_most_one(lits);
    }

    /// Exactly one literal is true: at-least-one plus sequential at-most-one.
    pub fn exactly_one_seq(&mut self, lits: &[i32]) {
        self.at_least_one(lits);
        self.at_most_one_seq(lits);
    }

    /// At most `k` literals are true, with a sequential counter (Sinz 2005).
    ///
    /// Auxiliary `s[i][j]` means "at least `j + 1` of `lits[0..=i]` are true".
    /// It uses `(n - 1) k` auxiliary variables.
    pub fn at_most_k(&mut self, lits: &[i32], k: usize) {
        let n = lits.len();
        if k >= n {
            return;
        }
        if k == 0 {
            for &l in lits {
                self.add_unit(-l);
            }
            return;
        }
        let s: Vec<Vec<i32>> = (0..n - 1).map(|_| self.new_vars(k)).collect();
        // Prefix of length 1: only "at least 1" can hold.
        self.add_implies(lits[0], s[0][0]);
        for &sj in &s[0][1..] {
            self.add_unit(-sj);
        }
        for i in 1..n - 1 {
            // Counts never decrease along the prefix ...
            for (&prev, &cur) in s[i - 1].iter().zip(&s[i]) {
                self.add_implies(prev, cur);
            }
            // ... and a true lits[i] adds one.
            self.add_implies(lits[i], s[i][0]);
            for j in 1..k {
                self.add_clause(vec![-lits[i], -s[i - 1][j - 1], s[i][j]]);
            }
            // Overflow: k already counted and lits[i] true.
            self.add_clause(vec![-lits[i], -s[i - 1][k - 1]]);
        }
        self.add_clause(vec![-lits[n - 1], -s[n - 2][k - 1]]);
    }

    /// At least `k` literals are true: at most `n - k` of their negations are true.
    pub fn at_least_k(&mut self, lits: &[i32], k: usize) {
        let n = lits.len();
        if k == 0 {
            return;
        }
        if k > n {
            self.add_clause(Vec::new());
            return;
        }
        if k == 1 {
            self.at_least_one(lits);
            return;
        }
        let neg: Vec<i32> = lits.iter().map(|&l| -l).collect();
        self.at_most_k(&neg, n - k);
    }

    /// Exactly `k` literals are true.
    pub fn exactly_k(&mut self, lits: &[i32], k: usize) {
        self.at_most_k(lits, k);
        self.at_least_k(lits, k);
    }

    /// Finish and return the formula.
    pub fn build(self) -> Cnf {
        Cnf {
            num_vars: self.num_vars,
            clauses: self.clauses,
        }
    }
}

/// The clause that forbids the assignment of `vars` found in `model`.
///
/// Only the listed variables are blocked, so two models that differ only in
/// auxiliary variables count as the same solution.
pub fn blocking_clause(model: &[bool], vars: &[i32]) -> Vec<i32> {
    vars.iter().map(|&v| if model[v as usize - 1] { -v } else { v }).collect()
}

/// Up to `limit` models of `cnf` that differ on `vars`, found by
/// solve → add blocking clause → solve again.
pub fn enumerate_models(cnf: &Cnf, vars: &[i32], limit: usize) -> Vec<Vec<bool>> {
    let mut work = Cnf {
        num_vars: cnf.num_vars,
        clauses: cnf.clauses.clone(),
    };
    let mut models = Vec::new();
    while models.len() < limit {
        let Some(model) = solvers::solve(&work) else { break };
        assert!(sat_core::check_model(&work, &model), "solver returned a non-model");
        if vars.is_empty() {
            models.push(model);
            break;
        }
        work.clauses.push(blocking_clause(&model, vars));
        models.push(model);
    }
    models
}

/// Number of models of `cnf` that differ on `vars`, stopping at `limit`.
/// `count_models(cnf, vars, 2) == 1` is the usual uniqueness test.
pub fn count_models(cnf: &Cnf, vars: &[i32], limit: usize) -> usize {
    enumerate_models(cnf, vars, limit).len()
}

/// The variables `1..=n` as positive literals (typical decision variables).
pub fn first_vars(n: usize) -> Vec<i32> {
    (1..=n as i32).collect()
}

/// Unit propagation alone, with no decisions.
///
/// Returns `None` on a conflict, otherwise the partial assignment
/// (`Some(true)`, `Some(false)` or `None` = still unknown) per variable.
pub fn propagate_units(cnf: &Cnf) -> Option<Vec<Option<bool>>> {
    let mut value: Vec<Option<bool>> = vec![None; cnf.num_vars];
    loop {
        let mut changed = false;
        for clause in &cnf.clauses {
            let mut unknown = None;
            let mut n_unknown = 0;
            let mut satisfied = false;
            for &l in clause {
                match value[l.unsigned_abs() as usize - 1] {
                    Some(v) if v == (l > 0) => {
                        satisfied = true;
                        break;
                    }
                    Some(_) => {}
                    None => {
                        n_unknown += 1;
                        unknown = Some(l);
                    }
                }
            }
            if satisfied {
                continue;
            }
            match (n_unknown, unknown) {
                (0, _) => return None,
                (1, Some(l)) => {
                    value[l.unsigned_abs() as usize - 1] = Some(l > 0);
                    changed = true;
                }
                _ => {}
            }
        }
        if !changed {
            return Some(value);
        }
    }
}

/// SplitMix64: a tiny, fast, deterministic PRNG (Steele, Lea, Flood 2014).
#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub fn new(seed: u64) -> Self {
        SplitMix64 { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Uniform integer in `0..n` (`n > 0`).
    pub fn below(&mut self, n: usize) -> usize {
        ((self.next_u64() as u128 * n as u128) >> 64) as usize
    }

    /// Uniform float in `[0, 1)`.
    pub fn next_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / (1u64 << 53) as f64
    }

    /// Fisher–Yates shuffle.
    pub fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            let j = self.below(i + 1);
            items.swap(i, j);
        }
    }

    /// A random permutation of `0..n`.
    pub fn permutation(&mut self, n: usize) -> Vec<usize> {
        let mut p: Vec<usize> = (0..n).collect();
        self.shuffle(&mut p);
        p
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Count assignments of `n` free variables satisfying the builder's clauses,
    /// by brute force over all assignments of the first `n` variables and
    /// letting the solver decide the auxiliaries.
    fn count_cardinality(n: usize, add: impl Fn(&mut CnfBuilder, &[i32])) -> usize {
        let mut b = CnfBuilder::with_vars(n);
        let xs = first_vars(n);
        add(&mut b, &xs);
        count_models(&b.build(), &xs, 1 << n)
    }

    fn binom(n: usize, k: usize) -> usize {
        (0..k).fold(1, |acc, i| acc * (n - i) / (i + 1))
    }

    #[test]
    fn cardinality_constraints_have_the_right_model_counts() {
        for n in 1..=6 {
            assert_eq!(count_cardinality(n, |b, x| b.exactly_one(x)), n);
            assert_eq!(count_cardinality(n, |b, x| b.exactly_one_seq(x)), n);
            assert_eq!(count_cardinality(n, |b, x| b.at_most_one_seq(x)), n + 1);
            for k in 0..=n + 1 {
                let exact = if k <= n { binom(n, k) } else { 0 };
                let at_most: usize = (0..=k.min(n)).map(|j| binom(n, j)).sum();
                let at_least: usize = (k..=n).map(|j| binom(n, j)).sum();
                assert_eq!(count_cardinality(n, |b, x| b.exactly_k(x, k)), exact, "n={n} k={k}");
                assert_eq!(count_cardinality(n, |b, x| b.at_most_k(x, k)), at_most, "n={n} k={k}");
                assert_eq!(count_cardinality(n, |b, x| b.at_least_k(x, k)), at_least, "n={n} k={k}");
            }
        }
    }

    #[test]
    fn unit_propagation_finds_forced_values_and_conflicts() {
        let cnf = Cnf {
            num_vars: 3,
            clauses: vec![vec![1], vec![-1, 2], vec![-2, 3, -1]],
        };
        assert_eq!(propagate_units(&cnf), Some(vec![Some(true), Some(true), Some(true)]));
        let bad = Cnf {
            num_vars: 1,
            clauses: vec![vec![1], vec![-1]],
        };
        assert_eq!(propagate_units(&bad), None);
    }

    #[test]
    fn splitmix_is_deterministic_and_in_range() {
        let mut a = SplitMix64::new(42);
        let mut b = SplitMix64::new(42);
        for _ in 0..100 {
            let x = a.below(7);
            assert_eq!(x, b.below(7));
            assert!(x < 7);
        }
        let p = SplitMix64::new(1).permutation(10);
        let mut sorted = p.clone();
        sorted.sort();
        assert_eq!(sorted, (0..10).collect::<Vec<_>>());
    }
}
