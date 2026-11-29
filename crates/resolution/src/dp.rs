//! The Davis–Putnam procedure (1960): eliminate variables by resolution.
//!
//! To eliminate `x`, replace the clauses containing `x` (set `P`) and `¬x`
//! (set `N`) by all non-tautological resolvents of `P × N` on `x`. The result
//! is satisfiable iff the original is, and no longer mentions `x`. Repeating
//! until no variable is left ends with either no clauses (satisfiable) or the
//! empty clause (unsatisfiable). The price is size: one step can replace
//! `|P| + |N|` clauses by up to `|P|·|N|`.

use crate::clause::{Clause, normalize, resolve};
use oxisat::{Cnf, Var};
use std::collections::BTreeSet;

/// Which variable to eliminate next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VarOrder {
    /// The smallest variable still occurring.
    Natural,
    /// The occurring variable minimising `|P|·|N| - |P| - |N|`, the growth
    /// bound of one step (ties go to the smallest variable).
    MinGrowth,
}

/// How the procedure ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DpOutcome {
    Satisfiable,
    Unsatisfiable,
    /// The clause set grew past the limit.
    LimitReached,
}

/// One elimination.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DpStep {
    pub var: Var,
    /// Clauses containing `x` and `¬x` before the step.
    pub positive: usize,
    pub negative: usize,
    /// New, non-tautological resolvents added.
    pub resolvents: usize,
    /// Distinct clauses after the step.
    pub clauses_after: usize,
}

/// The record of a Davis–Putnam run.
#[derive(Clone, Debug)]
pub struct DavisPutnam {
    pub outcome: DpOutcome,
    pub initial_clauses: usize,
    pub steps: Vec<DpStep>,
}

/// Run Davis–Putnam elimination on `cnf`, stopping if more than `max_clauses`
/// clauses would be stored.
pub fn davis_putnam(cnf: &Cnf, order: VarOrder, max_clauses: usize) -> DavisPutnam {
    let mut clauses: BTreeSet<Clause> = cnf.clauses.iter().filter_map(|c| normalize(c)).collect();
    let mut run = DavisPutnam {
        outcome: DpOutcome::Satisfiable,
        initial_clauses: clauses.len(),
        steps: Vec::new(),
    };
    loop {
        if clauses.contains(&Vec::new()) {
            run.outcome = DpOutcome::Unsatisfiable;
            return run;
        }
        let Some(x) = pick(&clauses, order) else {
            run.outcome = DpOutcome::Satisfiable;
            return run;
        };
        let (pos, neg, mut rest) = split(clauses, x);
        let mut resolvents = 0;
        for p in &pos {
            for n in &neg {
                if let Some(r) = resolve(p, n, x)
                    && rest.insert(r)
                {
                    resolvents += 1;
                }
            }
            if rest.len() > max_clauses {
                run.outcome = DpOutcome::LimitReached;
                return run;
            }
        }
        run.steps.push(DpStep {
            var: x,
            positive: pos.len(),
            negative: neg.len(),
            resolvents,
            clauses_after: rest.len(),
        });
        clauses = rest;
    }
}

/// Partition into clauses with `x`, with `¬x`, and the rest.
fn split(clauses: BTreeSet<Clause>, x: Var) -> (Vec<Clause>, Vec<Clause>, BTreeSet<Clause>) {
    let (mut pos, mut neg, mut rest) = (Vec::new(), Vec::new(), BTreeSet::new());
    for c in clauses {
        if c.contains(&x.pos_lit()) {
            pos.push(c);
        } else if c.contains(&x.neg_lit()) {
            neg.push(c);
        } else {
            rest.insert(c);
        }
    }
    (pos, neg, rest)
}

fn pick(clauses: &BTreeSet<Clause>, order: VarOrder) -> Option<Var> {
    let mut counts: std::collections::BTreeMap<Var, (i64, i64)> = Default::default();
    for c in clauses {
        for &l in c {
            let e = counts.entry(l.var()).or_default();
            if l.sign() { e.1 += 1 } else { e.0 += 1 }
        }
    }
    match order {
        VarOrder::Natural => counts.keys().next().copied(),
        VarOrder::MinGrowth => counts.iter().min_by_key(|&(&x, &(p, n))| (p * n - p - n, x)).map(|(&x, _)| x),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use encode::brute::brute_force_sat;
    use encode::cnf_from_dimacs;
    use oxisat::Lit;

    #[test]
    fn decides_small_cnfs_like_brute_force() {
        let mut state = 99u64;
        let mut next = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) as i32
        };
        let mut counts = [0, 0];
        for _ in 0..100 {
            let clauses: Vec<Vec<Lit>> = (0..20)
                .map(|_| {
                    (0..3)
                        .map(|_| Lit::from_dimacs((next() % 6 + 1) * if next() % 2 == 0 { 1 } else { -1 }).unwrap())
                        .collect()
                })
                .collect();
            let f = Cnf { num_vars: 6, clauses };
            let sat = brute_force_sat(&f).is_some();
            counts[usize::from(sat)] += 1;
            for order in [VarOrder::Natural, VarOrder::MinGrowth] {
                let run = davis_putnam(&f, order, 1_000_000);
                let expected = if sat { DpOutcome::Satisfiable } else { DpOutcome::Unsatisfiable };
                assert_eq!(run.outcome, expected);
            }
        }
        assert!(counts[0] >= 10 && counts[1] >= 10, "unbalanced test set {counts:?}");
    }

    #[test]
    fn records_each_elimination() {
        // (x1 ∨ x2) ∧ (¬x1 ∨ x2) ∧ ¬x2: eliminating x1 leaves x2 ∧ ¬x2.
        let f = cnf_from_dimacs(2, &[&[1, 2], &[-1, 2], &[-2]]);
        let run = davis_putnam(&f, VarOrder::Natural, 100);
        assert_eq!(run.outcome, DpOutcome::Unsatisfiable);
        assert_eq!(
            run.steps[0],
            DpStep {
                var: Var(0),
                positive: 1,
                negative: 1,
                resolvents: 1,
                clauses_after: 2
            }
        );
    }
}
