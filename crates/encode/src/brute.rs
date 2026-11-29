//! Independent second computations: deciding and counting by brute force.
//!
//! These never call oxisat, so they can check its answers on small formulas.

use oxisat::{Cnf, Lit, check_model};

/// The value of literal `l` under a total assignment.
pub fn lit_value(model: &[bool], l: Lit) -> bool {
    model[l.var().index()] != l.sign()
}

/// Every assignment of `n` variables, in binary counting order
/// (variable 0 is the least significant bit).
pub fn all_assignments(n: usize) -> impl Iterator<Item = Vec<bool>> {
    assert!(n < 64, "too many variables to enumerate");
    (0..1u64 << n).map(move |bits| (0..n).map(|v| bits >> v & 1 == 1).collect())
}

/// Decide satisfiability by trying all `2^num_vars` assignments in order.
///
/// This is the definition of satisfiability turned into code, so it serves as
/// an independent reference for small formulas (at most about 25 variables).
pub fn brute_force_sat(cnf: &Cnf) -> Option<Vec<bool>> {
    all_assignments(cnf.num_vars).find(|m| check_model(cnf, m).is_ok())
}

/// Count the models of `cnf` by trying all `2^num_vars` assignments.
pub fn brute_force_count(cnf: &Cnf) -> u64 {
    all_assignments(cnf.num_vars).filter(|m| check_model(cnf, m).is_ok()).count() as u64
}

/// Result of [`count_all_models`]: the number of models and the size of the search tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModelCount {
    /// Number of total assignments that satisfy every clause.
    pub models: u128,
    /// Number of branching decisions made by the counter.
    pub decisions: u64,
}

/// Count all models of `cnf` with a small DPLL-style search (#SAT).
///
/// Unit propagation fixes forced literals; when every clause is satisfied with
/// `f` variables still free, those free variables contribute `2^f` models at
/// once. Branching always picks the smallest free variable, so the count of
/// decisions is deterministic.
pub fn count_all_models(cnf: &Cnf) -> ModelCount {
    let mut assign = vec![None; cnf.num_vars];
    let mut decisions = 0;
    let models = count_rec(cnf, &mut assign, &mut decisions);
    ModelCount { models, decisions }
}

fn count_rec(cnf: &Cnf, assign: &mut [Option<bool>], decisions: &mut u64) -> u128 {
    let saved = assign.to_vec();
    let result = if propagate(cnf, assign).is_err() {
        0
    } else {
        match branch_variable(cnf, assign) {
            None => 1u128 << assign.iter().filter(|a| a.is_none()).count(),
            Some(v) => {
                let mut total = 0;
                for value in [true, false] {
                    *decisions += 1;
                    let before = assign.to_vec();
                    assign[v] = Some(value);
                    total += count_rec(cnf, assign, decisions);
                    assign.copy_from_slice(&before);
                }
                total
            }
        }
    };
    assign.copy_from_slice(&saved);
    result
}

/// Unit propagation alone, with no decisions.
///
/// Returns `None` on a conflict, otherwise the partial assignment
/// (`Some(true)`, `Some(false)` or `None` = still unknown) per variable.
pub fn propagate_units(cnf: &Cnf) -> Option<Vec<Option<bool>>> {
    let mut value = vec![None; cnf.num_vars];
    propagate(cnf, &mut value).ok().map(|_| value)
}

/// Unit propagation to a fixpoint by rescanning every clause. `Err` on a falsified clause.
fn propagate(cnf: &Cnf, value: &mut [Option<bool>]) -> Result<(), ()> {
    loop {
        let mut changed = false;
        for clause in &cnf.clauses {
            let (mut satisfied, mut free, mut last) = (false, 0, None);
            for &l in clause {
                match value[l.var().index()] {
                    None => {
                        free += 1;
                        last = Some(l);
                    }
                    Some(v) if v != l.sign() => {
                        satisfied = true;
                        break;
                    }
                    Some(_) => {}
                }
            }
            if satisfied {
                continue;
            }
            match (free, last) {
                (0, _) => return Err(()),
                (1, Some(l)) => {
                    value[l.var().index()] = Some(!l.sign());
                    changed = true;
                }
                _ => {}
            }
        }
        if !changed {
            return Ok(());
        }
    }
}

/// The smallest free variable occurring in a not-yet-satisfied clause, if any.
fn branch_variable(cnf: &Cnf, value: &[Option<bool>]) -> Option<usize> {
    let mut best: Option<usize> = None;
    for clause in &cnf.clauses {
        if clause.iter().any(|l| value[l.var().index()] == Some(!l.sign())) {
            continue;
        }
        for l in clause {
            let v = l.var().index();
            if value[v].is_none() && best.is_none_or(|b| v < b) {
                best = Some(v);
            }
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cnf::cnf_from_dimacs;

    #[test]
    fn counter_agrees_with_brute_force() {
        let examples = [
            cnf_from_dimacs(3, &[&[1, 2], &[-1, 3]]),
            cnf_from_dimacs(4, &[&[1, 2, 3, 4]]),
            cnf_from_dimacs(2, &[&[1], &[-1]]),
            cnf_from_dimacs(5, &[&[1, -2], &[2, -3], &[3, -1], &[4, 5], &[-4, -5]]),
            cnf_from_dimacs(3, &[]),
        ];
        for f in &examples {
            assert_eq!(count_all_models(f).models, brute_force_count(f) as u128);
            assert_eq!(brute_force_sat(f).is_some(), brute_force_count(f) > 0);
            assert_eq!(brute_force_sat(f).is_some(), crate::solve::solve(f).is_some());
        }
    }

    #[test]
    fn unit_propagation_finds_forced_values_and_conflicts() {
        let f = cnf_from_dimacs(3, &[&[1], &[-1, 2], &[-2, 3, -1]]);
        assert_eq!(propagate_units(&f), Some(vec![Some(true), Some(true), Some(true)]));
        assert_eq!(propagate_units(&cnf_from_dimacs(1, &[&[1], &[-1]])), None);
    }
}
