//! Calling oxisat on a [`Cnf`]: loading the clauses, reading the model back,
//! and the "solve, add a clause, solve again" loop that enumerates models.

use oxisat::{BranchHeuristic, Cnf, Lit, ReductionPolicy, RestartPolicy, SolveResult, Solver, Var, check_model};

/// Create the formula's variables in `solver`, add its clauses, and simplify.
///
/// Like the oxisat CLI and MiniSat's `Main.cc`, this calls `simplify()` once
/// immediately after loading. Without that call, search statistics and proofs
/// do not match the CLI.
///
/// Returns `false` if any `add_clause` call or `simplify()` finds the formula
/// UNSAT at level 0 (after a failed `add_clause`, the remaining clauses are not
/// added; `solve` will report UNSAT).
pub fn load<B: BranchHeuristic, R: RestartPolicy, D: ReductionPolicy>(solver: &mut Solver<B, R, D>, cnf: &Cnf) -> bool {
    while solver.num_vars() < cnf.num_vars {
        solver.new_var();
    }
    let clauses_added = cnf.clauses.iter().all(|c| solver.add_clause(c));
    let simplified = solver.simplify();
    clauses_added && simplified
}

/// A default (MiniSat 2.2) solver loaded with `cnf`.
pub fn solver_for(cnf: &Cnf) -> Solver {
    let mut s = Solver::new();
    load(&mut s, cnf);
    s
}

/// The last model as `bool`s indexed by variable (unassigned counts as false).
pub fn model_bools<B: BranchHeuristic, R: RestartPolicy, D: ReductionPolicy>(solver: &Solver<B, R, D>) -> Vec<bool> {
    solver.model().iter().map(|v| v.to_bool() == Some(true)).collect()
}

/// Solve `cnf` with the default solver. Returns a model (checked with
/// [`check_model`]) or `None` for UNSAT.
pub fn solve(cnf: &Cnf) -> Option<Vec<bool>> {
    let mut s = solver_for(cnf);
    match s.solve() {
        SolveResult::Sat => {
            let m = model_bools(&s);
            assert!(check_model(cnf, &m).is_ok(), "oxisat returned a non-model");
            Some(m)
        }
        SolveResult::Unsat => None,
    }
}

/// Is `cnf` satisfiable?
pub fn is_sat(cnf: &Cnf) -> bool {
    solver_for(cnf).solve() == SolveResult::Sat
}

/// The clause that forbids the values of `vars` found in `model`.
///
/// Only the listed variables are blocked, so two models that differ only in
/// auxiliary variables count as the same solution.
pub fn blocking_clause(model: &[bool], vars: &[Var]) -> Vec<Lit> {
    vars.iter().map(|&v| if model[v.index()] { v.neg_lit() } else { v.pos_lit() }).collect()
}

/// Up to `limit` models of `cnf` that differ on `vars`, found with one solver
/// by solve → add a blocking clause → solve again.
///
/// With `vars` empty, at most one model is returned.
pub fn enumerate_models(cnf: &Cnf, vars: &[Var], limit: usize) -> Vec<Vec<bool>> {
    let mut s = solver_for(cnf);
    let mut models = Vec::new();
    while models.len() < limit && s.solve() == SolveResult::Sat {
        let m = model_bools(&s);
        assert!(check_model(cnf, &m).is_ok(), "oxisat returned a non-model");
        let block = blocking_clause(&m, vars);
        models.push(m);
        if block.is_empty() || !s.add_clause(&block) {
            break;
        }
    }
    models
}

/// Number of models of `cnf` that differ on `vars`, stopping at `limit`.
/// `count_models(cnf, vars, 2) == 1` is the usual uniqueness test.
pub fn count_models(cnf: &Cnf, vars: &[Var], limit: usize) -> usize {
    enumerate_models(cnf, vars, limit).len()
}

/// The variables `0..n` (typical decision variables).
pub fn first_vars(n: usize) -> Vec<Var> {
    (0..n as u32).map(Var).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cnf::cnf_from_dimacs;

    #[test]
    fn enumerates_all_models_of_a_small_formula() {
        // x1 ∨ x2 has three models.
        let f = cnf_from_dimacs(2, &[&[1, 2]]);
        assert_eq!(count_models(&f, &first_vars(2), 10), 3);
        assert_eq!(count_models(&f, &first_vars(2), 2), 2);
        let unsat = cnf_from_dimacs(1, &[&[1], &[-1]]);
        assert_eq!(count_models(&unsat, &first_vars(1), 10), 0);
        assert!(solve(&unsat).is_none());
        assert!(is_sat(&f));
    }

    #[test]
    fn load_simplifies_after_adding_every_clause() {
        // The later unit x1 satisfies the previously stored clause x1 ∨ x2.
        // MiniSat's simplify removes that clause at level 0.
        let f = cnf_from_dimacs(2, &[&[1, 2], &[1]]);
        let mut s = Solver::new();
        assert!(load(&mut s, &f));
        assert_eq!(s.num_clauses(), 0);

        let unsat = cnf_from_dimacs(1, &[&[1], &[-1]]);
        let mut s = Solver::new();
        assert!(!load(&mut s, &unsat));
        assert_eq!(s.solve(), SolveResult::Unsat);
    }
}
