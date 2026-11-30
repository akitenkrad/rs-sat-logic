//! UNSAT cores from `solve_with` and `conflict()` (episode 5).

use oxisat::{BranchHeuristic, Lit, ReductionPolicy, RestartPolicy, SolveResult, Solver};

/// A minimal set of `assumptions` under which the solver's clauses are UNSAT,
/// with the number of `solve_with` calls used; `None` if they are SAT together.
///
/// Starts from `conflict()` of the call with all assumptions, then drops one
/// assumption at a time and keeps the drop whenever the rest is still UNSAT
/// (shrinking further to the assumptions `conflict()` names). The result is
/// minimal: without any one of its assumptions the clauses are satisfiable.
///
/// The calls are independent queries on one solver, so the decision heuristic
/// is reset before each (`reset_heuristic`); the learnt clauses are kept.
pub fn minimal_core<B: BranchHeuristic, R: RestartPolicy, D: ReductionPolicy>(
    s: &mut Solver<B, R, D>,
    assumptions: &[Lit],
) -> Option<(Vec<Lit>, usize)> {
    s.reset_heuristic();
    if s.solve_with(assumptions) != SolveResult::Unsat {
        return None;
    }
    let mut core: Vec<Lit> = s.conflict().iter().map(|&l| !l).collect();
    let mut calls = 1;
    let mut i = 0;
    while i < core.len() {
        let mut without = core.clone();
        without.remove(i);
        calls += 1;
        s.reset_heuristic();
        if s.solve_with(&without) == SolveResult::Unsat {
            let named: Vec<Lit> = s.conflict().iter().map(|&l| !l).collect();
            core = without.into_iter().filter(|l| named.contains(l)).collect();
            i = 0;
        } else {
            i += 1;
        }
    }
    Some((core, calls))
}

/// Whether removing any single assumption of `core` makes the clauses
/// satisfiable (each call after `reset_heuristic`, as in [`minimal_core`]).
pub fn is_minimal<B: BranchHeuristic, R: RestartPolicy, D: ReductionPolicy>(s: &mut Solver<B, R, D>, core: &[Lit]) -> bool {
    s.reset_heuristic();
    s.solve_with(core) == SolveResult::Unsat
        && (0..core.len()).all(|i| {
            let mut without = core.to_vec();
            without.remove(i);
            s.reset_heuristic();
            s.solve_with(&without) == SolveResult::Sat
        })
}
