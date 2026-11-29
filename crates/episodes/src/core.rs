//! UNSAT cores from `solve_with` and `conflict()` (episode 5).

use oxisat::{BranchHeuristic, Lit, ReductionPolicy, RestartPolicy, SolveResult, Solver};

/// A minimal set of `assumptions` under which the solver's clauses are UNSAT,
/// with the number of `solve_with` calls used; `None` if they are SAT together.
///
/// Starts from `conflict()` of the call with all assumptions, then drops one
/// assumption at a time and keeps the drop whenever the rest is still UNSAT
/// (shrinking further to the assumptions `conflict()` names). The result is
/// minimal: without any one of its assumptions the clauses are satisfiable.
pub fn minimal_core<B: BranchHeuristic, R: RestartPolicy, D: ReductionPolicy>(
    s: &mut Solver<B, R, D>,
    assumptions: &[Lit],
) -> Option<(Vec<Lit>, usize)> {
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

/// Whether removing any single assumption of `core` makes the clauses satisfiable.
pub fn is_minimal<B: BranchHeuristic, R: RestartPolicy, D: ReductionPolicy>(s: &mut Solver<B, R, D>, core: &[Lit]) -> bool {
    s.solve_with(core) == SolveResult::Unsat
        && (0..core.len()).all(|i| {
            let mut without = core.to_vec();
            without.remove(i);
            s.solve_with(&without) == SolveResult::Sat
        })
}
