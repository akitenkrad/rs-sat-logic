//! A decision heuristic written from scratch: the static order.
//!
//! It always branches on the unassigned decision variable with the smallest
//! index — the order in which the encoding numbered the variables — and never
//! learns from conflicts. It is the "no heuristic" baseline against which
//! VSIDS is measured in episode 9, and an example of plugging one's own
//! component into oxisat:
//!
//! ```
//! use episodes::static_order::StaticOrder;
//! use oxisat::{ActivityReduction, Luby, SolveResult, Solver, SolverOptions};
//!
//! let mut s = Solver::<StaticOrder, Luby, ActivityReduction>::with_components(SolverOptions::default());
//! let (a, b) = (s.new_var(), s.new_var());
//! s.add_clause(&[a.pos_lit(), b.pos_lit()]);
//! s.add_clause(&[a.neg_lit()]);
//! assert!(s.simplify());
//! assert_eq!(s.solve(), SolveResult::Sat);
//! ```
//!
//! The polarity is still chosen by the solver (saved phase with
//! `phase_saving`, otherwise MiniSat's default: false first).

use oxisat::branch::PickContext;
use oxisat::{BranchHeuristic, LBool, SolverOptions, Var};

/// Branch on the smallest-numbered unassigned decision variable.
#[derive(Clone, Debug, Default)]
pub struct StaticOrder {
    num_vars: usize,
    /// No variable below this index is unassigned (a lower bound for the scan).
    next: usize,
}

impl BranchHeuristic for StaticOrder {
    fn from_options(_opts: &SolverOptions) -> Self {
        StaticOrder::default()
    }

    fn new_var(&mut self, v: Var, _decision: bool, _seed: &mut f64) {
        self.num_vars = self.num_vars.max(v.index() + 1);
        self.next = self.next.min(v.index());
    }

    /// The static order ignores conflicts.
    fn bump(&mut self, _v: Var) {}

    fn conflict_done(&mut self, _assigns: &[LBool]) {}

    fn unassign(&mut self, v: Var, _decision: &[bool]) {
        self.next = self.next.min(v.index());
    }

    fn pick(&mut self, ctx: PickContext<'_>) -> Option<Var> {
        while self.next < self.num_vars {
            let v = self.next;
            if ctx.assigns[v].is_undef() && ctx.decision[v] {
                return Some(Var(v as u32));
            }
            self.next += 1;
        }
        None
    }

    fn rebuild(&mut self, _assigns: &[LBool], _decision: &[bool]) {
        self.next = 0;
    }

    /// The order learns nothing, so a new solver's state is just the scan from 0.
    fn reset(&mut self, _assigns: &[LBool], _decision: &[bool], _seed: &mut f64) {
        self.next = 0;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::limits::{Budget, Outcome, run_with};
    use encode::{schur, vdw};
    use oxisat::{ActivityReduction, Luby, SolveResult};

    #[test]
    fn decides_like_the_default_solver() {
        for (cnf, sat) in [
            (schur::schur(13, 3), true),
            (schur::schur(14, 3), false),
            (vdw::vdw(34, 4), true),
            (vdw::vdw(35, 4), false),
        ] {
            let run = run_with::<StaticOrder, Luby, ActivityReduction>(&cnf, SolverOptions::default(), Budget::conflicts(1_000_000));
            assert_eq!(run.outcome.is_sat(), sat);
            assert_ne!(run.outcome, Outcome::Aborted);
            assert_eq!(encode::solver_for(&cnf).solve() == SolveResult::Sat, sat);
        }
    }

    #[test]
    fn first_decision_is_the_first_variable() {
        let mut s = oxisat::Solver::<StaticOrder, Luby, ActivityReduction>::with_components(SolverOptions::default());
        let vs: Vec<Var> = (0..5).map(|_| s.new_var()).collect();
        s.add_clause(&[vs[3].pos_lit(), vs[4].pos_lit()]);
        assert!(s.simplify());
        assert_eq!(s.solve(), SolveResult::Sat);
        // Variables 0, 1, 2, 3 are decided false in this order (MiniSat's default
        // polarity), which propagates 4; the final call that finds no variable left
        // is counted too (as in MiniSat).
        assert_eq!(s.stats().decisions, 5);
        assert_eq!(s.model()[4], oxisat::LBool::True);
    }
}
