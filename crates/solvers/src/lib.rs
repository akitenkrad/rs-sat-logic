//! SAT solvers built step by step through the series.
//!
//! | module | episode | what it adds |
//! | --- | --- | --- |
//! | [`dpll`] | 6 | DPLL: unit propagation by scanning every clause, chronological backtracking |
//! | [`dpll2wl`] | 7 | the same search with two watched literals |
//! | [`cdcl_basic`] | 8 | 1UIP clause learning and non-chronological backjumping |
//! | [`cdcl`] | 8–10 | VSIDS, phase saving, Luby restarts, LBD deletion, minimisation |
//!
//! [`drat`] writes DRAT proofs (text or binary) for the CDCL solvers.
//!
//! CONTRACT (used by other crates; keep this signature):
//! [`solve`]`(&Cnf) -> Option<Vec<bool>>` returns a model (`model[v]` is
//! DIMACS variable `v + 1`) or `None` for UNSAT, using the strongest solver
//! ([`cdcl`] with default options).

pub mod cdcl;
pub mod cdcl_basic;
pub mod dpll;
pub mod dpll2wl;
pub mod drat;
pub mod instances;
mod lit;
#[cfg(test)]
mod tests;

pub use drat::Drat;
use sat_core::Cnf;

/// Search counters shared by all solvers (a solver leaves unused ones at 0).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// Branching decisions.
    pub decisions: u64,
    /// Literals assigned by unit propagation.
    pub propagations: u64,
    /// Conflicts (falsified clauses) met during search.
    pub conflicts: u64,
    /// Restarts (CDCL only).
    pub restarts: u64,
    /// Learnt clauses, including learnt units (CDCL only).
    pub learnt: u64,
    /// Learnt clauses deleted (CDCL with deletion only).
    pub deleted: u64,
    /// Watch-list entries examined by unit propagation (watched-literal
    /// solvers only): the main cost of propagation.
    pub watch_visits: u64,
}

impl Stats {
    /// The non-zero counters as `(name, value)` pairs, for [`sat_core::report`].
    pub fn named(&self) -> Vec<(&'static str, u64)> {
        [
            ("conflicts", self.conflicts),
            ("decisions", self.decisions),
            ("propagations", self.propagations),
            ("restarts", self.restarts),
            ("learnt", self.learnt),
            ("deleted", self.deleted),
            ("watch visits", self.watch_visits),
        ]
        .into_iter()
        .filter(|&(_, v)| v > 0)
        .collect()
    }
}

/// Stopping rules for runs that can take minutes or hours.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Limits {
    /// DPLL solvers: give up after this many decisions.
    pub max_decisions: u64,
    /// CDCL solvers: give up after this many conflicts.
    pub max_conflicts: u64,
    /// Give up after this many seconds (checked every 4096 decisions by
    /// DPLL, every 1024 conflicts by CDCL).
    pub max_seconds: f64,
    /// Print a progress line to stderr at most every 10 seconds.
    pub progress: bool,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits {
            max_decisions: u64::MAX,
            max_conflicts: u64::MAX,
            max_seconds: f64::INFINITY,
            progress: false,
        }
    }
}

impl Limits {
    /// No limit except `seconds` of wall-clock time.
    pub fn seconds(seconds: f64) -> Limits {
        Limits {
            max_seconds: seconds,
            ..Limits::default()
        }
    }

    /// The CDCL check, made after each conflict.
    pub(crate) fn conflicts_exhausted(&self, conflicts: u64, start: &std::time::Instant) -> bool {
        conflicts >= self.max_conflicts || (conflicts.is_multiple_of(1024) && start.elapsed().as_secs_f64() >= self.max_seconds)
    }
}

/// The answer of a solver that may give up.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// A model: `model[v]` is DIMACS variable `v + 1`.
    Sat(Vec<bool>),
    Unsat,
    /// A limit was reached first.
    Unknown,
}

impl Outcome {
    /// The model, if satisfiable.
    pub fn model(&self) -> Option<&[bool]> {
        match self {
            Outcome::Sat(m) => Some(m),
            _ => None,
        }
    }
}

/// Fraction of a DPLL search tree already refuted: a flipped decision at
/// depth `d` means the first branch below it (`2^-(d+1)` of the tree) has been
/// fully explored. `flipped[d]` tells whether the decision at depth `d` is
/// already on its second branch.
pub fn explored_fraction(flipped: impl Iterator<Item = bool>) -> f64 {
    flipped.enumerate().filter(|&(_, f)| f).map(|(d, _)| 0.5f64.powi(d as i32 + 1)).sum()
}

impl Outcome {
    /// `Some(model)`, `None` for UNSAT; panics on `Unknown` (only for runs without limits).
    pub(crate) fn expect_decided(self) -> Option<Vec<bool>> {
        match self {
            Outcome::Sat(m) => Some(m),
            Outcome::Unsat => None,
            Outcome::Unknown => unreachable!("no limits were given"),
        }
    }
}

/// Solve with the strongest solver: CDCL with default options.
pub fn solve(cnf: &Cnf) -> Option<Vec<bool>> {
    cdcl::solve(cnf, &cdcl::Options::default(), None).0
}
