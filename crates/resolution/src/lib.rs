//! Resolution: the proof system behind "there is no solution".
//!
//! The resolution rule derives `C ∨ D` from `C ∨ x` and `D ∨ ¬x`. It is
//! *sound* (any model of both premises satisfies the resolvent) and
//! *refutation complete* (from every unsatisfiable CNF the empty clause ⊥ can
//! be derived). This crate offers two ways to search for a refutation:
//!
//! - [`saturate`]: add every resolvent, round by round, until ⊥ appears, no
//!   new clause appears (the CNF is satisfiable), or a limit is reached.
//!   On success it returns the refutation as a tree.
//! - [`davis_putnam`]: eliminate variables one at a time, replacing all
//!   clauses on `x` by all their resolvents on `x` (the 1960 Davis–Putnam
//!   procedure), recording how the clause count evolves.

pub mod clause;
pub mod dp;
pub mod saturation;

pub use clause::{Clause, clause_string, literal_name, normalize, resolve};
pub use dp::{DavisPutnam, DpOutcome, DpStep, VarOrder, davis_putnam};
pub use saturation::{Limits, Outcome, Proof, RoundStats, Saturation, Step, saturate};
