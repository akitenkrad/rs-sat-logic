//! Propositional logic: syntax, semantics and normal forms.
//!
//! - [`formula`]: the inductive definition of formulas and functions defined by
//!   structural recursion (depth, size, subformulas, variables).
//! - [`semantics`]: valuations, evaluation, satisfiability and validity by
//!   enumerating every valuation (truth tables).
//! - [`cnf`]: conversion to CNF, both by distribution (logically equivalent,
//!   possibly exponential) and by the Tseitin transformation (equisatisfiable,
//!   linear).
//! - [`parse`]: a small text syntax such as `A -> (B & ~C)`.
//! - [`random`]: a tiny deterministic PRNG and random formulas for tests.

pub mod cnf;
pub mod formula;
pub mod parse;
pub mod random;
pub mod semantics;

pub use cnf::{NaiveCnf, Tseitin, naive_cnf, tseitin};
pub use formula::{Formula, and, and_all, iff, implies, not, or, or_all, var};
pub use parse::{ParseError, parse};
pub use semantics::{Valuation, all_valuations, entails, equivalent, is_satisfiable, is_valid, models};
