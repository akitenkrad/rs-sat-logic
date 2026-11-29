//! Encoding combinatorial problems as CNF.
//!
//! - [`cardinality`]: at-least-one, at-most-one (pairwise and sequential
//!   counter) and exactly-one constraints.
//! - [`schur`]: Schur numbers — colour `1..=n` with `k` colours so that no
//!   `a + b = c` is monochromatic — with optional symmetry breaking.
//! - [`vdw`]: van der Waerden numbers W(2, k) — 2-colour `1..=n` with no
//!   monochromatic arithmetic progression of length `k`.
//! - [`colouring`]: graph (map) colouring from an edge list.
//!
//! Every problem also has an independent checker that inspects the
//! combinatorial object directly, never the CNF.

pub mod cardinality;
pub mod colouring;
pub mod schur;
pub mod vdw;

pub use cardinality::{AmoEncoding, at_least_one, at_most_one, exactly_one};
