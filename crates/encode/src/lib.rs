//! Encoding problems as CNF for oxisat.
//!
//! The formula type, the DIMACS parser and the model checker come from oxisat
//! ([`oxisat::Cnf`], [`oxisat::dimacs`], [`oxisat::check_model`]). This crate adds
//! only what oxisat does not have:
//!
//! - [`cnf`]: handing out variables and collecting clauses ([`CnfExt`]), and
//!   writing DIMACS ([`to_dimacs_string`], [`write_dimacs`]);
//! - [`solve`]: loading a [`Cnf`](oxisat::Cnf) into an oxisat `Solver`, reading
//!   the model back, and enumerating models with blocking clauses;
//! - [`brute`]: brute-force deciding and counting, independent of oxisat;
//! - [`cardinality`]: at-least-one, at-most-one (pairwise and sequential
//!   counter), exactly-one and at-most-`k`;
//! - [`schur`], [`vdw`], [`ramsey`], [`colouring`]: Schur numbers, van der
//!   Waerden numbers, Ramsey numbers and the pigeonhole principle, map colouring;
//! - [`rng`]: a small deterministic PRNG and random 3-SAT.
//!
//! Every problem also has an independent checker that inspects the
//! combinatorial object directly, never the CNF.

pub mod brute;
pub mod cardinality;
pub mod cnf;
pub mod colouring;
pub mod ramsey;
pub mod rng;
pub mod schur;
pub mod solve;
pub mod vdw;

pub use cardinality::{AmoEncoding, at_least_k, at_least_one, at_most_k, at_most_one, exactly_k, exactly_one};
pub use cnf::{CnfExt, cnf_from_dimacs, cnf_with_vars, dimacs_lit, lit_name, to_dimacs_string, write_dimacs};
pub use rng::SplitMix64;
pub use solve::{count_models, enumerate_models, first_vars, load, model_bools, solve, solver_for};
