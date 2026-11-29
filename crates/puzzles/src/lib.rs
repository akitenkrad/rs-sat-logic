//! Named puzzles encoded as SAT and solved with oxisat.
//!
//! oxisat does the solving; this crate encodes each puzzle as an
//! [`oxisat::Cnf`] (with the helpers of the `encode` crate), decodes models
//! back into puzzle solutions, and checks them with verifiers that look at the
//! puzzle directly, never at the CNF. Each module has an instance type,
//! `encode`, `decode`, an independent `verify`, `solve`, usually
//! `count_solutions`, a pretty printer, and its bundled instances.
//!
//! Conventions shared by every module:
//!
//! - `var`-style functions return the *positive literal* ([`oxisat::Lit`]) of
//!   a decision variable; variables are 0-based, so the old DIMACS variable
//!   `v` is `Var(v - 1)`;
//! - decision variables come first (a simple formula of the puzzle
//!   coordinates), auxiliary variables of cardinality encodings after them;
//! - models are `Vec<bool>` indexed by variable: `model[lit.var().index()]`;
//! - solution counts use blocking clauses on the decision variables only
//!   ([`encode::count_models`]).

pub mod kakuro;
pub mod latin_square;
pub mod minesweeper;
pub mod nqueens;
pub mod peg_solitaire;
pub mod star_battle;
pub mod sudoku;
pub mod zebra;
