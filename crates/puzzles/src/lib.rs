//! Named puzzles encoded as SAT: each module has an instance type, `encode`,
//! `decode`, an independent `verify`, and a pretty printer.

pub mod cnf_util;
pub mod kakuro;
pub mod latin_square;
pub mod minesweeper;
pub mod nonogram;
pub mod nqueens;
pub mod peg_solitaire;
pub mod star_battle;
pub mod sudoku;
pub mod zebra;
