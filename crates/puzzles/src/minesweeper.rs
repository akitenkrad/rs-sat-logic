//! Minesweeper deduction: which hidden cells are provably safe or mined?
//!
//! Variable `m(cell)` means "this hidden cell holds a mine". A revealed number
//! `k` with hidden neighbours `N` says "exactly `k` of `N` are mines", which
//! is encoded without auxiliary variables:
//!
//! - at most `k`: every `k + 1` cells of `N` contain a safe one;
//! - at least `k`: every `|N| - k + 1` cells of `N` contain a mine.
//!
//! A hidden cell is **provably safe** iff `F ∧ m(cell)` is unsatisfiable, and
//! **provably a mine** iff `F ∧ ¬m(cell)` is. That is entailment, `F ⊨ ¬m(cell)`,
//! decided by refutation — the same question a player answers by reasoning.
//!
//! [`deduce`] asks these questions of one oxisat `Solver`, loaded once with
//! `F`, as `solve_with(&[m(cell)])` and `solve_with(&[¬m(cell)])`: the
//! assumption holds for that call only, so the clause set (and everything the
//! solver has learnt from it) is reused for every cell.
//! [`deduce_brute_force`] decides the same by enumerating mine placements.

use encode::CnfExt;
use oxisat::{Cnf, Lit, SolveResult, Var};
use std::fmt::Write as _;

/// One square of the board.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cell {
    Hidden,
    /// A revealed square showing the number of adjacent mines.
    Revealed(u8),
}

/// A board: `cells[r * cols + c]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Board {
    pub rows: usize,
    pub cols: usize,
    pub cells: Vec<Cell>,
}

/// What can be concluded about a hidden cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Safe,
    Mine,
    /// Both are possible.
    Unknown,
}

impl Board {
    /// Parse rows of `#` (hidden) and digits `0`–`8` (revealed). Spaces are
    /// ignored and `;` starts a comment.
    pub fn parse(text: &str) -> Result<Board, String> {
        let mut rows: Vec<Vec<Cell>> = Vec::new();
        for line in text.lines() {
            let line = line.split(';').next().unwrap();
            let row: Vec<Cell> = line
                .chars()
                .filter(|c| !c.is_whitespace())
                .map(|c| match c {
                    '#' => Ok(Cell::Hidden),
                    '0'..='8' => Ok(Cell::Revealed(c as u8 - b'0')),
                    _ => Err(format!("unexpected character {c:?}")),
                })
                .collect::<Result<_, _>>()?;
            if !row.is_empty() {
                rows.push(row);
            }
        }
        let cols = rows.first().map_or(0, Vec::len);
        if rows.iter().any(|r| r.len() != cols) {
            return Err("rows have different lengths".to_string());
        }
        Ok(Board {
            rows: rows.len(),
            cols,
            cells: rows.concat(),
        })
    }

    pub fn cell(&self, r: usize, c: usize) -> Cell {
        self.cells[r * self.cols + c]
    }

    /// The up to eight squares around `(r, c)`.
    pub fn neighbours(&self, r: usize, c: usize) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        for dr in -1i64..=1 {
            for dc in -1i64..=1 {
                let (nr, nc) = (r as i64 + dr, c as i64 + dc);
                let inside = nr >= 0 && nc >= 0 && nr < self.rows as i64 && nc < self.cols as i64;
                if (dr, dc) != (0, 0) && inside {
                    out.push((nr as usize, nc as usize));
                }
            }
        }
        out
    }

    /// Hidden squares in row-major order; the `i`-th has variable `i` (0-based).
    pub fn hidden(&self) -> Vec<(usize, usize)> {
        (0..self.rows)
            .flat_map(|r| (0..self.cols).map(move |c| (r, c)))
            .filter(|&(r, c)| self.cell(r, c) == Cell::Hidden)
            .collect()
    }

    /// The literal "`(r, c)` holds a mine", if the square is hidden.
    pub fn var(&self, r: usize, c: usize) -> Option<Lit> {
        self.hidden().iter().position(|&p| p == (r, c)).map(mine)
    }
}

/// The literal "the `i`-th hidden square (in [`Board::hidden`] order) holds a mine".
pub fn mine(i: usize) -> Lit {
    Var(i as u32).pos_lit()
}

/// The CNF of all revealed numbers. Variable `i` is `board.hidden()[i]`.
pub fn encode(board: &Board) -> Cnf {
    let hidden = board.hidden();
    let mut cnf = encode::cnf_with_vars(hidden.len());
    let var = |p: (usize, usize)| mine(hidden.iter().position(|&h| h == p).unwrap());
    for r in 0..board.rows {
        for c in 0..board.cols {
            let Cell::Revealed(k) = board.cell(r, c) else { continue };
            let around: Vec<Lit> = board
                .neighbours(r, c)
                .into_iter()
                .filter(|&(nr, nc)| board.cell(nr, nc) == Cell::Hidden)
                .map(var)
                .collect();
            exactly_k(&mut cnf, &around, k as usize);
        }
    }
    cnf
}

/// Exactly `k` of `lits` are true, by forbidding every too-large set of
/// trues and every too-large set of falses.
fn exactly_k(cnf: &mut Cnf, lits: &[Lit], k: usize) {
    if k > lits.len() {
        cnf.add_clause([]); // impossible: the board is inconsistent
        return;
    }
    for subset in subsets(lits, k + 1) {
        cnf.add_clause(subset.iter().map(|&x| !x).collect::<Vec<_>>());
    }
    for subset in subsets(lits, lits.len() - k + 1) {
        cnf.add_clause(subset);
    }
}

/// All `size`-element subsets of `items`, in lexicographic order.
fn subsets<T: Copy>(items: &[T], size: usize) -> Vec<Vec<T>> {
    if size == 0 {
        return vec![vec![]];
    }
    if size > items.len() {
        return vec![];
    }
    let mut with_first: Vec<Vec<T>> = subsets(&items[1..], size - 1);
    for s in &mut with_first {
        s.insert(0, items[0]);
    }
    with_first.extend(subsets(&items[1..], size));
    with_first
}

/// The result of [`deduce_counted`]: one status per hidden cell, and how
/// many times the solver was called.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Deduction {
    pub statuses: Vec<Status>,
    /// Calls of `solve_with` (including the first, assumption-free one).
    pub solve_calls: usize,
    /// The calls that came back UNSAT, i.e. proved a cell safe or mined.
    pub unsat_calls: usize,
}

/// Decide every hidden cell with one oxisat solver (see [`deduce_counted`]).
pub fn deduce(board: &Board) -> Vec<Status> {
    deduce_counted(board).statuses
}

/// Decide every hidden cell with one oxisat `Solver`, loaded once with the
/// board's clauses.
///
/// "Cell `i` is certainly safe" is `F ⊨ ¬m(i)`, decided by
/// `solve_with(&[m(i)])` returning UNSAT; "certainly a mine" likewise with
/// `solve_with(&[¬m(i)])`. Every SAT answer comes with a model, a mine
/// placement that fits the board, and that model already shows for *every*
/// cell one value it can take. So a question is asked only when no model
/// seen so far answers it; at most `1 + 2h` calls for `h` hidden cells.
/// The questions are independent, so the decision heuristic is reset before
/// each (`reset_heuristic`); the learnt clauses are kept.
///
/// Panics if the board is inconsistent (no mine placement fits).
pub fn deduce_counted(board: &Board) -> Deduction {
    let h = board.hidden().len();
    let mut solver = encode::solver_for(&encode(board));
    let (mut can_be_mine, mut can_be_safe) = (vec![false; h], vec![false; h]);
    let record = |model: &[bool], can_be_mine: &mut [bool], can_be_safe: &mut [bool]| {
        for i in 0..h {
            if model[i] { can_be_mine[i] = true } else { can_be_safe[i] = true }
        }
    };
    let mut solve_calls = 1;
    let mut unsat_calls = 0;
    assert_eq!(solver.solve_with(&[]), SolveResult::Sat, "inconsistent board: no mine placement fits");
    record(&encode::model_bools(&solver), &mut can_be_mine, &mut can_be_safe);
    for i in 0..h {
        for assume_mine in [true, false] {
            let known = if assume_mine { can_be_mine[i] } else { can_be_safe[i] };
            if known {
                continue;
            }
            let lit = if assume_mine { mine(i) } else { !mine(i) };
            solve_calls += 1;
            // Independent questions: forget the activities left by the previous one.
            solver.reset_heuristic();
            match solver.solve_with(&[lit]) {
                SolveResult::Sat => record(&encode::model_bools(&solver), &mut can_be_mine, &mut can_be_safe),
                SolveResult::Unsat => unsat_calls += 1,
            }
        }
    }
    let statuses = (0..h).map(|i| status(can_be_mine[i], can_be_safe[i])).collect();
    Deduction {
        statuses,
        solve_calls,
        unsat_calls,
    }
}

fn status(can_be_mine: bool, can_be_safe: bool) -> Status {
    match (can_be_mine, can_be_safe) {
        (true, true) => Status::Unknown,
        (true, false) => Status::Mine,
        (false, true) => Status::Safe,
        (false, false) => panic!("inconsistent board: no mine placement fits"),
    }
}

/// Independent checker: do these mines (one flag per hidden cell, in
/// `board.hidden()` order) agree with every revealed number?
pub fn verify(board: &Board, mines: &[bool]) -> bool {
    let hidden = board.hidden();
    let is_mine = |p: (usize, usize)| hidden.iter().position(|&h| h == p).is_some_and(|i| mines[i]);
    (0..board.rows).all(|r| {
        (0..board.cols).all(|c| match board.cell(r, c) {
            Cell::Hidden => true,
            Cell::Revealed(k) => board.neighbours(r, c).into_iter().filter(|&p| is_mine(p)).count() == k as usize,
        })
    })
}

/// Decide every hidden cell by enumerating all `2^h` mine placements.
pub fn deduce_brute_force(board: &Board) -> Vec<Status> {
    let h = board.hidden().len();
    assert!(h <= 24, "too many hidden cells to enumerate");
    let (mut can_be_mine, mut can_be_safe) = (vec![false; h], vec![false; h]);
    for bits in 0..1u64 << h {
        let mines: Vec<bool> = (0..h).map(|i| bits >> i & 1 == 1).collect();
        if verify(board, &mines) {
            for i in 0..h {
                if mines[i] { can_be_mine[i] = true } else { can_be_safe[i] = true }
            }
        }
    }
    (0..h).map(|i| status(can_be_mine[i], can_be_safe[i])).collect()
}

/// The board with conclusions: digits as given, `*` proven mine, `o` proven
/// safe, `#` undecided.
pub fn render(board: &Board, statuses: &[Status]) -> String {
    let mut out = String::new();
    let mut next = statuses.iter();
    for r in 0..board.rows {
        for c in 0..board.cols {
            let ch = match board.cell(r, c) {
                Cell::Revealed(k) => (b'0' + k) as char,
                Cell::Hidden => match next.next().unwrap() {
                    Status::Safe => 'o',
                    Status::Mine => '*',
                    Status::Unknown => '#',
                },
            };
            write!(out, "{ch}{}", if c + 1 < board.cols { " " } else { "\n" }).unwrap();
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const CORNER: &str = "
        1 # #
        1 # #
        1 1 1";

    #[test]
    fn corner_board() {
        // The bottom-left 1 sees only (1,1): it is the mine, so its other
        // neighbours are safe. The top-right corner touches no number at all.
        let board = Board::parse(CORNER).unwrap();
        let s = deduce(&board);
        assert_eq!(s, deduce_brute_force(&board));
        assert_eq!(s, [Status::Safe, Status::Unknown, Status::Mine, Status::Safe]);
        assert_eq!(render(&board, &s), "1 o #\n1 * o\n1 1 1\n");
        let d = deduce_counted(&board);
        assert_eq!(d.statuses, s);
        // Three decided cells need one UNSAT call each; the open corner none.
        assert_eq!(d.unsat_calls, 3);
        assert!(d.solve_calls <= 1 + 2 * 4);
    }

    #[test]
    fn deductions_are_entailments() {
        // A cell is Safe/Mine exactly when the opposite assumption is UNSAT on
        // a fresh solver too (no reuse of learnt clauses or models).
        let board = Board::parse("# # # #\n1 2 2 1\n0 0 0 0").unwrap();
        let cnf = encode(&board);
        for (i, st) in deduce(&board).into_iter().enumerate() {
            let mut with_mine = cnf.clone();
            with_mine.add_unit(mine(i));
            let mut with_safe = cnf.clone();
            with_safe.add_unit(!mine(i));
            let (m, s) = (encode::solve(&with_mine).is_some(), encode::solve(&with_safe).is_some());
            assert_eq!(st, status(m, s), "cell {i}");
        }
    }

    #[test]
    fn one_two_one_pattern() {
        // Classic 1-2-1 against a wall: mines under the 1s, safe under the 2.
        let board = Board::parse("# # #\n1 2 1\n0 0 0").unwrap();
        let s = deduce(&board);
        assert_eq!(s, [Status::Mine, Status::Safe, Status::Mine]);
        assert_eq!(s, deduce_brute_force(&board));
    }

    #[test]
    fn subsets_are_binomial() {
        let items = [1, 2, 3, 4, 5];
        assert_eq!(subsets(&items, 2).len(), 10);
        assert_eq!(subsets(&items, 0), vec![Vec::<i32>::new()]);
        assert_eq!(subsets(&items, 3)[0], vec![1, 2, 3]);
        assert!(subsets(&items, 6).is_empty());
    }

    /// Random boards built from a hidden mine layout (so they are consistent):
    /// SAT deductions must equal brute-force enumeration.
    #[test]
    fn deductions_match_brute_force_on_random_boards() {
        let mut state = 20_261_129u64;
        let mut next = |n: u64| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) % n
        };
        let (mut decided, mut undecided) = (0, 0);
        for _ in 0..40 {
            let (rows, cols) = (4 + next(2) as usize, 5);
            let mines: Vec<bool> = (0..rows * cols).map(|_| next(100) < 22).collect();
            let cells = (0..rows * cols)
                .map(|i| {
                    let (r, c) = (i / cols, i % cols);
                    // Reveal about half of the safe squares.
                    if mines[i] || next(100) < 50 {
                        return Cell::Hidden;
                    }
                    let board = Board {
                        rows,
                        cols,
                        cells: vec![Cell::Hidden; rows * cols],
                    };
                    let k = board.neighbours(r, c).iter().filter(|&&(a, b)| mines[a * cols + b]).count();
                    Cell::Revealed(k as u8)
                })
                .collect();
            let board = Board { rows, cols, cells };
            if board.hidden().len() > 18 {
                continue;
            }
            let sat = deduce(&board);
            assert_eq!(sat, deduce_brute_force(&board), "{board:?}");
            decided += sat.iter().filter(|&&s| s != Status::Unknown).count();
            undecided += sat.iter().filter(|&&s| s == Status::Unknown).count();
        }
        assert!(decided > 20 && undecided > 20, "{decided} decided, {undecided} undecided");
    }
}
