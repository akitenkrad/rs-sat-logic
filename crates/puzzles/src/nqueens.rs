//! N-Queens: place `n` queens on an `n × n` board so that no two attack each other.
//!
//! Variable numbering: variable `q(r, c) = r * n + c` (0-based; DIMACS
//! `r * n + c + 1`) is true when a queen stands on row `r`, column `c` (both
//! 0-based). There are no auxiliary variables.
//!
//! Clauses:
//! * every row holds exactly one queen;
//! * every column and every diagonal holds at most one queen (pairwise).
//!
//! "Exactly one per row" already gives `n` queens, so the columns need only
//! "at most one".

use encode::cardinality::amo_pairwise;
use encode::{AmoEncoding, cnf_with_vars, exactly_one};
use oxisat::{Cnf, Lit, Var};

/// An N-Queens instance: just the board size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NQueens {
    pub n: usize,
}

/// A placement: `cols[r]` is the column of the queen on row `r`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Placement {
    pub cols: Vec<usize>,
}

/// Parse an instance: the board size as a single number. `#` starts a comment line.
///
/// ```text
/// # N-Queens board size
/// 8
/// ```
pub fn parse(text: &str) -> Result<NQueens, String> {
    let body: Vec<&str> = text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')).collect();
    match body.as_slice() {
        [line] => match line.parse::<usize>() {
            Ok(n) if (1..64).contains(&n) => Ok(NQueens { n }),
            _ => Err(format!("expected a board size in 1..64, got {line:?}")),
        },
        _ => Err("expected exactly one line with the board size".into()),
    }
}

/// The literal "a queen on (r, c)".
pub fn var(n: usize, r: usize, c: usize) -> Lit {
    Var((r * n + c) as u32).pos_lit()
}

/// The `n²` board variables (the decision variables).
pub fn board_vars(n: usize) -> Vec<Var> {
    encode::first_vars(n * n)
}

/// Encode N-Queens for an `n × n` board.
pub fn encode_n(n: usize) -> Cnf {
    let mut cnf = cnf_with_vars(n * n);
    for r in 0..n {
        let row: Vec<Lit> = (0..n).map(|c| var(n, r, c)).collect();
        exactly_one(&mut cnf, &row, AmoEncoding::Pairwise);
    }
    for c in 0..n {
        let col: Vec<Lit> = (0..n).map(|r| var(n, r, c)).collect();
        amo_pairwise(&mut cnf, &col);
    }
    for diag in diagonals(n) {
        amo_pairwise(&mut cnf, &diag);
    }
    cnf
}

/// Encode an instance (same as [`encode_n`]).
pub fn encode(inst: &NQueens) -> Cnf {
    encode_n(inst.n)
}

/// All diagonals of both directions with at least two squares, as literal lists.
/// A "\" diagonal has constant `r - c`, a "/" diagonal constant `r + c`.
fn diagonals(n: usize) -> Vec<Vec<Lit>> {
    let mut diags = Vec::new();
    for d in 0..2 * n - 1 {
        let mut down = Vec::new(); // r - c = d - (n - 1)
        let mut up = Vec::new(); // r + c = d
        for r in 0..n {
            if let Some(c) = (r + n - 1).checked_sub(d).filter(|&c| c < n) {
                down.push(var(n, r, c));
            }
            if let Some(c) = d.checked_sub(r).filter(|&c| c < n) {
                up.push(var(n, r, c));
            }
        }
        diags.extend([down, up].into_iter().filter(|diag| diag.len() >= 2));
    }
    diags
}

/// Read the queen positions from a model.
pub fn decode(inst: &NQueens, model: &[bool]) -> Placement {
    let n = inst.n;
    let cols = (0..n)
        .map(|r| (0..n).find(|&c| model[var(n, r, c).var().index()]).unwrap_or(usize::MAX))
        .collect();
    Placement { cols }
}

/// Check the placement directly against the rules (no CNF involved).
pub fn verify(inst: &NQueens, sol: &Placement) -> Result<(), String> {
    let n = inst.n;
    if sol.cols.len() != n {
        return Err(format!("expected {n} rows, got {}", sol.cols.len()));
    }
    if let Some(r) = sol.cols.iter().position(|&c| c >= n) {
        return Err(format!("row {r} has no queen"));
    }
    for r1 in 0..n {
        for r2 in r1 + 1..n {
            let (c1, c2) = (sol.cols[r1], sol.cols[r2]);
            if c1 == c2 {
                return Err(format!("rows {r1} and {r2} share column {c1}"));
            }
            if c1.abs_diff(c2) == r2 - r1 {
                return Err(format!("queens on rows {r1} and {r2} share a diagonal"));
            }
        }
    }
    Ok(())
}

/// Draw the board with `Q` for queens and `.` for empty squares.
pub fn render(inst: &NQueens, sol: &Placement) -> String {
    let mut out = String::new();
    for &qc in &sol.cols {
        let row: Vec<&str> = (0..inst.n).map(|c| if c == qc { "Q" } else { "." }).collect();
        out.push_str(&row.join(" "));
        out.push('\n');
    }
    out
}

/// Solve with oxisat.
pub fn solve(inst: &NQueens) -> Option<Placement> {
    encode::solve(&encode(inst)).map(|m| decode(inst, &m))
}

/// Count solutions with blocking clauses on the `n²` board variables, up to `limit`.
pub fn count_solutions(inst: &NQueens, limit: usize) -> usize {
    encode::count_models(&encode(inst), &board_vars(inst.n), limit)
}

/// Count all solutions by SAT: solve, block the answer, repeat until UNSAT.
pub fn count_by_sat(n: usize) -> usize {
    count_solutions(&NQueens { n }, usize::MAX)
}

/// Count all solutions by plain backtracking with bitmasks (for cross-checking).
///
/// `cols`, `down` and `up` mark the squares of the current row attacked along
/// a column and along the two diagonal directions.
pub fn count_by_backtracking(n: usize) -> usize {
    fn place(n: usize, row: usize, cols: u64, down: u64, up: u64) -> usize {
        if row == n {
            return 1;
        }
        let full = (1u64 << n) - 1;
        let mut free = full & !(cols | down | up);
        let mut count = 0;
        while free != 0 {
            let bit = free.isolate_lowest_one();
            free ^= bit;
            count += place(n, row + 1, cols | bit, ((down | bit) << 1) & full, (up | bit) >> 1);
        }
        count
    }
    assert!(n < 64, "board too large for u64 bitmasks");
    place(n, 0, 0, 0, 0)
}

/// Bundled instances from `data/puzzles/nqueens/`.
pub fn instances() -> Vec<(&'static str, NQueens)> {
    [
        ("n8", include_str!("../../../data/puzzles/nqueens/n8.txt")),
        ("n20", include_str!("../../../data/puzzles/nqueens/n20.txt")),
        ("n50", include_str!("../../../data/puzzles/nqueens/n50.txt")),
    ]
    .into_iter()
    .map(|(name, text)| (name, parse(text).expect("bundled instance parses")))
    .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const KNOWN: [usize; 10] = [1, 0, 0, 2, 10, 4, 40, 92, 352, 724];

    #[test]
    fn backtracking_counts_match_known_values() {
        for (i, &want) in KNOWN.iter().enumerate() {
            assert_eq!(count_by_backtracking(i + 1), want, "n = {}", i + 1);
        }
    }

    #[test]
    fn sat_counts_match_known_values() {
        for (i, &want) in KNOWN.iter().enumerate() {
            assert_eq!(count_by_sat(i + 1), want, "n = {}", i + 1);
        }
    }

    #[test]
    fn bundled_instances_solve_and_verify() {
        for (name, inst) in instances() {
            let cnf = encode(&inst);
            let model = encode::solve(&cnf).expect("satisfiable");
            assert!(oxisat::check_model(&cnf, &model).is_ok(), "{name}");
            verify(&inst, &decode(&inst, &model)).unwrap();
        }
        assert!(solve(&NQueens { n: 3 }).is_none());
    }

    #[test]
    fn verify_rejects_attacks() {
        let inst = NQueens { n: 4 };
        assert!(verify(&inst, &Placement { cols: vec![1, 3, 0, 2] }).is_ok());
        assert!(verify(&inst, &Placement { cols: vec![0, 1, 3, 2] }).is_err());
        assert!(verify(&inst, &Placement { cols: vec![0, 2, 0, 3] }).is_err());
    }

    #[test]
    fn parse_accepts_a_size_and_rejects_garbage() {
        assert_eq!(parse("# board\n8\n"), Ok(NQueens { n: 8 }));
        assert!(parse("").is_err());
        assert!(parse("x").is_err());
        assert!(parse("0").is_err());
        assert!(parse("4\n5").is_err());
    }
}
