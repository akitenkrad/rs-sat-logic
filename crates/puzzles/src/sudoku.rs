//! Sudoku of any box size `b`: an `n × n` grid with `n = b²` (9×9, 16×16, 25×25).
//!
//! Variable numbering (rows, columns 0-based; digits `d = 1..=n`):
//!
//! ```text
//! x(r, c, d) = (r * n + c) * n + (d - 1)     "cell (r, c) holds digit d"
//! ```
//!
//! (0-based; DIMACS adds 1), so a 9×9 Sudoku uses variables `0..729`. Clauses (all "exactly one" are
//! pairwise, no auxiliary variables):
//! * each cell holds exactly one digit;
//! * each digit appears exactly once in every row, every column and every box;
//! * each given is a unit clause `x(r, c, d)`.
//!
//! The row/column/box "exactly once" clauses are redundant in theory
//! ("at most once" would suffice), but they let unit propagation find
//! *hidden singles*, which is what makes easy puzzles solvable without guessing.

use encode::{AmoEncoding, CnfExt, SplitMix64, cnf_with_vars, exactly_one};
use oxisat::{Cnf, Lit, Var};

/// A Sudoku puzzle: `cells[r * n + c]` is a given digit or `None`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sudoku {
    pub box_size: usize,
    pub cells: Vec<Option<u8>>,
}

/// A filled grid: `values[r * n + c]` in `1..=n`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Grid {
    pub values: Vec<u8>,
}

impl Sudoku {
    /// Side length `n = box_size²`.
    pub fn side(&self) -> usize {
        self.box_size * self.box_size
    }

    /// Number of given cells.
    pub fn num_givens(&self) -> usize {
        self.cells.iter().filter(|c| c.is_some()).count()
    }
}

/// Parse a puzzle. Lines starting with `#` are comments.
///
/// 9×9 (or 4×4): one row per line, digits and `.` (or `0`) for empty cells.
///
/// ```text
/// 53..7....
/// 6..195...
/// ...
/// ```
///
/// Larger grids: whitespace-separated numbers per row, `.` or `0` for empty.
///
/// ```text
/// 1 . 12 . 5 ...
/// ```
pub fn parse(text: &str) -> Result<Sudoku, String> {
    let rows: Vec<Vec<&str>> = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(split_row)
        .collect();
    let n = rows.len();
    let box_size = (1..=n).find(|b| b * b >= n).unwrap_or(0);
    if box_size < 2 || box_size * box_size != n {
        return Err(format!("{n} rows is not a square side of at least 4"));
    }
    let mut cells = Vec::with_capacity(n * n);
    for (r, row) in rows.iter().enumerate() {
        if row.len() != n {
            return Err(format!("row {} has {} cells, expected {n}", r + 1, row.len()));
        }
        for tok in row {
            cells.push(parse_cell(tok, n)?);
        }
    }
    Ok(Sudoku { box_size, cells })
}

/// A row with whitespace is split into tokens, otherwise into characters.
fn split_row(line: &str) -> Vec<&str> {
    let tokens: Vec<&str> = line.split_whitespace().collect();
    if tokens.len() > 1 {
        return tokens;
    }
    line.char_indices().map(|(i, ch)| &line[i..i + ch.len_utf8()]).collect()
}

fn parse_cell(tok: &str, n: usize) -> Result<Option<u8>, String> {
    if tok == "." || tok == "0" {
        return Ok(None);
    }
    match tok.parse::<usize>() {
        Ok(d) if (1..=n).contains(&d) => Ok(Some(d as u8)),
        _ => Err(format!("bad cell {tok:?} (expected 1..={n}, '.' or '0')")),
    }
}

/// The literal "cell (r, c) holds digit d" (`d` in `1..=n`) in an `n × n` grid.
pub fn var(n: usize, r: usize, c: usize, d: usize) -> Lit {
    Var(((r * n + c) * n + d - 1) as u32).pos_lit()
}

/// The cells of every row, column and box ("units"), as lists of `(r, c)`.
pub fn units(box_size: usize) -> Vec<Vec<(usize, usize)>> {
    let n = box_size * box_size;
    let mut units = Vec::with_capacity(3 * n);
    for i in 0..n {
        units.push((0..n).map(|j| (i, j)).collect());
        units.push((0..n).map(|j| (j, i)).collect());
        let (r0, c0) = (i / box_size * box_size, i % box_size * box_size);
        units.push((0..n).map(|j| (r0 + j / box_size, c0 + j % box_size)).collect());
    }
    units
}

/// The Sudoku rules for an empty `n × n` grid, without givens.
fn encode_rules(box_size: usize) -> Cnf {
    let n = box_size * box_size;
    let mut cnf = cnf_with_vars(n * n * n);
    for r in 0..n {
        for c in 0..n {
            let digits: Vec<Lit> = (1..=n).map(|d| var(n, r, c, d)).collect();
            exactly_one(&mut cnf, &digits, AmoEncoding::Pairwise);
        }
    }
    for unit in units(box_size) {
        for d in 1..=n {
            let places: Vec<Lit> = unit.iter().map(|&(r, c)| var(n, r, c, d)).collect();
            exactly_one(&mut cnf, &places, AmoEncoding::Pairwise);
        }
    }
    cnf
}

/// Encode the puzzle: the rules plus one unit clause per given.
pub fn encode(inst: &Sudoku) -> Cnf {
    let n = inst.side();
    let mut cnf = encode_rules(inst.box_size);
    for (i, cell) in inst.cells.iter().enumerate() {
        if let Some(d) = cell {
            cnf.add_unit(var(n, i / n, i % n, *d as usize));
        }
    }
    cnf
}

/// Read the digit of each cell from a model.
pub fn decode(inst: &Sudoku, model: &[bool]) -> Grid {
    let n = inst.side();
    let values = (0..n * n)
        .map(|i| (1..=n).find(|&d| model[var(n, i / n, i % n, d).var().index()]).unwrap_or(0) as u8)
        .collect();
    Grid { values }
}

/// Check the grid directly: digits in range, givens kept, every unit a permutation.
pub fn verify(inst: &Sudoku, sol: &Grid) -> Result<(), String> {
    let n = inst.side();
    if sol.values.len() != n * n {
        return Err(format!("grid has {} cells, expected {}", sol.values.len(), n * n));
    }
    for (i, (&v, given)) in sol.values.iter().zip(&inst.cells).enumerate() {
        if v == 0 || v as usize > n {
            return Err(format!("cell ({}, {}) holds {v}", i / n, i % n));
        }
        if let Some(g) = given
            && *g != v
        {
            return Err(format!("cell ({}, {}) changes given {g} to {v}", i / n, i % n));
        }
    }
    for unit in units(inst.box_size) {
        let mut seen = vec![false; n + 1];
        for &(r, c) in &unit {
            let v = sol.values[r * n + c] as usize;
            if std::mem::replace(&mut seen[v], true) {
                return Err(format!("digit {v} repeats in the unit containing ({r}, {c})"));
            }
        }
    }
    Ok(())
}

/// Draw a grid of optional digits with box separators.
fn draw(box_size: usize, cell: impl Fn(usize) -> Option<u8>) -> String {
    let n = box_size * box_size;
    let width = if n > 9 { 2 } else { 1 };
    let segment = "-".repeat((width + 1) * box_size + 1);
    let rule = format!("+{}+\n", vec![segment; box_size].join("+"));
    let mut out = rule.clone();
    for r in 0..n {
        out.push('|');
        for c in 0..n {
            let text = cell(r * n + c).map_or(".".to_string(), |d| d.to_string());
            out.push_str(&format!(" {text:>width$}"));
            if c % box_size == box_size - 1 {
                out.push_str(" |");
            }
        }
        out.push('\n');
        if r % box_size == box_size - 1 {
            out.push_str(&rule);
        }
    }
    out
}

/// Pretty-print the solved grid.
pub fn render(inst: &Sudoku, sol: &Grid) -> String {
    draw(inst.box_size, |i| Some(sol.values[i]))
}

/// Pretty-print the puzzle with `.` for empty cells.
pub fn render_instance(inst: &Sudoku) -> String {
    draw(inst.box_size, |i| inst.cells[i])
}

/// Solve with oxisat.
pub fn solve(inst: &Sudoku) -> Option<Grid> {
    encode::solve(&encode(inst)).map(|m| decode(inst, &m))
}

/// The `n³` cell–digit variables (the decision variables).
pub fn cell_vars(inst: &Sudoku) -> Vec<Var> {
    let n = inst.side();
    encode::first_vars(n * n * n)
}

/// Count solutions (up to `limit`) with blocking clauses on the `x` variables.
pub fn count_solutions(inst: &Sudoku, limit: usize) -> usize {
    encode::count_models(&encode(inst), &cell_vars(inst), limit)
}

/// True when unit propagation alone (no decisions) fills every cell
/// ([`encode::brute::propagate_units`], independent of oxisat).
pub fn solvable_by_propagation(inst: &Sudoku) -> bool {
    let n = inst.side();
    match encode::brute::propagate_units(&encode(inst)) {
        None => false,
        Some(value) => (0..n * n).all(|i| (1..=n).any(|d| value[var(n, i / n, i % n, d).var().index()] == Some(true))),
    }
}

/// A random full grid: the pattern grid `(b·(r mod b) + ⌊r/b⌋ + c) mod n`
/// shuffled by validity-preserving permutations (rows inside a band, bands,
/// columns inside a stack, stacks, digits).
pub fn random_full_grid(box_size: usize, rng: &mut SplitMix64) -> Grid {
    let (b, n) = (box_size, box_size * box_size);
    let shuffled_lines = |rng: &mut SplitMix64| -> Vec<usize> {
        let bands = rng.permutation(b);
        bands
            .iter()
            .flat_map(|&band| rng.permutation(b).into_iter().map(move |k| band * b + k))
            .collect()
    };
    let rows = shuffled_lines(rng);
    let cols = shuffled_lines(rng);
    let digits = rng.permutation(n);
    let values = (0..n * n)
        .map(|i| {
            let (r, c) = (rows[i / n], cols[i % n]);
            digits[(b * (r % b) + r / b + c) % n] as u8 + 1
        })
        .collect();
    Grid { values }
}

/// Generate a puzzle: take a random full grid, then visit the cells in a random
/// order and empty each one, stopping at `target_givens`.
///
/// With `require_unique`, a cell is emptied only if the solution stays unique.
/// Because the puzzle before the removal had exactly one solution `S`, any other
/// solution after emptying cell `(r, c)` must differ from `S` *at* `(r, c)`;
/// so one SAT call on "puzzle + `¬x(r, c, S[r][c])`" decides uniqueness
/// (UNSAT = still unique). The result may keep more givens than the target
/// when no further cell can be removed.
pub fn generate(box_size: usize, seed: u64, target_givens: usize, require_unique: bool) -> Sudoku {
    let mut rng = SplitMix64::new(seed);
    let full = random_full_grid(box_size, &mut rng);
    let n = box_size * box_size;
    let mut puzzle = Sudoku {
        box_size,
        cells: full.values.iter().map(|&v| Some(v)).collect(),
    };
    let mut givens = n * n;
    for i in rng.permutation(n * n) {
        if givens <= target_givens {
            break;
        }
        let value = puzzle.cells[i].take().expect("still a given");
        if require_unique && has_other_solution(&puzzle, i, value) {
            puzzle.cells[i] = Some(value);
        } else {
            givens -= 1;
        }
    }
    puzzle
}

/// Does `inst` have a solution with a digit other than `value` in cell `i`?
fn has_other_solution(inst: &Sudoku, i: usize, value: u8) -> bool {
    let n = inst.side();
    let mut cnf = encode(inst);
    cnf.add_unit(!var(n, i / n, i % n, value as usize));
    encode::solve(&cnf).is_some()
}

/// Bundled instances from `data/puzzles/sudoku/` (each file's header says how
/// it was generated and whether it is unique).
pub fn instances() -> Vec<(&'static str, Sudoku)> {
    [
        ("9x9-01-easy", include_str!("../../../data/puzzles/sudoku/9x9-01-easy.txt")),
        ("9x9-02-medium", include_str!("../../../data/puzzles/sudoku/9x9-02-medium.txt")),
        ("9x9-03-hard", include_str!("../../../data/puzzles/sudoku/9x9-03-hard.txt")),
        ("9x9-04-hard", include_str!("../../../data/puzzles/sudoku/9x9-04-hard.txt")),
        ("16x16-01", include_str!("../../../data/puzzles/sudoku/16x16-01.txt")),
        ("25x25-01", include_str!("../../../data/puzzles/sudoku/25x25-01.txt")),
    ]
    .into_iter()
    .map(|(name, text)| (name, parse(text).expect("bundled instance parses")))
    .collect()
}

/// Format a puzzle in the text format accepted by [`parse`].
pub fn to_text(inst: &Sudoku) -> String {
    let n = inst.side();
    let mut out = String::new();
    for r in 0..n {
        let cells: Vec<String> = (0..n).map(|c| inst.cells[r * n + c].map_or(".".into(), |d| d.to_string())).collect();
        out.push_str(&if n <= 9 { cells.concat() } else { cells.join(" ") });
        out.push('\n');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (name, box size, seed, target givens, unique) used to create the bundled files.
    const RECIPES: [(&str, usize, u64, usize, bool); 6] = [
        ("9x9-01-easy", 3, 101, 40, true),
        ("9x9-02-medium", 3, 202, 30, true),
        ("9x9-03-hard", 3, 303, 22, true),
        ("9x9-04-hard", 3, 505, 22, true),
        ("16x16-01", 4, 1601, 0, true),
        ("25x25-01", 5, 2501, 0, true),
    ];

    #[test]
    fn parse_rejects_malformed_input() {
        assert!(parse("").is_err());
        assert!(parse("123\n456\n789").is_err());
        let mut rows = ["........."; 9];
        assert!(parse(&rows.join("\n")).is_ok());
        rows[0] = "........";
        assert!(parse(&rows.join("\n")).is_err());
        rows[0] = "....x....";
        assert!(parse(&rows.join("\n")).is_err());
    }

    #[test]
    fn to_text_round_trips() {
        for (_, inst) in instances() {
            assert_eq!(parse(&to_text(&inst)).unwrap(), inst);
        }
    }

    #[test]
    fn random_full_grids_are_valid() {
        let mut rng = SplitMix64::new(7);
        for b in 2..=5 {
            let grid = random_full_grid(b, &mut rng);
            let empty = Sudoku {
                box_size: b,
                cells: vec![None; b.pow(4)],
            };
            verify(&empty, &grid).unwrap();
        }
    }

    #[test]
    fn verify_rejects_a_broken_grid() {
        let mut rng = SplitMix64::new(3);
        let mut grid = random_full_grid(3, &mut rng);
        let empty = Sudoku {
            box_size: 3,
            cells: vec![None; 81],
        };
        grid.values.swap(0, 1);
        assert!(verify(&empty, &grid).is_err());
    }

    #[test]
    fn bundled_9x9_instances_are_unique_and_verify() {
        for (name, inst) in instances().into_iter().filter(|(_, s)| s.box_size == 3) {
            let cnf = encode(&inst);
            let model = encode::solve(&cnf).expect("satisfiable");
            assert!(oxisat::check_model(&cnf, &model).is_ok(), "{name}");
            verify(&inst, &decode(&inst, &model)).unwrap();
            assert_eq!(count_solutions(&inst, 2), 1, "{name} must be unique");
        }
    }

    #[test]
    fn easy_puzzle_needs_no_guessing_and_hard_ones_do() {
        let all = instances();
        let get = |name: &str| &all.iter().find(|(n, _)| *n == name).unwrap().1;
        assert!(solvable_by_propagation(get("9x9-01-easy")));
        assert!(!solvable_by_propagation(get("9x9-03-hard")));
        assert!(!solvable_by_propagation(get("9x9-04-hard")));
    }

    #[test]
    fn large_bundled_instances_solve_and_verify() {
        for (name, inst) in instances().into_iter().filter(|(_, s)| s.box_size > 3) {
            let cnf = encode(&inst);
            let model = encode::solve(&cnf).expect("satisfiable");
            assert!(oxisat::check_model(&cnf, &model).is_ok(), "{name}");
            verify(&inst, &decode(&inst, &model)).unwrap();
        }
    }

    #[test]
    fn large_bundled_instances_are_unique() {
        for (name, inst) in instances().into_iter().filter(|(_, s)| s.box_size > 3) {
            assert_eq!(count_solutions(&inst, 2), 1, "{name} must be unique");
        }
    }

    #[test]
    #[ignore = "regenerates every bundled file; run with --release -- --ignored"]
    fn bundled_files_match_their_recipes() {
        let all = instances();
        for (name, b, seed, target, unique) in RECIPES {
            let generated = generate(b, seed, target, unique);
            let bundled = &all.iter().find(|(n, _)| *n == name).unwrap().1;
            assert_eq!(&generated, bundled, "{name}");
        }
    }
}
