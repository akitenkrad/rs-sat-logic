//! Quasigroup completion (QCP): fill a partial latin square of order `n` so that
//! every symbol appears exactly once in each row and each column.
//!
//! Symbols are `0..n` internally and `1..=n` in text and pretty-printed output.
//!
//! Variable numbering (rows, columns, symbols all 0-based):
//!
//! ```text
//! x(r, c, s) = (r * n + c) * n + s     "cell (r, c) holds symbol s" (0-based; DIMACS adds 1)
//! ```
//!
//! Clauses (pairwise "exactly one", no auxiliary variables):
//! * each cell holds exactly one symbol;
//! * each symbol appears exactly once in every row and every column;
//! * each given cell is a unit clause.
//!
//! Instances come from [`generate_qcp`]: a random full latin square with a
//! fraction of its cells emptied, so they are satisfiable by construction.
//! Around 42% holes is close to the hard region reported for QCP
//! (Achlioptas, Gomes, Kautz, Selman 2000).

use encode::{AmoEncoding, CnfExt, SplitMix64, cnf_with_vars, exactly_one};
use oxisat::{Cnf, Lit, Var};

/// A partial latin square: `cells[r * order + c]` is a symbol in `0..order` or `None`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LatinSquare {
    pub order: usize,
    pub cells: Vec<Option<u16>>,
}

/// A complete latin square: `values[r * order + c]` in `0..order`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Square {
    pub values: Vec<u16>,
}

impl LatinSquare {
    /// Number of empty cells.
    pub fn num_holes(&self) -> usize {
        self.cells.iter().filter(|c| c.is_none()).count()
    }
}

/// Parse a partial square: one row per line, whitespace-separated symbols
/// `1..=n`, `.` for a hole. `#` starts a comment line. The order is the number of rows.
///
/// ```text
/// 1 . 3
/// . 3 1
/// 3 1 .
/// ```
pub fn parse(text: &str) -> Result<LatinSquare, String> {
    let rows: Vec<Vec<&str>> = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| l.split_whitespace().collect())
        .collect();
    let n = rows.len();
    if n == 0 || n > u16::MAX as usize {
        return Err("expected at least one row".into());
    }
    let mut cells = Vec::with_capacity(n * n);
    for (r, row) in rows.iter().enumerate() {
        if row.len() != n {
            return Err(format!("row {} has {} cells, expected {n}", r + 1, row.len()));
        }
        for tok in row {
            cells.push(match *tok {
                "." => None,
                _ => match tok.parse::<usize>() {
                    Ok(s) if (1..=n).contains(&s) => Some((s - 1) as u16),
                    _ => return Err(format!("bad cell {tok:?} (expected 1..={n} or '.')")),
                },
            });
        }
    }
    Ok(LatinSquare { order: n, cells })
}

/// Format a partial square in the text format accepted by [`parse`].
pub fn to_text(inst: &LatinSquare) -> String {
    let n = inst.order;
    let mut out = String::new();
    for r in 0..n {
        let row: Vec<String> = (0..n)
            .map(|c| inst.cells[r * n + c].map_or(".".into(), |s| (s + 1).to_string()))
            .collect();
        out.push_str(&row.join(" "));
        out.push('\n');
    }
    out
}

/// The literal "cell (r, c) holds symbol s".
pub fn var(n: usize, r: usize, c: usize, s: usize) -> Lit {
    Var(((r * n + c) * n + s) as u32).pos_lit()
}

/// Encode the completion problem.
pub fn encode(inst: &LatinSquare) -> Cnf {
    let n = inst.order;
    let mut cnf = cnf_with_vars(n * n * n);
    for i in 0..n {
        for j in 0..n {
            let in_cell: Vec<Lit> = (0..n).map(|s| var(n, i, j, s)).collect();
            let in_row: Vec<Lit> = (0..n).map(|c| var(n, i, c, j)).collect();
            let in_col: Vec<Lit> = (0..n).map(|r| var(n, r, i, j)).collect();
            exactly_one(&mut cnf, &in_cell, AmoEncoding::Pairwise); // cell (i, j)
            exactly_one(&mut cnf, &in_row, AmoEncoding::Pairwise); // symbol j in row i
            exactly_one(&mut cnf, &in_col, AmoEncoding::Pairwise); // symbol j in column i
        }
    }
    for (i, cell) in inst.cells.iter().enumerate() {
        if let Some(s) = cell {
            cnf.add_unit(var(n, i / n, i % n, *s as usize));
        }
    }
    cnf
}

/// Read the symbol of each cell from a model.
pub fn decode(inst: &LatinSquare, model: &[bool]) -> Square {
    let n = inst.order;
    let values = (0..n * n)
        .map(|i| (0..n).find(|&s| model[var(n, i / n, i % n, s).var().index()]).unwrap_or(n) as u16)
        .collect();
    Square { values }
}

/// Check directly: symbols in range, givens kept, no repeats in any row or column.
pub fn verify(inst: &LatinSquare, sol: &Square) -> Result<(), String> {
    let n = inst.order;
    if sol.values.len() != n * n {
        return Err(format!("square has {} cells, expected {}", sol.values.len(), n * n));
    }
    for (i, (&v, given)) in sol.values.iter().zip(&inst.cells).enumerate() {
        if v as usize >= n {
            return Err(format!("cell ({}, {}) holds {v}", i / n, i % n));
        }
        if given.is_some_and(|g| g != v) {
            return Err(format!("cell ({}, {}) changes its given", i / n, i % n));
        }
    }
    for i in 0..n {
        let mut in_row = vec![false; n];
        let mut in_col = vec![false; n];
        for j in 0..n {
            if std::mem::replace(&mut in_row[sol.values[i * n + j] as usize], true) {
                return Err(format!("row {i} repeats a symbol"));
            }
            if std::mem::replace(&mut in_col[sol.values[j * n + i] as usize], true) {
                return Err(format!("column {i} repeats a symbol"));
            }
        }
    }
    Ok(())
}

fn draw(n: usize, cell: impl Fn(usize) -> Option<u16>) -> String {
    let width = n.to_string().len();
    let mut out = String::new();
    for r in 0..n {
        let row: Vec<String> = (0..n)
            .map(|c| format!("{:>width$}", cell(r * n + c).map_or(".".into(), |s| (s + 1).to_string())))
            .collect();
        out.push_str(&row.join(" "));
        out.push('\n');
    }
    out
}

/// Pretty-print the completed square (symbols `1..=n`).
pub fn render(inst: &LatinSquare, sol: &Square) -> String {
    draw(inst.order, |i| Some(sol.values[i]))
}

/// Pretty-print the partial square with `.` for holes.
pub fn render_instance(inst: &LatinSquare) -> String {
    draw(inst.order, |i| inst.cells[i])
}

/// Solve with oxisat.
pub fn solve(inst: &LatinSquare) -> Option<Square> {
    encode::solve(&encode(inst)).map(|m| decode(inst, &m))
}

/// Count completions (up to `limit`) with blocking clauses on the `x` variables.
pub fn count_solutions(inst: &LatinSquare, limit: usize) -> usize {
    let n = inst.order;
    encode::count_models(&encode(inst), &encode::first_vars(n * n * n), limit)
}

/// A random latin square by the Jacobson–Matthews Markov chain (1996).
///
/// The square is kept as its *incidence cube* `cube[r][c][s] ∈ {-1, 0, 1}`
/// (1 = "cell (r, c) holds s"), whose every line sums to 1. One step picks a
/// cell of value 0 (or the unique −1 cell of an "improper" cube), adds 1 to
/// four corners of a 2×2×2 sub-cube and subtracts 1 from the other four.
/// Starting from the cyclic square `(r + c) mod n` and running `n³` steps
/// (then until the cube is proper again) gives an approximately uniform sample.
pub fn jacobson_matthews(order: usize, rng: &mut SplitMix64) -> Square {
    let n = order;
    let idx = |r: usize, c: usize, s: usize| (r * n + c) * n + s;
    let mut cube = vec![0i8; n * n * n];
    for r in 0..n {
        for c in 0..n {
            cube[idx(r, c, (r + c) % n)] = 1;
        }
    }
    if n < 2 {
        return Square { values: vec![0; n * n] };
    }
    let mut improper: Option<(usize, usize, usize)> = None;
    let mut steps = 0;
    while steps < n * n * n || improper.is_some() {
        let (r, c, s) = improper.unwrap_or_else(|| {
            loop {
                let (r, c, s) = (rng.below(n), rng.below(n), rng.below(n));
                if cube[idx(r, c, s)] == 0 {
                    break (r, c, s);
                }
            }
        });
        // Pick one of the "1" entries on each line through (r, c, s): there is
        // one in a proper cube and two in the improper case.
        let mut pick = |line: &dyn Fn(usize) -> usize| {
            let ones: Vec<usize> = (0..n).filter(|&k| cube[line(k)] == 1).collect();
            ones[rng.below(ones.len())]
        };
        let s1 = pick(&|k| idx(r, c, k));
        let r1 = pick(&|k| idx(k, c, s));
        let c1 = pick(&|k| idx(r, k, s));
        for (cell, delta) in [
            (idx(r, c, s), 1),
            (idx(r, c1, s1), 1),
            (idx(r1, c, s1), 1),
            (idx(r1, c1, s), 1),
            (idx(r, c, s1), -1),
            (idx(r, c1, s), -1),
            (idx(r1, c, s), -1),
            (idx(r1, c1, s1), -1),
        ] {
            cube[cell] += delta;
        }
        improper = (cube[idx(r1, c1, s1)] == -1).then_some((r1, c1, s1));
        steps += 1;
    }
    let values = (0..n * n)
        .map(|i| (0..n).find(|&s| cube[i * n + s] == 1).expect("proper cube") as u16)
        .collect();
    Square { values }
}

/// A QCP instance: a Jacobson–Matthews random latin square of the given order
/// with `round(hole_fraction · order²)` randomly chosen cells emptied.
pub fn generate_qcp(order: usize, hole_fraction: f64, seed: u64) -> LatinSquare {
    let mut rng = SplitMix64::new(seed);
    let full = jacobson_matthews(order, &mut rng);
    let cells_total = order * order;
    let holes = ((hole_fraction.clamp(0.0, 1.0) * cells_total as f64).round() as usize).min(cells_total);
    let mut cells: Vec<Option<u16>> = full.values.iter().map(|&v| Some(v)).collect();
    for i in rng.permutation(cells_total).into_iter().take(holes) {
        cells[i] = None;
    }
    LatinSquare { order, cells }
}

/// The CNF of `generate_qcp(order, hole_fraction, seed)`, without any files
/// (for experiments over many seeds).
pub fn qcp_cnf(order: usize, hole_fraction: f64, seed: u64) -> Cnf {
    encode(&generate_qcp(order, hole_fraction, seed))
}

/// (name, order, hole fraction, seed) of each bundled file.
pub const BUNDLED: [(&str, usize, f64, u64); 4] = [
    ("qcp-10-42-s1", 10, 0.42, 1),
    ("qcp-20-42-s1", 20, 0.42, 1),
    ("qcp-25-42-s1", 25, 0.42, 1),
    ("qcp-30-42-s1", 30, 0.42, 1),
];

/// Bundled instances from `data/puzzles/latin_square/`.
pub fn instances() -> Vec<(&'static str, LatinSquare)> {
    [
        ("qcp-10-42-s1", include_str!("../../../data/puzzles/latin_square/qcp-10-42-s1.txt")),
        ("qcp-20-42-s1", include_str!("../../../data/puzzles/latin_square/qcp-20-42-s1.txt")),
        ("qcp-25-42-s1", include_str!("../../../data/puzzles/latin_square/qcp-25-42-s1.txt")),
        ("qcp-30-42-s1", include_str!("../../../data/puzzles/latin_square/qcp-30-42-s1.txt")),
    ]
    .into_iter()
    .map(|(name, text)| (name, parse(text).expect("bundled instance parses")))
    .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn full(order: usize, seed: u64) -> (LatinSquare, Square) {
        let sq = jacobson_matthews(order, &mut SplitMix64::new(seed));
        (
            LatinSquare {
                order,
                cells: vec![None; order * order],
            },
            sq,
        )
    }

    #[test]
    fn jacobson_matthews_gives_latin_squares() {
        for order in 1..=12 {
            let (empty, sq) = full(order, order as u64);
            verify(&empty, &sq).unwrap();
        }
    }

    #[test]
    fn jacobson_matthews_leaves_the_cyclic_square() {
        let (_, sq) = full(8, 5);
        let cyclic: Vec<u16> = (0..64).map(|i| ((i / 8 + i % 8) % 8) as u16).collect();
        assert_ne!(sq.values, cyclic);
    }

    #[test]
    fn generator_removes_the_requested_fraction() {
        let inst = generate_qcp(10, 0.42, 9);
        assert_eq!(inst.num_holes(), 42);
        assert_eq!(generate_qcp(10, 0.42, 9), inst);
    }

    #[test]
    fn bundled_files_match_the_generator() {
        let all = instances();
        for (name, order, frac, seed) in BUNDLED {
            let bundled = &all.iter().find(|(n, _)| *n == name).unwrap().1;
            assert_eq!(bundled, &generate_qcp(order, frac, seed), "{name}");
        }
    }

    #[test]
    fn small_instances_solve_and_verify() {
        for seed in 0..5 {
            let inst = generate_qcp(8, 0.42, seed);
            let cnf = encode(&inst);
            let model = encode::solve(&cnf).expect("satisfiable by construction");
            assert!(oxisat::check_model(&cnf, &model).is_ok());
            verify(&inst, &decode(&inst, &model)).unwrap();
        }
    }

    #[test]
    fn bundled_instances_solve_and_verify() {
        for (name, inst) in instances() {
            let cnf = encode(&inst);
            let model = encode::solve(&cnf).expect("satisfiable by construction");
            assert!(oxisat::check_model(&cnf, &model).is_ok(), "{name}");
            verify(&inst, &decode(&inst, &model)).unwrap();
        }
    }

    #[test]
    fn verify_and_parse_reject_bad_input() {
        let inst = parse("1 2\n2 .").unwrap();
        assert!(verify(&inst, &Square { values: vec![0, 1, 1, 0] }).is_ok());
        assert!(verify(&inst, &Square { values: vec![0, 1, 0, 1] }).is_err());
        assert!(parse("").is_err());
        assert!(parse("1 2\n2").is_err());
        assert!(parse("1 3\n2 1").is_err());
        assert_eq!(parse(&to_text(&inst)).unwrap(), inst);
    }
}
