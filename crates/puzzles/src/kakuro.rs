//! Kakuro: write a digit 1–9 in every white cell so that each horizontal and
//! vertical *run* of white cells adds up to its clue and has no repeated digit.
//!
//! **Variables.** White cells are numbered `k = 0, 1, ...` in row-major order.
//!
//! ```text
//! x(k, d) = 9 * k + d - 1      d = 1..=9     "white cell k holds digit d" (0-based)
//! y(run, j)  (allocated after all x)          "run uses the j-th digit set"
//! ```
//!
//! **Clauses.**
//! * each white cell holds exactly one digit;
//! * all-different: each digit at most once per run;
//! * sum, by the *combinations* idea that players use: list every set of
//!   `len` distinct digits that adds up to the clue (`sum 4 in 2` = {1, 3}),
//!   choose exactly one set per run (`y`), and require every cell of the run to
//!   take a digit from the chosen set: `y(run, j) → ⋁ {x(k, d) | d ∈ set_j}`.
//!   With all-different, the run is then a permutation of the set.
//! * channelling (redundant, helps propagation):
//!   `x(k, d) → ⋁ {y(run, j) | d ∈ set_j}`.

use encode::cardinality::amo_pairwise;
use encode::{AmoEncoding, CnfExt, SplitMix64, cnf_with_vars, exactly_one};
use oxisat::{Cnf, Lit, SolveResult, Var};

/// One square of the grid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cell {
    /// A black square, optionally carrying the sum of the run below / to the right.
    Block { down: Option<u32>, right: Option<u32> },
    /// A square to fill with a digit.
    White,
}

/// A Kakuro grid, `cells[r * width + c]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Kakuro {
    pub width: usize,
    pub height: usize,
    pub cells: Vec<Cell>,
}

/// A run of white cells (grid indices) with its clue.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Run {
    pub sum: u32,
    pub cells: Vec<usize>,
}

/// A filled grid: `values[i]` is the digit of grid square `i` (0 for blocks).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Digits {
    pub values: Vec<u8>,
}

/// Parse a grid: one row per line, whitespace-separated tokens. Lines
/// starting with `#` are comments.
///
/// * `.` a white cell; `X` a block without clues;
/// * `D\R` a block with down-sum `D` and right-sum `R`; either may be omitted
///   (`16\`, `\24`).
///
/// ```text
/// X    16\  24\  X
/// \17  .    .    X
/// \23  .    .    X
/// ```
///
/// Every white cell must belong to a horizontal and a vertical run, each
/// starting right after a block that carries its clue.
pub fn parse(text: &str) -> Result<Kakuro, String> {
    let rows: Vec<Vec<&str>> = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| l.split_whitespace().collect())
        .collect();
    let height = rows.len();
    let width = rows.first().map_or(0, Vec::len);
    if height == 0 || width == 0 {
        return Err("empty grid".into());
    }
    let mut cells = Vec::with_capacity(width * height);
    for (r, row) in rows.iter().enumerate() {
        if row.len() != width {
            return Err(format!("row {} has {} cells, expected {width}", r + 1, row.len()));
        }
        for tok in row {
            cells.push(parse_cell(tok)?);
        }
    }
    let inst = Kakuro { width, height, cells };
    check_runs(&inst)?;
    Ok(inst)
}

fn parse_cell(tok: &str) -> Result<Cell, String> {
    let sum = |s: &str| -> Result<Option<u32>, String> {
        match s {
            "" => Ok(None),
            _ => s.parse().map(Some).map_err(|_| format!("bad clue {tok:?}")),
        }
    };
    match tok {
        "." => Ok(Cell::White),
        "X" => Ok(Cell::Block { down: None, right: None }),
        _ => {
            let (d, r) = tok.split_once('\\').ok_or(format!("bad cell {tok:?}"))?;
            Ok(Cell::Block {
                down: sum(d)?,
                right: sum(r)?,
            })
        }
    }
}

/// Every run must have a clue and every clue a run.
fn check_runs(inst: &Kakuro) -> Result<(), String> {
    let mut covered = vec![0u8; inst.cells.len()];
    for run in runs(inst) {
        if run.cells.is_empty() {
            return Err("a clue has no white cells after it".into());
        }
        run.cells.iter().for_each(|&i| covered[i] += 1);
    }
    for (i, cell) in inst.cells.iter().enumerate() {
        if *cell == Cell::White && covered[i] != 2 {
            return Err(format!(
                "white cell ({}, {}) is not in both a clued row and column run",
                i / inst.width,
                i % inst.width
            ));
        }
    }
    Ok(())
}

/// All runs, read from the clue blocks (right-sums first along each row, then down-sums).
pub fn runs(inst: &Kakuro) -> Vec<Run> {
    let (w, h) = (inst.width, inst.height);
    let mut out = Vec::new();
    for (i, cell) in inst.cells.iter().enumerate() {
        let Cell::Block { down, right } = *cell else { continue };
        let (r, c) = (i / w, i % w);
        if let Some(sum) = right {
            let cells = (c + 1..w).map(|cc| r * w + cc).take_while(|&j| inst.cells[j] == Cell::White).collect();
            out.push(Run { sum, cells });
        }
        if let Some(sum) = down {
            let cells = (r + 1..h).map(|rr| rr * w + c).take_while(|&j| inst.cells[j] == Cell::White).collect();
            out.push(Run { sum, cells });
        }
    }
    out
}

/// Every set of `len` distinct digits 1–9 adding up to `sum`, as bitmasks
/// (bit `d` set = digit `d` used).
pub fn combinations(len: usize, sum: u32) -> Vec<u16> {
    (0u16..1 << 10)
        .step_by(2) // bit 0 unused
        .filter(|&mask| mask.count_ones() as usize == len)
        .filter(|&mask| (1..=9).filter(|d| mask & (1 << d) != 0).sum::<u32>() == sum)
        .collect()
}

/// White-cell number `k` of each grid square (`None` for blocks).
fn white_index(inst: &Kakuro) -> Vec<Option<usize>> {
    let mut k = 0;
    inst.cells
        .iter()
        .map(|c| {
            (*c == Cell::White).then(|| {
                k += 1;
                k - 1
            })
        })
        .collect()
}

/// The literal `x(k, d)`: white cell number `k` holds digit `d` (`1..=9`).
pub fn var(k: usize, d: usize) -> Lit {
    Var((9 * k + d - 1) as u32).pos_lit()
}

/// The `x` variables (the decision variables; the `y` are auxiliary).
pub fn digit_vars(inst: &Kakuro) -> Vec<Var> {
    let num_white = inst.cells.iter().filter(|c| **c == Cell::White).count();
    encode::first_vars(9 * num_white)
}

/// Encode the puzzle (see the module documentation).
pub fn encode(inst: &Kakuro) -> Cnf {
    let white = white_index(inst);
    let num_white = white.iter().flatten().count();
    let mut cnf = cnf_with_vars(9 * num_white);
    for k in 0..num_white {
        let digits: Vec<Lit> = (1..=9).map(|d| var(k, d)).collect();
        exactly_one(&mut cnf, &digits, AmoEncoding::Pairwise);
    }
    for run in runs(inst) {
        let ks: Vec<usize> = run.cells.iter().map(|&i| white[i].expect("run cells are white")).collect();
        for d in 1..=9 {
            let uses: Vec<Lit> = ks.iter().map(|&k| var(k, d)).collect();
            amo_pairwise(&mut cnf, &uses);
        }
        encode_sum(&mut cnf, &ks, run.sum);
    }
    cnf
}

/// Sum constraint of one run via its allowed digit sets.
fn encode_sum(cnf: &mut Cnf, ks: &[usize], sum: u32) {
    let sets = combinations(ks.len(), sum);
    let choice: Vec<Lit> = cnf.new_vars(sets.len()).into_iter().map(Var::pos_lit).collect();
    exactly_one(cnf, &choice, AmoEncoding::Pairwise); // an empty list gives the empty clause: UNSAT
    for (&y, &set) in choice.iter().zip(&sets) {
        for &k in ks {
            let mut clause = vec![!y];
            clause.extend((1..=9).filter(|d| set & (1 << d) != 0).map(|d| var(k, d)));
            cnf.add_clause(clause);
        }
    }
    for &k in ks {
        for d in 1..=9 {
            let mut clause = vec![!var(k, d)];
            clause.extend(choice.iter().zip(&sets).filter(|&(_, set)| set & (1 << d) != 0).map(|(&y, _)| y));
            cnf.add_clause(clause);
        }
    }
}

/// Read the digits from a model.
pub fn decode(inst: &Kakuro, model: &[bool]) -> Digits {
    let values = white_index(inst)
        .iter()
        .map(|k| k.map_or(0, |k| (1..=9).find(|&d| model[var(k, d).var().index()]).unwrap_or(0) as u8))
        .collect();
    Digits { values }
}

/// Check directly: digits 1–9 in white cells, every run sums to its clue with
/// no repeated digit.
pub fn verify(inst: &Kakuro, sol: &Digits) -> Result<(), String> {
    if sol.values.len() != inst.cells.len() {
        return Err("grid has the wrong size".into());
    }
    for (i, (&v, cell)) in sol.values.iter().zip(&inst.cells).enumerate() {
        let ok = if *cell == Cell::White { (1..=9).contains(&v) } else { v == 0 };
        if !ok {
            return Err(format!("square ({}, {}) holds {v}", i / inst.width, i % inst.width));
        }
    }
    for run in runs(inst) {
        let digits: Vec<u8> = run.cells.iter().map(|&i| sol.values[i]).collect();
        let total: u32 = digits.iter().map(|&d| d as u32).sum();
        if total != run.sum {
            return Err(format!("run {digits:?} adds up to {total}, clue is {}", run.sum));
        }
        let mut seen = 0u16;
        for &d in &digits {
            if seen & (1 << d) != 0 {
                return Err(format!("run {digits:?} repeats {d}"));
            }
            seen |= 1 << d;
        }
    }
    Ok(())
}

fn cell_text(cell: &Cell) -> String {
    match *cell {
        Cell::White => ".".into(),
        Cell::Block { down: None, right: None } => "X".into(),
        Cell::Block { down, right } => {
            format!(
                "{}\\{}",
                down.map_or(String::new(), |s| s.to_string()),
                right.map_or(String::new(), |s| s.to_string())
            )
        }
    }
}

fn draw(inst: &Kakuro, text: impl Fn(usize) -> String) -> String {
    let mut out = String::new();
    for r in 0..inst.height {
        let row: Vec<String> = (0..inst.width).map(|c| format!("{:>5}", text(r * inst.width + c))).collect();
        out.push_str(row.join(" ").trim_end());
        out.push('\n');
    }
    out
}

/// The puzzle in the text format accepted by [`parse`] (aligned columns).
pub fn render_instance(inst: &Kakuro) -> String {
    draw(inst, |i| cell_text(&inst.cells[i]))
}

/// The clue blocks with the solved digits in the white cells.
pub fn render(inst: &Kakuro, sol: &Digits) -> String {
    draw(inst, |i| match inst.cells[i] {
        Cell::White => sol.values[i].to_string(),
        ref block => cell_text(block),
    })
}

/// Solve with oxisat.
pub fn solve(inst: &Kakuro) -> Option<Digits> {
    encode::solve(&encode(inst)).map(|m| decode(inst, &m))
}

/// Count solutions (up to `limit`) with blocking clauses on the `x` variables.
pub fn count_solutions(inst: &Kakuro, limit: usize) -> usize {
    encode::count_models(&encode(inst), &digit_vars(inst), limit)
}

/// Parse a layout: rows of `X` (block) and `.` (white) characters; lines
/// starting with `#` are comments.
pub fn parse_layout(text: &str) -> Result<Kakuro, String> {
    let rows: Vec<&str> = text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')).collect();
    let width = rows.first().map_or(0, |r| r.len());
    if width == 0 {
        return Err("empty layout".into());
    }
    let mut cells = Vec::new();
    for row in &rows {
        if row.len() != width {
            return Err("layout rows differ in width".into());
        }
        for ch in row.chars() {
            cells.push(match ch {
                '.' => Cell::White,
                'X' => Cell::Block { down: None, right: None },
                _ => return Err(format!("bad layout character {ch:?}")),
            });
        }
    }
    Ok(Kakuro {
        width,
        height: rows.len(),
        cells,
    })
}

/// A maximal horizontal or vertical segment of white squares in a layout.
struct Segment {
    horizontal: bool,
    cells: Vec<usize>,
}

/// All maximal white segments (rows first, then columns).
fn white_segments(layout: &Kakuro) -> Vec<Segment> {
    let (w, h) = (layout.width, layout.height);
    let rows = (0..h).map(|r| (true, (0..w).map(|c| r * w + c).collect::<Vec<_>>()));
    let cols = (0..w).map(|c| (false, (0..h).map(|r| r * w + c).collect::<Vec<_>>()));
    let mut segments = Vec::new();
    for (horizontal, line) in rows.chain(cols) {
        for chunk in line.split(|&i| layout.cells[i] != Cell::White) {
            if !chunk.is_empty() {
                segments.push(Segment {
                    horizontal,
                    cells: chunk.to_vec(),
                });
            }
        }
    }
    segments
}

/// For each square, the other squares of its row and column segments.
fn peers(layout: &Kakuro, segments: &[Segment]) -> Vec<Vec<usize>> {
    let mut peers = vec![Vec::new(); layout.cells.len()];
    for seg in segments {
        for &i in &seg.cells {
            peers[i].extend(seg.cells.iter().copied().filter(|&j| j != i));
        }
    }
    peers
}

/// Random digits for the white squares with no repeats in any segment:
/// backtracking in row-major order, trying digits in a random order.
fn random_digits(layout: &Kakuro, peers: &[Vec<usize>], rng: &mut SplitMix64) -> Vec<u8> {
    fn fill(pos: usize, whites: &[usize], peers: &[Vec<usize>], values: &mut [u8], rng: &mut SplitMix64) -> bool {
        let Some(&i) = whites.get(pos) else { return true };
        let mut digits: Vec<u8> = (1..=9).collect();
        rng.shuffle(&mut digits);
        for d in digits {
            if peers[i].iter().all(|&j| values[j] != d) {
                values[i] = d;
                if fill(pos + 1, whites, peers, values, rng) {
                    return true;
                }
            }
        }
        values[i] = 0;
        false
    }
    let whites: Vec<usize> = (0..layout.cells.len()).filter(|&i| layout.cells[i] == Cell::White).collect();
    let mut values = vec![0u8; layout.cells.len()];
    assert!(fill(0, &whites, peers, &mut values, rng), "layout segments must have at most 9 squares");
    values
}

/// The layout with every segment's sum written into the block before it.
fn with_sums(layout: &Kakuro, segments: &[Segment], values: &[u8]) -> Kakuro {
    let mut cells = layout.cells.clone();
    for seg in segments {
        let sum: u32 = seg.cells.iter().map(|&i| values[i] as u32).sum();
        let step = if seg.horizontal { 1 } else { layout.width };
        let clue_at = seg.cells[0].checked_sub(step).expect("a segment starts after a block");
        if let Cell::Block { down, right } = &mut cells[clue_at] {
            *(if seg.horizontal { right } else { down }) = Some(sum);
        }
    }
    Kakuro {
        width: layout.width,
        height: layout.height,
        cells,
    }
}

/// Fill a layout with random digits and write the sums into the blocks.
pub fn random_fill(layout: &Kakuro, rng: &mut SplitMix64) -> Kakuro {
    let segments = white_segments(layout);
    let values = random_digits(layout, &peers(layout, &segments), rng);
    with_sums(layout, &segments, &values)
}

/// Generate a uniquely solvable puzzle on `layout` with seed `seed`.
///
/// Start from a random fill and measure how far it is from unique by its
/// *ambiguous* squares (those that take another digit in some solution, see
/// [`ambiguous_squares`]). Then hill-climb: give one ambiguous square another
/// digit that keeps our fill valid (so our fill stays a solution once the sums
/// are recomputed) and keep the change unless it increases the number of
/// ambiguous squares. No ambiguous square left means the solution is unique.
/// After 1000 changes without success, start over from a new fill. Returns the
/// puzzle and the number of fills used, or `None` after `max_tries` fills.
pub fn generate(layout: &Kakuro, seed: u64, max_tries: usize) -> Option<(Kakuro, usize)> {
    let mut rng = SplitMix64::new(seed);
    let segments = white_segments(layout);
    let peers = peers(layout, &segments);
    for attempt in 1..=max_tries {
        let mut values = random_digits(layout, &peers, &mut rng);
        let mut puzzle = with_sums(layout, &segments, &values);
        let mut ambiguous = ambiguous_squares(&puzzle, &values);
        for _ in 0..1000 {
            if ambiguous.is_empty() {
                return Some((puzzle, attempt));
            }
            let i = ambiguous[rng.below(ambiguous.len())];
            let free: Vec<u8> = (1..=9).filter(|&d| d != values[i] && peers[i].iter().all(|&j| values[j] != d)).collect();
            if free.is_empty() {
                continue;
            }
            let old = std::mem::replace(&mut values[i], free[rng.below(free.len())]);
            let candidate = with_sums(layout, &segments, &values);
            let next = ambiguous_squares(&candidate, &values);
            if next.len() <= ambiguous.len() {
                (puzzle, ambiguous) = (candidate, next);
            } else {
                values[i] = old;
            }
        }
    }
    None
}

/// The white squares (grid indices) that hold a digit other than `values[i]`
/// in some solution of `inst`. One SAT call per square, except that every
/// square differing in a solution found along the way is ambiguous too.
///
/// The calls go to one solver, loaded once, as `solve_with(&[¬x(i, values[i])])`.
/// The queries are independent, so the decision heuristic is reset before
/// each (`reset_heuristic`): the activities left by one query would steer the
/// next; the learnt clauses, all implied by the clauses, are kept.
///
/// The result is the exact set of ambiguous squares, so it does not depend
/// on which solutions the solver happens to find.
pub fn ambiguous_squares(inst: &Kakuro, values: &[u8]) -> Vec<usize> {
    let cnf = encode(inst);
    let white = white_index(inst);
    let mut solver = encode::solver_for(&cnf);
    let mut ambiguous = vec![false; values.len()];
    for (i, k) in white.iter().enumerate() {
        let Some(k) = *k else { continue };
        if ambiguous[i] {
            continue;
        }
        solver.reset_heuristic();
        if solver.solve_with(&[!var(k, values[i] as usize)]) == SolveResult::Sat {
            let model = encode::model_bools(&solver);
            assert!(oxisat::check_model(&cnf, &model).is_ok(), "oxisat returned a non-model");
            let other = decode(inst, &model);
            for j in 0..values.len() {
                ambiguous[j] |= other.values[j] != values[j];
            }
        }
    }
    (0..values.len()).filter(|&i| ambiguous[i]).collect()
}

/// The block/white layouts used for the bundled puzzles.
pub fn layouts() -> Vec<(&'static str, &'static str)> {
    vec![
        ("6x6", include_str!("../../../data/puzzles/kakuro/layout-6x6.txt")),
        ("8x8", include_str!("../../../data/puzzles/kakuro/layout-8x8.txt")),
        ("10x10", include_str!("../../../data/puzzles/kakuro/layout-10x10.txt")),
    ]
}

/// Bundled instances from `data/puzzles/kakuro/` (all checked unique).
pub fn instances() -> Vec<(&'static str, Kakuro)> {
    [
        ("6x6-01", include_str!("../../../data/puzzles/kakuro/6x6-01.txt")),
        ("8x8-01", include_str!("../../../data/puzzles/kakuro/8x8-01.txt")),
        ("10x10-01", include_str!("../../../data/puzzles/kakuro/10x10-01.txt")),
    ]
    .into_iter()
    .map(|(name, text)| (name, parse(text).expect("bundled instance parses")))
    .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (instance name, layout name, seed) used to create the bundled files.
    const RECIPES: [(&str, &str, u64); 3] = [("6x6-01", "6x6", 61), ("8x8-01", "8x8", 81), ("10x10-01", "10x10", 101)];

    #[test]
    fn combinations_match_the_players_table() {
        assert_eq!(combinations(2, 3), vec![0b110]); // {1, 2}
        assert_eq!(combinations(2, 4), vec![0b1010]); // {1, 3}
        assert_eq!(combinations(2, 5).len(), 2); // {1, 4}, {2, 3}
        assert_eq!(combinations(9, 45).len(), 1);
        assert_eq!(combinations(3, 6).len(), 1); // {1, 2, 3}
        assert!(combinations(2, 18).is_empty());
    }

    #[test]
    fn parse_reads_clues_and_rejects_bad_grids() {
        let inst = parse("X  4\\ 3\\\n\\3 . .\n\\4 . .").unwrap();
        assert_eq!(runs(&inst).len(), 4);
        assert_eq!(parse(&render_instance(&inst)).unwrap(), inst);
        assert!(parse("").is_err());
        assert!(parse("X 3\\\n. .").is_err()); // white cells outside clued runs
        assert!(parse("X  x\\\n\\3 .").is_err());
        assert!(parse("X  4\\ 3\\\n\\3 . .\n\\4 .").is_err());
        assert!(parse("X 3\\\nX .").is_err()); // white cell without a row clue
        assert!(parse("\\3 X\nX X").is_err()); // a clue with no white cells after it
    }

    #[test]
    fn tiny_puzzle_solves() {
        // Rows a+b = 3, c+d = 4; columns a+c = 4, b+d = 3: only a=1, b=2, c=3, d=1.
        let inst = parse("X  4\\ 3\\\n\\3 . .\n\\4 . .").unwrap();
        let cnf = encode(&inst);
        let model = encode::solve(&cnf).expect("satisfiable");
        assert!(oxisat::check_model(&cnf, &model).is_ok());
        let sol = decode(&inst, &model);
        verify(&inst, &sol).unwrap();
        assert_eq!(count_solutions(&inst, 5), 1);
    }

    #[test]
    fn verify_rejects_wrong_sums_and_repeats() {
        let inst = parse("X  4\\ 3\\\n\\3 . .\n\\4 . .").unwrap();
        let ok = solve(&inst).unwrap();
        let mut bad = ok.clone();
        bad.values[4] = 9;
        assert!(verify(&inst, &bad).is_err());
    }

    #[test]
    fn random_fills_satisfy_their_own_sums() {
        let mut rng = SplitMix64::new(5);
        for (_, text) in layouts() {
            let layout = parse_layout(text).unwrap();
            let puzzle = random_fill(&layout, &mut rng);
            check_runs(&puzzle).unwrap();
            assert!(solve(&puzzle).is_some());
        }
    }

    /// The former [`ambiguous_squares`]: a new solver (a copy of the CNF with a
    /// unit clause) for every query.
    fn ambiguous_squares_fresh(inst: &Kakuro, values: &[u8]) -> Vec<usize> {
        let cnf = encode(inst);
        let white = white_index(inst);
        let mut ambiguous = vec![false; values.len()];
        for (i, k) in white.iter().enumerate() {
            let Some(k) = *k else { continue };
            if ambiguous[i] {
                continue;
            }
            let mut probe = cnf.clone();
            probe.add_unit(!var(k, values[i] as usize));
            if let Some(model) = encode::solve(&probe) {
                let other = decode(inst, &model);
                for j in 0..values.len() {
                    ambiguous[j] |= other.values[j] != values[j];
                }
            }
        }
        (0..values.len()).filter(|&i| ambiguous[i]).collect()
    }

    #[test]
    fn one_solver_finds_the_same_ambiguous_squares_as_fresh_solvers() {
        let layouts = layouts();
        for (name, text) in &layouts {
            let layout = parse_layout(text).unwrap();
            let segments = white_segments(&layout);
            let peers = peers(&layout, &segments);
            let mut rng = SplitMix64::new(7);
            for _ in 0..if *name == "10x10" { 3 } else { 10 } {
                let values = random_digits(&layout, &peers, &mut rng);
                let puzzle = with_sums(&layout, &segments, &values);
                assert_eq!(ambiguous_squares(&puzzle, &values), ambiguous_squares_fresh(&puzzle, &values), "{name}");
            }
        }
        for (name, inst) in instances() {
            let values = solve(&inst).unwrap().values;
            assert!(ambiguous_squares(&inst, &values).is_empty(), "{name}");
        }
    }

    #[test]
    fn bundled_instances_are_unique_and_verify() {
        for (name, inst) in instances() {
            let cnf = encode(&inst);
            let model = encode::solve(&cnf).expect("satisfiable");
            assert!(oxisat::check_model(&cnf, &model).is_ok(), "{name}");
            verify(&inst, &decode(&inst, &model)).unwrap();
            assert_eq!(count_solutions(&inst, 2), 1, "{name} must be unique");
        }
    }

    #[test]
    #[ignore = "regenerates every bundled file; takes about 4 min with oxisat"]
    fn bundled_files_match_their_recipes() {
        let all = instances();
        let layouts = layouts();
        for (name, layout_name, seed) in RECIPES {
            let layout = parse_layout(layouts.iter().find(|(n, _)| *n == layout_name).unwrap().1).unwrap();
            let (generated, _) = generate(&layout, seed, 10_000).expect("found a unique puzzle");
            assert_eq!(&generated, &all.iter().find(|(n, _)| *n == name).unwrap().1, "{name}");
        }
    }
}
