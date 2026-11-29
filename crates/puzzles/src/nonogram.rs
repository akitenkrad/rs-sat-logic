//! Nonograms (picross): fill cells so that each row and column shows the
//! given run lengths ("clues") in order, with at least one empty cell between runs.
//!
//! **Variables.** Cells come first, then one *start variable* per possible
//! position of every run:
//!
//! ```text
//! x(r, c) = r * width + c + 1                      "cell (r, c) is filled"
//! s(line, i, p)  (allocated after the cells)       "run i of this line starts at p"
//! ```
//!
//! Start variables are allocated line by line (all rows top to bottom, then all
//! columns left to right), run by run, position by position. Run `i` can only
//! start between `lo_i` (all earlier runs packed to the left) and `hi_i`
//! (all later runs packed to the right).
//!
//! **Clauses per line** with clue `len_0, len_1, ...`:
//! * each run starts at exactly one position (sequential-counter "exactly one");
//! * order: `s(i, q) → ⋁ { s(i-1, p) | p + len_{i-1} < q }` (run `i-1` ends,
//!   plus one gap cell, before run `i` starts);
//! * a run fills what it covers: `s(i, p) → x(j)` for `p <= j < p + len_i`;
//! * a filled cell is covered: `x(j) → ⋁ { s(i, p) | p <= j < p + len_i }`.
//!
//! Every start variable is determined by the cells, so blocking only the
//! cell variables counts pictures, not encodings.

use crate::cnf_util::{self, CnfBuilder};
use sat_core::Cnf;

/// A nonogram: the row clues (top to bottom) and column clues (left to right).
/// An empty clue (`0` in text) means the line is blank.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Nonogram {
    pub width: usize,
    pub height: usize,
    pub rows: Vec<Vec<usize>>,
    pub cols: Vec<Vec<usize>>,
}

/// A picture: `cells[r * width + c]` is true for a filled cell.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Picture {
    pub cells: Vec<bool>,
}

/// The run lengths of one line of cells.
pub fn clue_of(line: impl IntoIterator<Item = bool>) -> Vec<usize> {
    let mut runs = Vec::new();
    let mut current = 0;
    for filled in line {
        if filled {
            current += 1;
        } else if current > 0 {
            runs.push(current);
            current = 0;
        }
    }
    if current > 0 {
        runs.push(current);
    }
    runs
}

impl Picture {
    fn row(&self, width: usize, r: usize) -> impl Iterator<Item = bool> + '_ {
        self.cells[r * width..(r + 1) * width].iter().copied()
    }

    fn col(&self, width: usize, c: usize) -> impl Iterator<Item = bool> + '_ {
        self.cells.iter().skip(c).step_by(width).copied()
    }
}

/// The nonogram whose clues are read off a picture.
pub fn from_picture(width: usize, height: usize, pic: &Picture) -> Nonogram {
    Nonogram {
        width,
        height,
        rows: (0..height).map(|r| clue_of(pic.row(width, r))).collect(),
        cols: (0..width).map(|c| clue_of(pic.col(width, c))).collect(),
    }
}

/// Parse a nonogram. Lines starting with `# ` (hash *and space*) are comments,
/// so that bitmap rows such as `#..#` are not mistaken for them.
///
/// Bitmap format (clues are derived from the picture):
///
/// ```text
/// .##.
/// #..#
/// ```
///
/// Clue format: a `rows` line, one clue per row, a `cols` line, one clue per
/// column; numbers separated by spaces, `0` for a blank line.
///
/// ```text
/// rows
/// 2
/// 1 1
/// cols
/// 1
/// 1
/// 1
/// 1
/// ```
pub fn parse(text: &str) -> Result<Nonogram, String> {
    let lines: Vec<&str> = text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with("# ")).collect();
    match lines.first() {
        None => Err("empty input".into()),
        Some(&"rows") => parse_clues(&lines),
        Some(_) => parse_bitmap(&lines).map(|(w, h, pic)| from_picture(w, h, &pic)),
    }
}

/// Parse only the bitmap format, returning `(width, height, picture)`.
pub fn parse_picture(text: &str) -> Result<(usize, usize, Picture), String> {
    let lines: Vec<&str> = text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with("# ")).collect();
    parse_bitmap(&lines)
}

fn parse_bitmap(lines: &[&str]) -> Result<(usize, usize, Picture), String> {
    let width = lines.first().map_or(0, |l| l.chars().count());
    if width == 0 {
        return Err("empty bitmap".into());
    }
    let mut cells = Vec::with_capacity(width * lines.len());
    for (r, line) in lines.iter().enumerate() {
        if line.chars().count() != width {
            return Err(format!("bitmap row {} has a different width", r + 1));
        }
        for ch in line.chars() {
            cells.push(match ch {
                '#' => true,
                '.' => false,
                _ => return Err(format!("bad bitmap character {ch:?} in row {}", r + 1)),
            });
        }
    }
    Ok((width, lines.len(), Picture { cells }))
}

fn parse_clues(lines: &[&str]) -> Result<Nonogram, String> {
    let split = lines.iter().position(|&l| l == "cols").ok_or("missing `cols` line")?;
    let parse_line = |l: &&str| -> Result<Vec<usize>, String> {
        let nums: Vec<usize> = l
            .split_whitespace()
            .map(|t| t.parse().map_err(|_| format!("bad clue {l:?}")))
            .collect::<Result<_, _>>()?;
        if nums == [0] {
            return Ok(Vec::new());
        }
        if nums.is_empty() || nums.contains(&0) {
            return Err(format!("bad clue {l:?}"));
        }
        Ok(nums)
    };
    let rows: Vec<Vec<usize>> = lines[1..split].iter().map(parse_line).collect::<Result<_, _>>()?;
    let cols: Vec<Vec<usize>> = lines[split + 1..].iter().map(parse_line).collect::<Result<_, _>>()?;
    let (height, width) = (rows.len(), cols.len());
    if height == 0 || width == 0 {
        return Err("need at least one row and one column".into());
    }
    let fits = |clue: &Vec<usize>, len: usize| clue.iter().sum::<usize>() + clue.len().saturating_sub(1) <= len;
    if !rows.iter().all(|c| fits(c, width)) || !cols.iter().all(|c| fits(c, height)) {
        return Err("a clue is longer than its line".into());
    }
    Ok(Nonogram { width, height, rows, cols })
}

/// DIMACS variable for "cell (r, c) is filled".
pub fn cell_var(inst: &Nonogram, r: usize, c: usize) -> i32 {
    (r * inst.width + c + 1) as i32
}

/// Encode one line (its cell variables and clue) with run-start variables.
fn encode_line(b: &mut CnfBuilder, cells: &[i32], clue: &[usize]) {
    let len = cells.len();
    if clue.is_empty() {
        cells.iter().for_each(|&x| b.add_unit(-x));
        return;
    }
    let k = clue.len();
    // lo[i]: leftmost start of run i; hi[i]: rightmost start of run i.
    let lo: Vec<usize> = (0..k).map(|i| clue[..i].iter().map(|l| l + 1).sum()).collect();
    let tail = |i: usize| clue[i..].iter().sum::<usize>() + (k - 1 - i);
    if tail(0) > len {
        b.add_clause(Vec::new()); // the clue does not fit
        return;
    }
    let hi: Vec<usize> = (0..k).map(|i| len - tail(i)).collect();
    let starts: Vec<Vec<i32>> = (0..k).map(|i| b.new_vars(hi[i] - lo[i] + 1)).collect();
    let start = |i: usize, p: usize| starts[i][p - lo[i]];
    for i in 0..k {
        b.exactly_one_seq(&starts[i]);
        for p in lo[i]..=hi[i] {
            for &x in &cells[p..p + clue[i]] {
                b.add_implies(start(i, p), x);
            }
            if i > 0 {
                let mut before = vec![-start(i, p)];
                before.extend((lo[i - 1]..=hi[i - 1]).filter(|&q| q + clue[i - 1] < p).map(|q| start(i - 1, q)));
                b.add_clause(before);
            }
        }
    }
    for (j, &x) in cells.iter().enumerate() {
        let mut covered = vec![-x];
        for i in 0..k {
            covered.extend((lo[i]..=hi[i]).filter(|&p| p <= j && j < p + clue[i]).map(|p| start(i, p)));
        }
        b.add_clause(covered);
    }
}

/// Encode the whole puzzle: every row, then every column.
pub fn encode(inst: &Nonogram) -> Cnf {
    let (w, h) = (inst.width, inst.height);
    let mut b = CnfBuilder::with_vars(w * h);
    for (r, clue) in inst.rows.iter().enumerate() {
        let cells: Vec<i32> = (0..w).map(|c| cell_var(inst, r, c)).collect();
        encode_line(&mut b, &cells, clue);
    }
    for (c, clue) in inst.cols.iter().enumerate() {
        let cells: Vec<i32> = (0..h).map(|r| cell_var(inst, r, c)).collect();
        encode_line(&mut b, &cells, clue);
    }
    b.build()
}

/// Read the picture from a model.
pub fn decode(inst: &Nonogram, model: &[bool]) -> Picture {
    Picture {
        cells: model[..inst.width * inst.height].to_vec(),
    }
}

/// Recompute every clue from the picture and compare.
pub fn verify(inst: &Nonogram, sol: &Picture) -> Result<(), String> {
    if sol.cells.len() != inst.width * inst.height {
        return Err("picture has the wrong size".into());
    }
    for r in 0..inst.height {
        let got = clue_of(sol.row(inst.width, r));
        if got != inst.rows[r] {
            return Err(format!("row {r} shows {got:?}, clue is {:?}", inst.rows[r]));
        }
    }
    for c in 0..inst.width {
        let got = clue_of(sol.col(inst.width, c));
        if got != inst.cols[c] {
            return Err(format!("column {c} shows {got:?}, clue is {:?}", inst.cols[c]));
        }
    }
    Ok(())
}

/// Draw the picture with `#` and `.`.
pub fn render(inst: &Nonogram, sol: &Picture) -> String {
    let mut out = String::new();
    for r in 0..inst.height {
        out.extend(sol.row(inst.width, r).map(|f| if f { '#' } else { '.' }));
        out.push('\n');
    }
    out
}

/// The clues in the text format accepted by [`parse`].
pub fn render_instance(inst: &Nonogram) -> String {
    let line = |clue: &Vec<usize>| {
        if clue.is_empty() {
            "0".to_string()
        } else {
            clue.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(" ")
        }
    };
    let mut out = String::from("rows\n");
    inst.rows.iter().for_each(|c| out.push_str(&(line(c) + "\n")));
    out.push_str("cols\n");
    inst.cols.iter().for_each(|c| out.push_str(&(line(c) + "\n")));
    out
}

/// Solve with the series' SAT solver.
pub fn solve(inst: &Nonogram) -> Option<Picture> {
    solvers::solve(&encode(inst)).map(|m| decode(inst, &m))
}

/// Count pictures (up to `limit`) with blocking clauses on the cell variables.
pub fn count_solutions(inst: &Nonogram, limit: usize) -> usize {
    cnf_util::count_models(&encode(inst), &cnf_util::first_vars(inst.width * inst.height), limit)
}

/// The bundled source bitmaps (`data/puzzles/nonogram/`), as raw text.
pub fn sources() -> Vec<(&'static str, &'static str)> {
    vec![
        ("cat-10x10", include_str!("../../../data/puzzles/nonogram/cat-10x10.txt")),
        ("key-15x15", include_str!("../../../data/puzzles/nonogram/key-15x15.txt")),
        ("house-20x20", include_str!("../../../data/puzzles/nonogram/house-20x20.txt")),
        ("sailboat-25x25", include_str!("../../../data/puzzles/nonogram/sailboat-25x25.txt")),
    ]
}

/// Bundled instances: the clues derived from each source bitmap.
pub fn instances() -> Vec<(&'static str, Nonogram)> {
    sources()
        .into_iter()
        .map(|(name, text)| (name, parse(text).expect("bundled instance parses")))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clues_are_read_off_lines() {
        assert_eq!(clue_of([true, true, false, true]), vec![2, 1]);
        assert_eq!(clue_of([false, false]), Vec::<usize>::new());
        assert_eq!(clue_of([false, true, true, true]), vec![3]);
    }

    #[test]
    fn both_formats_parse_to_the_same_puzzle() {
        let from_bitmap = parse(".##.\n#..#\n").unwrap();
        let from_clues = parse("rows\n2\n1 1\ncols\n1\n1\n1\n1\n").unwrap();
        assert_eq!(from_bitmap, from_clues);
        assert_eq!(parse(&render_instance(&from_bitmap)).unwrap(), from_bitmap);
    }

    #[test]
    fn parse_rejects_malformed_input() {
        assert!(parse("").is_err());
        assert!(parse("##\n#").is_err());
        assert!(parse("#x").is_err());
        assert!(parse("rows\n1\n").is_err());
        assert!(parse("rows\n3\ncols\n1\n1\n").is_err());
        assert!(parse("rows\na\ncols\n1\n").is_err());
        assert!(parse("rows\n1 0\ncols\n1\n").is_err());
    }

    #[test]
    fn small_puzzle_has_its_picture_as_a_solution() {
        let inst = parse(".##.\n#..#\n").unwrap();
        let cnf = encode(&inst);
        let model = solvers::solve(&cnf).unwrap();
        assert!(sat_core::check_model(&cnf, &model));
        verify(&inst, &decode(&inst, &model)).unwrap();
        assert_eq!(count_solutions(&inst, 10), 1);
        // A 2×2 checkerboard has two solutions (both diagonals).
        assert_eq!(count_solutions(&parse("#.\n.#\n").unwrap(), 10), 2);
    }

    #[test]
    fn verify_rejects_a_wrong_picture() {
        let inst = parse(".##.\n#..#\n").unwrap();
        let wrong = Picture {
            cells: vec![true, true, false, false, true, false, false, true],
        };
        assert!(verify(&inst, &wrong).is_err());
    }

    /// (name, number of solutions found with limit 2).
    const UNIQUENESS: [(&str, usize); 4] = [("cat-10x10", 1), ("key-15x15", 1), ("house-20x20", 1), ("sailboat-25x25", 1)];

    #[test]
    fn bundled_pictures_solve_and_report_uniqueness() {
        for ((name, inst), (want_name, want)) in instances().into_iter().zip(UNIQUENESS) {
            assert_eq!(name, want_name);
            let cnf = encode(&inst);
            let model = solvers::solve(&cnf).expect("satisfiable");
            assert!(sat_core::check_model(&cnf, &model), "{name}");
            verify(&inst, &decode(&inst, &model)).unwrap();
            assert_eq!(count_solutions(&inst, 2), want, "{name}");
        }
    }
}
