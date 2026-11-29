//! Star Battle: on an `n × n` grid divided into `n` regions, place stars so that
//! every row, every column and every region holds exactly `k` stars, and no two
//! stars touch, not even diagonally.
//!
//! Variable numbering: `star(r, c) = r * n + c` (0-based; DIMACS adds 1). The
//! cardinality constraints allocate auxiliary variables after these.
//!
//! Clauses:
//! * exactly `k` stars in each row, column and region (sequential counter,
//!   [`encode::exactly_k`]);
//! * no touching: `¬star(a) ∨ ¬star(b)` for every pair of neighbouring cells
//!   (horizontal, vertical and diagonal).

use encode::{CnfExt, SplitMix64, cnf_with_vars, exactly_k};
use oxisat::{Cnf, Lit, Var};

/// A Star Battle puzzle: `regions[r * size + c]` is the region number `0..size`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StarBattle {
    pub size: usize,
    pub stars: usize,
    pub regions: Vec<usize>,
}

/// A star placement: `cells[r * size + c]` is true for a star.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stars {
    pub cells: Vec<bool>,
}

const LETTERS: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";

/// Parse a puzzle: a `stars k` line, then `n` rows of `n` region letters
/// (`A`–`Z`, `a`–`z`; exactly `n` distinct letters). `#` starts a comment line.
///
/// ```text
/// stars 1
/// AABB
/// ACCB
/// ACDD
/// CCDD
/// ```
pub fn parse(text: &str) -> Result<StarBattle, String> {
    let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#'));
    let header = lines.next().ok_or("empty input")?;
    let stars = header
        .strip_prefix("stars")
        .and_then(|k| k.trim().parse::<usize>().ok())
        .filter(|&k| k >= 1)
        .ok_or(format!("expected `stars k`, got {header:?}"))?;
    let rows: Vec<&str> = lines.collect();
    let n = rows.len();
    let mut letters: Vec<u8> = Vec::new();
    let mut regions = Vec::with_capacity(n * n);
    for (r, row) in rows.iter().enumerate() {
        if row.len() != n {
            return Err(format!("row {} has {} cells, expected {n}", r + 1, row.len()));
        }
        for ch in row.bytes() {
            if !LETTERS.contains(&ch) {
                return Err(format!("bad region letter {:?}", ch as char));
            }
            let id = letters.iter().position(|&l| l == ch).unwrap_or_else(|| {
                letters.push(ch);
                letters.len() - 1
            });
            regions.push(id);
        }
    }
    if n == 0 || letters.len() != n {
        return Err(format!("{n} rows need exactly {n} regions, found {}", letters.len()));
    }
    Ok(StarBattle { size: n, stars, regions })
}

/// The puzzle in the text format accepted by [`parse`].
pub fn to_text(inst: &StarBattle) -> String {
    let n = inst.size;
    let mut out = format!("stars {}\n", inst.stars);
    for r in 0..n {
        out.extend((0..n).map(|c| LETTERS[inst.regions[r * n + c]] as char));
        out.push('\n');
    }
    out
}

/// The literal "a star on (r, c)".
pub fn var(n: usize, r: usize, c: usize) -> Lit {
    cell_lit(r * n + c)
}

/// The literal "a star on grid square `i`" (`i = r * n + c`).
fn cell_lit(i: usize) -> Lit {
    Var(i as u32).pos_lit()
}

/// The `n²` star variables (the decision variables).
pub fn star_vars(inst: &StarBattle) -> Vec<Var> {
    encode::first_vars(inst.size * inst.size)
}

/// Pairs of touching cells `(a, b)` with `a < b`, as grid indices.
fn touching_pairs(n: usize) -> Vec<(usize, usize)> {
    let mut pairs = Vec::new();
    for r in 0..n {
        for c in 0..n {
            for (dr, dc) in [(0, 1), (1, -1), (1, 0), (1, 1)] {
                let (r2, c2) = (r as isize + dr, c as isize + dc);
                if r2 < n as isize && c2 >= 0 && c2 < n as isize {
                    pairs.push((r * n + c, r2 as usize * n + c2 as usize));
                }
            }
        }
    }
    pairs
}

/// The cells of each row, column and region, as literal lists.
fn groups(inst: &StarBattle) -> Vec<Vec<Lit>> {
    let n = inst.size;
    let mut groups: Vec<Vec<Lit>> = Vec::with_capacity(3 * n);
    for i in 0..n {
        groups.push((0..n).map(|c| var(n, i, c)).collect());
        groups.push((0..n).map(|r| var(n, r, i)).collect());
        groups.push((0..n * n).filter(|&j| inst.regions[j] == i).map(cell_lit).collect());
    }
    groups
}

/// Encode the puzzle.
pub fn encode(inst: &StarBattle) -> Cnf {
    let n = inst.size;
    let mut cnf = cnf_with_vars(n * n);
    for group in groups(inst) {
        exactly_k(&mut cnf, &group, inst.stars);
    }
    for (a, z) in touching_pairs(n) {
        cnf.add_clause([!cell_lit(a), !cell_lit(z)]);
    }
    cnf
}

/// Read the stars from a model.
pub fn decode(inst: &StarBattle, model: &[bool]) -> Stars {
    Stars {
        cells: model[..inst.size * inst.size].to_vec(),
    }
}

/// Check directly: `k` stars per row, column and region, and no two touching.
pub fn verify(inst: &StarBattle, sol: &Stars) -> Result<(), String> {
    let n = inst.size;
    if sol.cells.len() != n * n {
        return Err("placement has the wrong size".into());
    }
    let mut per_row = vec![0; n];
    let mut per_col = vec![0; n];
    let mut per_region = vec![0; n];
    for (i, _) in sol.cells.iter().enumerate().filter(|(_, s)| **s) {
        per_row[i / n] += 1;
        per_col[i % n] += 1;
        per_region[inst.regions[i]] += 1;
    }
    for (what, counts) in [("row", &per_row), ("column", &per_col), ("region", &per_region)] {
        if let Some(j) = counts.iter().position(|&k| k != inst.stars) {
            return Err(format!("{what} {j} has {} stars, expected {}", counts[j], inst.stars));
        }
    }
    for (a, z) in touching_pairs(n) {
        if sol.cells[a] && sol.cells[z] {
            return Err(format!("stars at ({}, {}) and ({}, {}) touch", a / n, a % n, z / n, z % n));
        }
    }
    Ok(())
}

/// Region letters, with `*` in place of the letter where a star stands.
pub fn render(inst: &StarBattle, sol: &Stars) -> String {
    let n = inst.size;
    let mut out = String::new();
    for r in 0..n {
        let row: Vec<String> = (0..n)
            .map(|c| {
                let i = r * n + c;
                if sol.cells[i] {
                    "*".into()
                } else {
                    (LETTERS[inst.regions[i]] as char).to_string()
                }
            })
            .collect();
        out.push_str(&row.join(" "));
        out.push('\n');
    }
    out
}

/// The region map.
pub fn render_instance(inst: &StarBattle) -> String {
    render(
        inst,
        &Stars {
            cells: vec![false; inst.size * inst.size],
        },
    )
}

/// Solve with oxisat.
pub fn solve(inst: &StarBattle) -> Option<Stars> {
    encode::solve(&encode(inst)).map(|m| decode(inst, &m))
}

/// Up to `limit` solutions, distinct on the star variables.
pub fn solutions(inst: &StarBattle, limit: usize) -> Vec<Stars> {
    let models = encode::enumerate_models(&encode(inst), &star_vars(inst), limit);
    models.iter().map(|m| decode(inst, m)).collect()
}

/// Count solutions (up to `limit`) with blocking clauses on the star variables.
pub fn count_solutions(inst: &StarBattle, limit: usize) -> usize {
    solutions(inst, limit).len()
}

// ---------------------------------------------------------------- generator

/// The (up to 8) neighbours of cell `i`.
fn neighbours8(n: usize, i: usize) -> impl Iterator<Item = usize> {
    let (r, c) = ((i / n) as isize, (i % n) as isize);
    (-1..=1)
        .flat_map(move |dr| (-1..=1).map(move |dc| (r + dr, c + dc)))
        .filter(move |&(rr, cc)| (rr, cc) != (r, c) && rr >= 0 && cc >= 0 && rr < n as isize && cc < n as isize)
        .map(move |(rr, cc)| rr as usize * n + cc as usize)
}

/// The (up to 4) orthogonal neighbours of cell `i`.
fn neighbours4(n: usize, i: usize) -> impl Iterator<Item = usize> {
    let (r, c) = (i / n, i % n);
    [
        (r > 0).then(|| i - n),
        (r + 1 < n).then(|| i + n),
        (c > 0).then(|| i - 1),
        (c + 1 < n).then(|| i + 1),
    ]
    .into_iter()
    .flatten()
}

/// A random valid star placement (ignoring regions): backtracking cell by
/// cell in row-major order with random choices.
fn place_stars(n: usize, k: usize, rng: &mut SplitMix64) -> Option<Vec<bool>> {
    fn go(i: usize, n: usize, k: usize, stars: &mut [bool], cols: &mut [usize], rng: &mut SplitMix64, budget: &mut usize) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        if i == n * n {
            return cols.iter().all(|&c| c == k);
        }
        let (r, c) = (i / n, i % n);
        let in_row = stars[r * n..i].iter().filter(|&&s| s).count();
        if c == 0 && r > 0 && stars[(r - 1) * n..r * n].iter().filter(|&&s| s).count() != k {
            return false;
        }
        let can_star = in_row < k && cols[c] < k && neighbours8(n, i).filter(|&j| j < i).all(|j| !stars[j]);
        let must_skip_ok = n - c > k - in_row; // enough cells left in the row otherwise
        let mut options = Vec::new();
        if can_star {
            options.push(true);
        }
        if must_skip_ok || in_row == k {
            options.push(false);
        }
        if options.len() == 2 && rng.below(n) >= k {
            options.swap(0, 1); // prefer empty cells with probability (n-k)/n
        }
        for star in options {
            stars[i] = star;
            cols[c] += star as usize;
            if go(i + 1, n, k, stars, cols, rng, budget) {
                return true;
            }
            cols[c] -= star as usize;
            stars[i] = false;
        }
        false
    }
    let mut stars = vec![false; n * n];
    let mut cols = vec![0; n];
    let mut budget = 2_000_000;
    go(0, n, k, &mut stars, &mut cols, rng, &mut budget).then_some(stars)
}

/// Grow one region per star by random multi-source flood fill, then (for
/// `k > 1`) merge neighbouring regions into groups of `k` by a random search
/// for a perfect grouping. Returns the region number of each cell.
fn grow_regions(n: usize, k: usize, stars: &[bool], rng: &mut SplitMix64) -> Option<Vec<usize>> {
    let seeds: Vec<usize> = (0..n * n).filter(|&i| stars[i]).collect();
    let mut owner = vec![usize::MAX; n * n];
    let mut frontier: Vec<(usize, usize)> = Vec::new(); // (cell, seed number)
    for (s, &i) in seeds.iter().enumerate() {
        owner[i] = s;
        frontier.extend(neighbours4(n, i).map(|j| (j, s)));
    }
    while !frontier.is_empty() {
        let (cell, s) = frontier.swap_remove(rng.below(frontier.len()));
        if owner[cell] == usize::MAX {
            owner[cell] = s;
            frontier.extend(neighbours4(n, cell).filter(|&j| owner[j] == usize::MAX).map(|j| (j, s)));
        }
    }
    if k == 1 {
        return Some(owner);
    }
    // Adjacency between the small regions, then group them k at a time.
    let m = seeds.len();
    let mut adjacent = vec![vec![false; m]; m];
    for i in 0..n * n {
        for j in neighbours4(n, i) {
            adjacent[owner[i]][owner[j]] = true;
        }
    }
    let mut group = vec![usize::MAX; m];
    if !group_regions(&adjacent, k, &mut group, 0, rng) {
        return None;
    }
    Some(owner.iter().map(|&s| group[s]).collect())
}

/// Assign small regions to groups of `k` connected small regions (backtracking).
fn group_regions(adjacent: &[Vec<bool>], k: usize, group: &mut [usize], next: usize, rng: &mut SplitMix64) -> bool {
    let Some(first) = group.iter().position(|&g| g == usize::MAX) else {
        return true;
    };
    fn extend(adjacent: &[Vec<bool>], k: usize, group: &mut [usize], next: usize, members: &mut Vec<usize>, rng: &mut SplitMix64) -> bool {
        if members.len() == k {
            return group_regions(adjacent, k, group, next + 1, rng);
        }
        let mut candidates: Vec<usize> = (0..group.len())
            .filter(|&s| group[s] == usize::MAX && members.iter().any(|&t| adjacent[s][t]))
            .collect();
        rng.shuffle(&mut candidates);
        for s in candidates {
            group[s] = next;
            members.push(s);
            if extend(adjacent, k, group, next, members, rng) {
                return true;
            }
            members.pop();
            group[s] = usize::MAX;
        }
        false
    }
    group[first] = next;
    if extend(adjacent, k, group, next, &mut vec![first], rng) {
        return true;
    }
    group[first] = usize::MAX;
    false
}

/// Is region `id` still connected (orthogonally) when `without` is removed?
fn connected_without(n: usize, regions: &[usize], id: usize, without: usize) -> bool {
    let cells: Vec<usize> = (0..n * n).filter(|&i| regions[i] == id && i != without).collect();
    let Some(&start) = cells.first() else { return false };
    let mut seen = vec![false; n * n];
    let mut stack = vec![start];
    seen[start] = true;
    let mut count = 0;
    while let Some(i) = stack.pop() {
        count += 1;
        for j in neighbours4(n, i) {
            if !seen[j] && j != without && regions[j] == id {
                seen[j] = true;
                stack.push(j);
            }
        }
    }
    count == cells.len()
}

/// Make the planted solution the only one: while a second solution exists,
/// move one of *its* star cells (not a planted star) into a neighbouring
/// region, keeping every region connected. The planted stars stay valid.
fn make_unique(inst: &mut StarBattle, planted: &[bool], rng: &mut SplitMix64, max_steps: usize) -> bool {
    let n = inst.size;
    for _ in 0..max_steps {
        let sols = solutions(inst, 2);
        let Some(other) = sols.iter().find(|s| s.cells != planted) else {
            return true;
        };
        let mut candidates: Vec<usize> = (0..n * n).filter(|&i| other.cells[i] && !planted[i]).collect();
        rng.shuffle(&mut candidates);
        let moved = candidates.iter().any(|&cell| {
            let from = inst.regions[cell];
            let mut targets: Vec<usize> = neighbours4(n, cell).map(|j| inst.regions[j]).filter(|&g| g != from).collect();
            targets.dedup();
            if targets.is_empty() || !connected_without(n, &inst.regions, from, cell) {
                return false;
            }
            inst.regions[cell] = targets[rng.below(targets.len())];
            true
        });
        if !moved {
            return false;
        }
    }
    false
}

/// Renumber regions `0, 1, 2, ...` in row-major order of first appearance
/// (the numbering [`parse`] produces).
fn renumber_by_first_appearance(regions: &[usize]) -> Vec<usize> {
    let mut seen: Vec<usize> = Vec::new();
    regions
        .iter()
        .map(|&g| {
            seen.iter().position(|&h| h == g).unwrap_or_else(|| {
                seen.push(g);
                seen.len() - 1
            })
        })
        .collect()
}

/// Generate a uniquely solvable puzzle with seed `seed`: plant a random valid
/// star placement, grow regions around the stars, then reshape region borders
/// until the planted placement is the only solution ([`make_unique`]).
/// Returns the puzzle and the attempt number, or `None` after `max_tries`.
///
/// The result is deterministic for a given seed and solver, but which region
/// border gets moved depends on the second solution the solver finds, so a
/// different solver (or solver version) can give a different map.
pub fn generate(size: usize, stars: usize, seed: u64, max_tries: usize) -> Option<(StarBattle, usize)> {
    let mut rng = SplitMix64::new(seed);
    for attempt in 1..=max_tries {
        let Some(planted) = place_stars(size, stars, &mut rng) else { continue };
        let Some(regions) = grow_regions(size, stars, &planted, &mut rng) else {
            continue;
        };
        let mut inst = StarBattle { size, stars, regions };
        if make_unique(&mut inst, &planted, &mut rng, 4 * size * size) {
            inst.regions = renumber_by_first_appearance(&inst.regions);
            return Some((inst, attempt));
        }
    }
    None
}

/// Bundled instances from `data/puzzles/star_battle/` (all checked unique).
pub fn instances() -> Vec<(&'static str, StarBattle)> {
    [
        ("6x6-1star-01", include_str!("../../../data/puzzles/star_battle/6x6-1star-01.txt")),
        ("8x8-1star-01", include_str!("../../../data/puzzles/star_battle/8x8-1star-01.txt")),
        ("10x10-2star-01", include_str!("../../../data/puzzles/star_battle/10x10-2star-01.txt")),
    ]
    .into_iter()
    .map(|(name, text)| (name, parse(text).expect("bundled instance parses")))
    .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (name, size, stars, seed) used to create the bundled files.
    ///
    /// [`make_unique`] reshapes the regions around whichever second solution
    /// the solver returns, so the generated maps depend on the solver. The
    /// bundled files were made with an earlier solver; with oxisat the same
    /// recipes give different (still unique) maps.
    const RECIPES: [(&str, usize, usize, u64); 3] = [("6x6-1star-01", 6, 1, 61), ("8x8-1star-01", 8, 1, 81), ("10x10-2star-01", 10, 2, 102)];

    #[test]
    fn parse_rejects_malformed_input() {
        let ok = "stars 1\nAABB\nACCB\nACDD\nCCDD\n";
        assert_eq!(parse(&to_text(&parse(ok).unwrap())).unwrap(), parse(ok).unwrap());
        assert!(parse("").is_err());
        assert!(parse("stars x\nAB\nBA").is_err());
        assert!(parse("stars 1\nAB\nCA").is_err()); // 3 regions on 2 rows
        assert!(parse("stars 1\nAB\nB").is_err());
        assert!(parse("stars 1\nA?\nBB").is_err());
    }

    #[test]
    fn verify_rejects_touching_and_wrong_counts() {
        let inst = parse("stars 1\nAABB\nACCB\nACDD\nCCDD\n").unwrap();
        let touching = Stars {
            cells: (0..16).map(|i| [0, 5, 10, 15].contains(&i)).collect(),
        };
        assert!(verify(&inst, &touching).is_err());
        let empty = Stars { cells: vec![false; 16] };
        assert!(verify(&inst, &empty).is_err());
    }

    #[test]
    fn planted_placements_and_regions_are_valid() {
        let mut rng = SplitMix64::new(11);
        for (n, k) in [(6, 1), (8, 1), (10, 2)] {
            let stars = place_stars(n, k, &mut rng).expect("placement");
            let regions = grow_regions(n, k, &stars, &mut rng).or_else(|| grow_regions(n, k, &stars, &mut rng));
            if let Some(regions) = regions {
                verify(&StarBattle { size: n, stars: k, regions }, &Stars { cells: stars }).unwrap();
            }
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
    fn recipes_generate_unique_puzzles() {
        for (name, n, k, seed) in RECIPES {
            let (generated, _) = generate(n, k, seed, 1000).expect("generated");
            assert_eq!(parse(&to_text(&generated)).unwrap(), generated, "{name}");
            let sols = solutions(&generated, 2);
            assert_eq!(sols.len(), 1, "{name} must be unique");
            verify(&generated, &sols[0]).unwrap();
            assert_eq!(generate(n, k, seed, 1000).unwrap().0, generated, "{name}: deterministic");
        }
    }
}
