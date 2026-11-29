//! Peg solitaire on the 15-hole triangular board, as a planning problem.
//!
//! Holes are numbered row by row (row `r` has `r + 1` holes):
//!
//! ```text
//!         0
//!        1 2
//!       3 4 5
//!      6 7 8 9
//!    10 11 12 13 14
//! ```
//!
//! Hole `(r, c)` (with `0 <= c <= r <= 4`) has number `r (r + 1) / 2 + c`.
//! A jump moves a peg over an adjacent peg into an empty hole, along one of
//! the three line directions `(0, 1)`, `(1, 0)`, `(1, 1)` (and their reverses).
//! All holes but one start with a peg; the goal is to end with a single peg.
//!
//! **Time-indexed encoding.** With 14 pegs, every jump removes one, so a
//! solution has exactly `T = 13` steps. Let `M = 36` be the number of jumps.
//!
//! ```text
//! peg(t, h)  = t * 15 + h                    t = 0..=13, h = 0..15   (vars 0..210)
//! move(t, m) = 210 + t * 36 + m              t = 0..13,  m = 0..36   (vars 210..678)
//! ```
//!
//! (0-based variables; DIMACS adds 1.)
//!
//! * initial state: unit clauses for `peg(0, h)` (`¬peg(0, start)`);
//! * exactly one move per step;
//! * preconditions: `move(t, m) → peg(t, from) ∧ peg(t, over) ∧ ¬peg(t, to)`;
//! * effects: `move(t, m) → ¬peg(t+1, from) ∧ ¬peg(t+1, over) ∧ peg(t+1, to)`;
//! * frame axioms: a hole changes only if some move touches it:
//!   `peg(t, h) ∧ ¬peg(t+1, h) → ⋁ {move(t, m) | h is from or over of m}` and
//!   `¬peg(t, h) ∧ peg(t+1, h) → ⋁ {move(t, m) | h is to of m}`;
//! * optional goal: `peg(13, final)`.
//!
//! The final peg count needs no clause: 14 pegs minus 13 jumps is 1.

use encode::{AmoEncoding, CnfExt, cnf_with_vars, exactly_one};
use oxisat::{Cnf, Lit, Var};

/// Number of holes on the board.
pub const HOLES: usize = 15;
/// Number of rows on the board.
pub const ROWS: usize = 5;
/// Number of jumps in a full solution (14 pegs down to 1).
pub const STEPS: usize = HOLES - 2;
/// Number of distinct jumps on the board (18 lines of three holes, two directions each).
pub const NUM_MOVES: usize = 36;

/// A peg solitaire instance: the empty starting hole and an optional final hole.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PegSolitaire {
    pub start: usize,
    pub final_hole: Option<usize>,
}

/// One jump: the peg in `from` jumps over `over` into the empty `to`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Move {
    pub from: usize,
    pub over: usize,
    pub to: usize,
}

/// A solution: the sequence of jumps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Moves {
    pub moves: Vec<Move>,
}

/// Hole number of `(row, col)`.
pub fn hole(r: usize, c: usize) -> usize {
    r * (r + 1) / 2 + c
}

/// All 36 legal jumps on the empty board, in a fixed order.
pub fn all_moves() -> Vec<Move> {
    let mut moves = Vec::new();
    for r in 0..ROWS {
        for c in 0..=r {
            for (dr, dc) in [(0, 1), (1, 0), (1, 1)] {
                let (r2, c2) = (r + 2 * dr, c + 2 * dc);
                if r2 < ROWS && c2 <= r2 {
                    let (a, b, z) = (hole(r, c), hole(r + dr, c + dc), hole(r2, c2));
                    moves.push(Move { from: a, over: b, to: z });
                    moves.push(Move { from: z, over: b, to: a });
                }
            }
        }
    }
    debug_assert_eq!(moves.len(), NUM_MOVES);
    moves
}

/// Parse an instance. `#` starts a comment line.
///
/// ```text
/// start 0
/// final 12
/// ```
///
/// The `final` line is optional (any final hole is accepted without it).
pub fn parse(text: &str) -> Result<PegSolitaire, String> {
    let mut start = None;
    let mut final_hole = None;
    for line in text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let (key, value) = line.split_once(char::is_whitespace).ok_or(format!("bad line {line:?}"))?;
        let h: usize = value.trim().parse().map_err(|_| format!("bad hole number in {line:?}"))?;
        if h >= HOLES {
            return Err(format!("hole {h} is off the board"));
        }
        let slot = match key {
            "start" => &mut start,
            "final" => &mut final_hole,
            _ => return Err(format!("unknown key {key:?}")),
        };
        if slot.replace(h).is_some() {
            return Err(format!("duplicate key {key:?}"));
        }
    }
    let start = start.ok_or("missing `start` line")?;
    Ok(PegSolitaire { start, final_hole })
}

/// The literal "hole `h` has a peg after `t` jumps".
pub fn peg_var(t: usize, h: usize) -> Lit {
    Var((t * HOLES + h) as u32).pos_lit()
}

/// The literal "jump number `m` is made at step `t`".
pub fn move_var(t: usize, m: usize) -> Lit {
    Var(((STEPS + 1) * HOLES + t * NUM_MOVES + m) as u32).pos_lit()
}

/// The `13 × 36` move variables: a solution is determined by them.
pub fn move_vars() -> Vec<Var> {
    (0..STEPS).flat_map(|t| (0..NUM_MOVES).map(move |m| move_var(t, m).var())).collect()
}

/// Encode "from the board with only `start` empty, reach one peg
/// (in `final_hole`, if given) in 13 jumps".
pub fn encode_from(start: usize, final_hole: Option<usize>) -> Cnf {
    let moves = all_moves();
    let mut cnf = cnf_with_vars((STEPS + 1) * HOLES + STEPS * moves.len());
    for h in 0..HOLES {
        cnf.add_unit(if h == start { !peg_var(0, h) } else { peg_var(0, h) });
    }
    for t in 0..STEPS {
        let step: Vec<Lit> = (0..moves.len()).map(|m| move_var(t, m)).collect();
        exactly_one(&mut cnf, &step, AmoEncoding::Pairwise);
        for (m, mv) in moves.iter().enumerate() {
            add_move_clauses(&mut cnf, t, move_var(t, m), mv);
        }
        add_frame_axioms(&mut cnf, t, &moves);
    }
    if let Some(f) = final_hole {
        cnf.add_unit(peg_var(STEPS, f));
    }
    cnf
}

/// Preconditions and effects of one jump at step `t`.
fn add_move_clauses(cnf: &mut Cnf, t: usize, mv_var: Lit, mv: &Move) {
    let before = [peg_var(t, mv.from), peg_var(t, mv.over), !peg_var(t, mv.to)];
    let after = [!peg_var(t + 1, mv.from), !peg_var(t + 1, mv.over), peg_var(t + 1, mv.to)];
    for lit in before.into_iter().chain(after) {
        cnf.add_implies(mv_var, lit);
    }
}

/// A hole may change between `t` and `t + 1` only through a jump that touches it.
fn add_frame_axioms(cnf: &mut Cnf, t: usize, moves: &[Move]) {
    for h in 0..HOLES {
        let (now, next) = (peg_var(t, h), peg_var(t + 1, h));
        let mut emptied = vec![!now, next];
        let mut filled = vec![now, !next];
        for (m, mv) in moves.iter().enumerate() {
            if mv.from == h || mv.over == h {
                emptied.push(move_var(t, m));
            }
            if mv.to == h {
                filled.push(move_var(t, m));
            }
        }
        cnf.add_clause(emptied);
        cnf.add_clause(filled);
    }
}

/// Encode an instance (see [`encode_from`]).
pub fn encode(inst: &PegSolitaire) -> Cnf {
    encode_from(inst.start, inst.final_hole)
}

/// Read the jump chosen at each step from a model.
pub fn decode(_inst: &PegSolitaire, model: &[bool]) -> Moves {
    let all = all_moves();
    let moves = (0..STEPS)
        .filter_map(|t| (0..all.len()).find(|&m| model[move_var(t, m).var().index()]).map(|m| all[m]))
        .collect();
    Moves { moves }
}

/// The starting board as a bit set (bit `h` = hole `h` has a peg).
pub fn start_board(start: usize) -> u16 {
    ((1u32 << HOLES) - 1) as u16 & !(1 << start)
}

/// Replay the jumps on a simulated board and check the rules directly.
pub fn verify(inst: &PegSolitaire, sol: &Moves) -> Result<(), String> {
    let legal = all_moves();
    let mut board = start_board(inst.start);
    for (i, mv) in sol.moves.iter().enumerate() {
        if !legal.contains(mv) {
            return Err(format!("jump {} ({mv:?}) is not along a line", i + 1));
        }
        let has = |h: usize| board & (1 << h) != 0;
        if !has(mv.from) || !has(mv.over) || has(mv.to) {
            return Err(format!("jump {} ({mv:?}) is illegal on the current board", i + 1));
        }
        board ^= (1 << mv.from) | (1 << mv.over) | (1 << mv.to);
    }
    if board.count_ones() != 1 {
        return Err(format!("{} pegs remain", board.count_ones()));
    }
    let last = board.trailing_zeros() as usize;
    match inst.final_hole {
        Some(f) if f != last => Err(format!("last peg is in hole {last}, not {f}")),
        _ => Ok(()),
    }
}

/// Draw a board (`o` = peg, `.` = empty) as a triangle.
pub fn render_board(board: u16) -> String {
    let mut out = String::new();
    for r in 0..ROWS {
        out.push_str(&" ".repeat(ROWS - 1 - r));
        let row: Vec<&str> = (0..=r).map(|c| if board & (1 << hole(r, c)) != 0 { "o" } else { "." }).collect();
        out.push_str(&row.join(" "));
        out.push('\n');
    }
    out
}

/// The starting board.
pub fn render_instance(inst: &PegSolitaire) -> String {
    render_board(start_board(inst.start))
}

/// The starting board, the list of jumps, and the final board.
pub fn render(inst: &PegSolitaire, sol: &Moves) -> String {
    let mut board = start_board(inst.start);
    let mut out = render_board(board);
    for (i, mv) in sol.moves.iter().enumerate() {
        board ^= (1 << mv.from) | (1 << mv.over) | (1 << mv.to);
        out.push_str(&format!("{:>2}: {:>2} -> {:>2} (over {:>2})\n", i + 1, mv.from, mv.to, mv.over));
    }
    out.push_str(&render_board(board));
    out
}

/// Solve with oxisat.
pub fn solve(inst: &PegSolitaire) -> Option<Moves> {
    encode::solve(&encode(inst)).map(|m| decode(inst, &m))
}

/// Count distinct jump sequences (up to `limit`), blocking on the move variables.
pub fn count_solutions(inst: &PegSolitaire, limit: usize) -> usize {
    encode::count_models(&encode(inst), &move_vars(), limit)
}

/// For each starting hole `0..15`, whether SAT finds a way down to one peg.
pub fn solvable_starts() -> Vec<bool> {
    (0..HOLES).map(|s| encode::solve(&encode_from(s, None)).is_some()).collect()
}

/// Bundled instances from `data/puzzles/peg_solitaire/`.
pub fn instances() -> Vec<(&'static str, PegSolitaire)> {
    [
        ("start-00", include_str!("../../../data/puzzles/peg_solitaire/start-00.txt")),
        ("start-04", include_str!("../../../data/puzzles/peg_solitaire/start-04.txt")),
        (
            "start-00-final-12",
            include_str!("../../../data/puzzles/peg_solitaire/start-00-final-12.txt"),
        ),
        (
            "start-00-final-00",
            include_str!("../../../data/puzzles/peg_solitaire/start-00-final-00.txt"),
        ),
    ]
    .into_iter()
    .map(|(name, text)| (name, parse(text).expect("bundled instance parses")))
    .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Independent check: memoized search over all 2^15 boards.
    /// `memo[board]` = 0 unknown, 1 reducible to one peg (in `target`, if given), 2 not.
    fn reducible(board: u16, target: Option<usize>, moves: &[Move], memo: &mut [u8]) -> bool {
        if board.count_ones() == 1 {
            return target.is_none_or(|f| board == 1 << f);
        }
        match memo[board as usize] {
            1 => return true,
            2 => return false,
            _ => {}
        }
        let has = |h: usize| board & (1 << h) != 0;
        let ok = moves.iter().any(|mv| {
            has(mv.from) && has(mv.over) && !has(mv.to) && reducible(board ^ ((1 << mv.from) | (1 << mv.over) | (1 << mv.to)), target, moves, memo)
        });
        memo[board as usize] = if ok { 1 } else { 2 };
        ok
    }

    fn search(start: usize, target: Option<usize>) -> bool {
        let mut memo = vec![0u8; 1 << HOLES];
        reducible(start_board(start), target, &all_moves(), &mut memo)
    }

    #[test]
    fn there_are_36_jumps() {
        assert_eq!(all_moves().len(), 36);
    }

    #[test]
    fn solvable_starts_agree_with_exhaustive_search() {
        let by_sat = solvable_starts();
        for (s, &sat) in by_sat.iter().enumerate() {
            assert_eq!(sat, search(s, None), "start {s}");
        }
    }

    #[test]
    fn bundled_instances_replay() {
        for (name, inst) in instances() {
            let cnf = encode(&inst);
            let model = encode::solve(&cnf).unwrap_or_else(|| panic!("{name} is solvable"));
            assert!(oxisat::check_model(&cnf, &model).is_ok(), "{name}");
            let sol = decode(&inst, &model);
            assert_eq!(sol.moves.len(), STEPS);
            verify(&inst, &sol).unwrap();
        }
    }

    #[test]
    fn every_reachable_final_hole_is_found_by_sat() {
        for s in 0..HOLES {
            for f in (0..HOLES).filter(|&f| search(s, Some(f))) {
                let inst = PegSolitaire {
                    start: s,
                    final_hole: Some(f),
                };
                let sol = solve(&inst).unwrap_or_else(|| panic!("start {s} final {f} is reachable"));
                verify(&inst, &sol).unwrap();
            }
        }
    }

    #[test]
    fn unreachable_final_hole_is_unsat() {
        // From hole 4 the last peg can only end in hole 12.
        assert!(!search(4, Some(0)));
        assert!(encode::solve(&encode_from(4, Some(0))).is_none());
    }

    #[test]
    #[ignore = "225 planning instances, many UNSAT; slow; run with --release -- --ignored"]
    fn every_start_final_pair_agrees_with_exhaustive_search() {
        for s in 0..HOLES {
            for f in 0..HOLES {
                let sat = encode::solve(&encode_from(s, Some(f))).is_some();
                assert_eq!(sat, search(s, Some(f)), "start {s} final {f}");
            }
        }
    }

    #[test]
    fn verify_rejects_bad_sequences() {
        let inst = PegSolitaire { start: 0, final_hole: None };
        let bad = Moves {
            moves: vec![Move { from: 0, over: 1, to: 3 }],
        };
        assert!(verify(&inst, &bad).is_err());
        let short = Moves {
            moves: vec![Move { from: 3, over: 1, to: 0 }],
        };
        assert!(verify(&inst, &short).is_err());
    }

    #[test]
    fn parse_rejects_malformed_input() {
        assert_eq!(
            parse("start 3\nfinal 0"),
            Ok(PegSolitaire {
                start: 3,
                final_hole: Some(0)
            })
        );
        assert!(parse("").is_err());
        assert!(parse("start 15").is_err());
        assert!(parse("start x").is_err());
        assert!(parse("start 1\nstart 2").is_err());
        assert!(parse("begin 1").is_err());
    }
}
