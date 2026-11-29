//! The Zebra puzzle (Life International, 1962), often called Einstein's puzzle.
//!
//! Five houses in a row, numbered 1 (left) to 5 (right). Each house has one
//! value from each of five groups (nationality, colour, drink, smoke, pet),
//! and each value belongs to exactly one house. Fourteen clues follow; the
//! questions are who drinks water and who owns the zebra.
//!
//! Variable `var(g, v, h) = 25g + 5v + h` (all 0-based; DIMACS adds 1) means "value `v`
//! of group `g` is in house `h`". Each value is in exactly one house and each
//! house has exactly one value of each group; the clues add a few clauses each.

use encode::{AmoEncoding, CnfExt, cnf_with_vars, exactly_one};
use oxisat::{Cnf, Lit, Var};
use std::fmt::Write as _;

pub const HOUSES: usize = 5;

/// The five attribute groups.
pub const GROUPS: [&str; 5] = ["nationality", "colour", "drink", "smoke", "pet"];

/// The values of each group, in the order used for variable numbering.
pub const VALUES: [[&str; 5]; 5] = [
    ["Englishman", "Spaniard", "Ukrainian", "Norwegian", "Japanese"],
    ["red", "green", "ivory", "yellow", "blue"],
    ["coffee", "tea", "milk", "orange juice", "water"],
    ["Old Gold", "Kools", "Chesterfields", "Lucky Strike", "Parliaments"],
    ["dog", "snails", "fox", "horse", "zebra"],
];

/// An attribute value, written as `(group, value)` indices.
pub type Attr = (usize, usize);

/// Look up an attribute by its value name.
pub fn attr(name: &str) -> Attr {
    for (g, values) in VALUES.iter().enumerate() {
        if let Some(v) = values.iter().position(|&x| x == name) {
            return (g, v);
        }
    }
    panic!("unknown attribute {name}")
}

/// The kinds of clue in the puzzle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Clue {
    /// Both attributes are in the same house.
    Same(Attr, Attr),
    /// The first attribute's house is immediately right of the second's.
    RightOf(Attr, Attr),
    /// The two attributes are in adjacent houses.
    NextTo(Attr, Attr),
    /// The attribute is in the given house (0-based).
    At(Attr, usize),
}

/// Clues 2–15 of the original puzzle (clue 1 is "there are five houses").
pub fn clues() -> Vec<(u8, &'static str, Clue)> {
    use Clue::*;
    let a = attr;
    vec![
        (2, "The Englishman lives in the red house.", Same(a("Englishman"), a("red"))),
        (3, "The Spaniard owns the dog.", Same(a("Spaniard"), a("dog"))),
        (4, "Coffee is drunk in the green house.", Same(a("coffee"), a("green"))),
        (5, "The Ukrainian drinks tea.", Same(a("Ukrainian"), a("tea"))),
        (
            6,
            "The green house is immediately to the right of the ivory house.",
            RightOf(a("green"), a("ivory")),
        ),
        (7, "The Old Gold smoker owns snails.", Same(a("Old Gold"), a("snails"))),
        (8, "Kools are smoked in the yellow house.", Same(a("Kools"), a("yellow"))),
        (9, "Milk is drunk in the middle house.", At(a("milk"), 2)),
        (10, "The Norwegian lives in the first house.", At(a("Norwegian"), 0)),
        (
            11,
            "The man who smokes Chesterfields lives in the house next to the man with the fox.",
            NextTo(a("Chesterfields"), a("fox")),
        ),
        (
            12,
            "Kools are smoked in the house next to the house where the horse is kept.",
            NextTo(a("Kools"), a("horse")),
        ),
        (
            13,
            "The Lucky Strike smoker drinks orange juice.",
            Same(a("Lucky Strike"), a("orange juice")),
        ),
        (14, "The Japanese smokes Parliaments.", Same(a("Japanese"), a("Parliaments"))),
        (15, "The Norwegian lives next to the blue house.", NextTo(a("Norwegian"), a("blue"))),
    ]
}

/// "Attribute `(g, v)` is in house `h`" (all 0-based).
pub fn var((g, v): Attr, h: usize) -> Lit {
    Var((25 * g + 5 * v + h) as u32).pos_lit()
}

/// The 125 placement variables (the decision variables; there are no others).
pub fn placement_vars() -> Vec<Var> {
    encode::first_vars(125)
}

/// The full CNF: permutation constraints plus all clues.
pub fn encode() -> Cnf {
    encode_without(&[])
}

/// The CNF with the clues numbered in `dropped` left out (for experiments
/// such as "which clues are necessary?").
pub fn encode_without(dropped: &[u8]) -> Cnf {
    let mut cnf = cnf_with_vars(125);
    for g in 0..5 {
        for v in 0..5 {
            let houses: Vec<Lit> = (0..HOUSES).map(|h| var((g, v), h)).collect();
            exactly_one(&mut cnf, &houses, AmoEncoding::Pairwise);
        }
        for h in 0..HOUSES {
            let values: Vec<Lit> = (0..5).map(|v| var((g, v), h)).collect();
            exactly_one(&mut cnf, &values, AmoEncoding::Pairwise);
        }
    }
    for (n, _, clue) in clues() {
        if !dropped.contains(&n) {
            encode_clue(&mut cnf, clue);
        }
    }
    cnf
}

fn encode_clue(cnf: &mut Cnf, clue: Clue) {
    let houses = 0..HOUSES as i64;
    // `a` in house h implies `b` in one of the houses h + d for d in `offsets`.
    let mut implies_near = |a: Attr, b: Attr, offsets: &[i64]| {
        for h in houses.clone() {
            let mut clause = vec![!var(a, h as usize)];
            for d in offsets {
                if houses.contains(&(h + d)) {
                    clause.push(var(b, (h + d) as usize));
                }
            }
            cnf.add_clause(clause);
        }
    };
    match clue {
        Clue::Same(a, b) => {
            implies_near(a, b, &[0]);
            implies_near(b, a, &[0]);
        }
        Clue::RightOf(a, b) => {
            implies_near(a, b, &[-1]);
            implies_near(b, a, &[1]);
        }
        Clue::NextTo(a, b) => {
            implies_near(a, b, &[-1, 1]);
            implies_near(b, a, &[-1, 1]);
        }
        Clue::At(a, h) => cnf.add_clause([var(a, h)]),
    }
}

/// A complete assignment: `houses[g][h]` is the value of group `g` in house `h`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Solution {
    pub houses: [[usize; HOUSES]; 5],
}

impl Solution {
    /// The house (0-based) holding attribute `a`.
    pub fn house_of(&self, (g, v): Attr) -> usize {
        self.houses[g].iter().position(|&x| x == v).expect("not a permutation")
    }

    /// The value of group `g` in the house holding attribute `a`.
    pub fn value_with(&self, g: usize, a: Attr) -> &'static str {
        VALUES[g][self.houses[g][self.house_of(a)]]
    }
}

/// Read the solution off a model.
pub fn decode(model: &[bool]) -> Solution {
    let mut houses = [[0; HOUSES]; 5];
    for (g, row) in houses.iter_mut().enumerate() {
        for (h, slot) in row.iter_mut().enumerate() {
            *slot = (0..5).find(|&v| model[var((g, v), h).var().index()]).expect("empty house");
        }
    }
    Solution { houses }
}

/// Independent checker: each group is a permutation and every clue holds,
/// judged on the house numbers directly.
pub fn verify(s: &Solution) -> bool {
    let permutations = s.houses.iter().all(|row| {
        let mut seen = [false; 5];
        row.iter().all(|&v| v < 5 && !std::mem::replace(&mut seen[v], true))
    });
    permutations && clues().iter().all(|&(_, _, clue)| clue_holds(s, clue))
}

fn clue_holds(s: &Solution, clue: Clue) -> bool {
    let at = |a| s.house_of(a) as i64;
    match clue {
        Clue::Same(a, b) => at(a) == at(b),
        Clue::RightOf(a, b) => at(a) == at(b) + 1,
        Clue::NextTo(a, b) => (at(a) - at(b)).abs() == 1,
        Clue::At(a, h) => at(a) == h as i64,
    }
}

/// Solve with oxisat.
pub fn solve() -> Option<Solution> {
    encode::solve(&encode()).map(|m| decode(&m))
}

/// The clause forbidding `s`: not all of its 25 true placements at once
/// (the model is determined by them).
pub fn blocking_clause(s: &Solution) -> Vec<Lit> {
    (0..5)
        .flat_map(|g| (0..HOUSES).map(move |h| (g, h)))
        .map(|(g, h)| !var((g, s.houses[g][h]), h))
        .collect()
}

/// Solve, then add a clause blocking that solution and solve again.
/// Returns the solution and whether it is the only one.
pub fn solve_unique() -> Option<(Solution, bool)> {
    let mut cnf = encode();
    let solution = decode(&encode::solve(&cnf)?);
    cnf.add_clause(blocking_clause(&solution));
    let unique = encode::solve(&cnf).is_none();
    Some((solution, unique))
}

/// Count solutions (up to `limit`) with blocking clauses on the placement variables.
pub fn count_solutions(limit: usize) -> usize {
    encode::count_models(&encode(), &placement_vars(), limit)
}

/// The solution as a table, one row per group.
pub fn render(s: &Solution) -> String {
    let mut lines = vec![format!("{:<12}", "house")];
    for h in 1..=HOUSES {
        write!(lines[0], "| {h:<14}").unwrap();
    }
    for (g, name) in GROUPS.iter().enumerate() {
        let mut line = format!("{name:<12}");
        for h in 0..HOUSES {
            write!(line, "| {:<14}", VALUES[g][s.houses[g][h]]).unwrap();
        }
        lines.push(line);
    }
    lines.iter().map(|l| format!("{}\n", l.trim_end())).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn norwegian_drinks_water_and_japanese_owns_zebra() {
        let (s, unique) = solve_unique().expect("the puzzle has a solution");
        assert!(verify(&s));
        assert!(unique);
        assert_eq!(s.value_with(0, attr("water")), "Norwegian");
        assert_eq!(s.value_with(0, attr("zebra")), "Japanese");
        // The full known solution, house by house.
        assert_eq!(
            s.houses[0].map(|v| VALUES[0][v]),
            ["Norwegian", "Ukrainian", "Englishman", "Spaniard", "Japanese"]
        );
        assert_eq!(s.houses[1].map(|v| VALUES[1][v]), ["yellow", "blue", "red", "ivory", "green"]);
    }

    #[test]
    fn verify_rejects_a_wrong_solution() {
        let (mut s, _) = solve_unique().unwrap();
        s.houses[4].swap(0, 4); // swap the fox and the zebra
        assert!(!verify(&s));
    }

    #[test]
    fn dropping_clue_10_allows_other_solutions() {
        // Dropping clue 10 (Norwegian first) must leave several solutions.
        let mut cnf = encode_without(&[10]);
        let first = decode(&encode::solve(&cnf).unwrap());
        cnf.add_clause(blocking_clause(&first));
        assert!(encode::solve(&cnf).is_some());
        assert!(encode::count_models(&encode_without(&[10]), &placement_vars(), 10) > 1);
    }

    #[test]
    fn the_solution_is_unique_by_counting() {
        assert_eq!(count_solutions(10), 1);
        let s = solve().unwrap();
        assert!(verify(&s));
        assert_eq!(s.value_with(0, attr("water")), "Norwegian");
        assert_eq!(s.value_with(0, attr("zebra")), "Japanese");
    }
}
