//! Knights and knaves (in the style of Raymond Smullyan).
//!
//! On the island every inhabitant is a knight, who always tells the truth, or
//! a knave, who always lies. With the variable `A` meaning "A is a knight",
//! "A says S" is exactly the formula `A ↔ S`: if A is a knight then S is
//! true, and if A is a knave then S is false. A puzzle is the conjunction of
//! these equivalences, and its solutions are its models.

use logic::{Formula, and, and_all, iff, implies, not, or, or_all, var};

/// One statement: who says it, the wording, and its content as a formula.
pub struct Statement {
    pub speaker: &'static str,
    pub text: &'static str,
    pub content: Formula,
}

/// A puzzle: inhabitants and their statements.
pub struct Puzzle {
    pub title: &'static str,
    pub people: Vec<&'static str>,
    pub statements: Vec<Statement>,
}

impl Puzzle {
    /// `⋀ (speaker ↔ content)` over all statements.
    pub fn formula(&self) -> Formula {
        and_all(self.statements.iter().map(|s| iff(var(s.speaker), s.content.clone())))
    }
}

fn say(speaker: &'static str, text: &'static str, content: Formula) -> Statement {
    Statement { speaker, text, content }
}

/// At least `k` of the named people are knights: a disjunction over all
/// `k`-element groups of the conjunction of their variables.
fn at_least(k: usize, people: &[&str]) -> Formula {
    or_all(groups(people, k).into_iter().map(|g| and_all(g.into_iter().map(var))))
}

fn groups<'a>(people: &[&'a str], k: usize) -> Vec<Vec<&'a str>> {
    if k == 0 {
        return vec![vec![]];
    }
    if people.len() < k {
        return vec![];
    }
    let mut with: Vec<Vec<&str>> = groups(&people[1..], k - 1);
    for g in &mut with {
        g.insert(0, people[0]);
    }
    with.extend(groups(&people[1..], k));
    with
}

/// The puzzles of episodes 1 and 2. The first three have a unique solution;
/// the last two show a puzzle with no solution and one with two.
pub fn puzzles() -> Vec<Puzzle> {
    let (a, b, c, d) = (|| var("A"), || var("B"), || var("C"), || var("D"));
    vec![
        Puzzle {
            title: "Two at the ferry",
            people: vec!["A", "B"],
            statements: vec![say("A", "B is a knave.", not(b())), say("B", "A and I are the same kind.", iff(a(), b()))],
        },
        Puzzle {
            title: "Three at the well",
            people: vec!["A", "B", "C"],
            statements: vec![
                say("A", "If B is a knight, then C is a knight.", implies(b(), c())),
                say("B", "C is a knave.", not(c())),
                say("C", "A and B are different kinds.", not(iff(a(), b()))),
            ],
        },
        Puzzle {
            title: "Three on the hill",
            people: vec!["A", "B", "C"],
            statements: vec![
                say("A", "B and C are the same kind.", iff(b(), c())),
                say("B", "C is a knave.", not(c())),
                say("C", "If A is a knight, then B is a knight.", implies(a(), b())),
            ],
        },
        Puzzle {
            title: "Four at the market",
            people: vec!["A", "B", "C", "D"],
            statements: vec![
                say("A", "B and C are both knaves.", and(not(b()), not(c()))),
                say("B", "D is a knight.", d()),
                say("C", "A is a knight or D is a knave.", or(a(), not(d()))),
                say("D", "At least three of us four are knights.", at_least(3, &["A", "B", "C", "D"])),
            ],
        },
        Puzzle {
            title: "The impossible islander",
            people: vec!["A"],
            statements: vec![say("A", "I am a knave.", not(a()))],
        },
        Puzzle {
            title: "The boastful islander",
            people: vec!["A"],
            statements: vec![say("A", "I am a knight.", a())],
        },
    ]
}

/// The known answers (true = knight) of each puzzle, in [`puzzles`] order.
pub fn expected_solutions() -> Vec<Vec<Vec<bool>>> {
    vec![
        vec![vec![true, false]],
        vec![vec![true, false, true]],
        vec![vec![false, false, true]],
        vec![vec![false, false, true, false]],
        vec![],
        vec![vec![false], vec![true]],
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use logic::models;

    #[test]
    fn answers_match_hand_solutions() {
        for (puzzle, expected) in puzzles().iter().zip(expected_solutions()) {
            let found: Vec<Vec<bool>> = models(&puzzle.formula())
                .iter()
                .map(|v| puzzle.people.iter().map(|p| v[*p]).collect())
                .collect();
            assert_eq!(found, expected, "{}", puzzle.title);
        }
    }

    #[test]
    fn at_least_three_of_four() {
        let f = at_least(3, &["A", "B", "C", "D"]);
        assert_eq!(models(&f).len(), 5); // C(4,3) + C(4,4)
    }
}
