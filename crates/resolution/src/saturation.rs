//! Saturation: derive every resolvent until ⊥ appears or nothing new does.
//!
//! Round 0 is the input. In round `r` every pair of clauses with at least one
//! member from round `r - 1` is resolved, so each pair is tried exactly once.
//! If a round adds nothing, the clause set is closed under resolution without
//! containing ⊥, and by refutation completeness the input is satisfiable.

use crate::clause::{Clause, clashes, clause_string, literal_name, normalize, resolve};
use oxisat::{Cnf, Var};
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

/// When to give up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Stop as soon as this many distinct clauses are stored.
    pub max_clauses: usize,
    /// Stop after this many rounds.
    pub max_rounds: usize,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits {
            max_clauses: 100_000,
            max_rounds: 100,
        }
    }
}

/// How saturation ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// ⊥ was derived: the input is unsatisfiable.
    Refuted,
    /// Closed under resolution without ⊥: the input is satisfiable.
    Saturated,
    /// A limit was hit before either conclusion.
    LimitReached,
}

/// One stored clause and how it was obtained.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub clause: Clause,
    /// `None` for input clauses; otherwise the two premises (indices into
    /// [`Saturation::steps`]) and the variable resolved on.
    pub parents: Option<(usize, usize, Var)>,
}

/// Counters for one round.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RoundStats {
    pub round: usize,
    /// Pairs of clauses that clash on exactly one variable (useful resolutions).
    pub resolutions: u64,
    /// Resolvents that were new (not already stored).
    pub new_clauses: usize,
    /// Distinct clauses stored at the end of the round.
    pub total_clauses: usize,
}

/// The full record of a saturation run.
#[derive(Clone, Debug)]
pub struct Saturation {
    pub outcome: Outcome,
    pub steps: Vec<Step>,
    pub rounds: Vec<RoundStats>,
}

/// Run saturation on `cnf` within `limits`.
pub fn saturate(cnf: &Cnf, limits: Limits) -> Saturation {
    let mut run = Run {
        steps: Vec::new(),
        seen: HashSet::new(),
    };
    for c in &cnf.clauses {
        if let Some(c) = normalize(c) {
            run.add(c, None);
        }
    }
    let mut rounds = vec![RoundStats {
        round: 0,
        resolutions: 0,
        new_clauses: run.steps.len(),
        total_clauses: run.steps.len(),
    }];
    let finish = |run: Run, rounds, outcome| Saturation {
        outcome,
        steps: run.steps,
        rounds,
    };
    if run.steps.iter().any(|s| s.clause.is_empty()) {
        return finish(run, rounds, Outcome::Refuted);
    }
    let mut new_start = 0;
    for round in 1..=limits.max_rounds {
        let new_end = run.steps.len();
        let mut stats = RoundStats {
            round,
            resolutions: 0,
            new_clauses: 0,
            total_clauses: 0,
        };
        for i in new_start..new_end {
            for j in 0..i {
                let pivots = clashes(&run.steps[i].clause, &run.steps[j].clause);
                if pivots.len() != 1 {
                    continue;
                }
                stats.resolutions += 1;
                let Some(r) = resolve(&run.steps[i].clause, &run.steps[j].clause, pivots[0]) else {
                    continue;
                };
                let empty = r.is_empty();
                if run.add(r, Some((i, j, pivots[0]))) {
                    stats.new_clauses += 1;
                }
                let full = run.steps.len() >= limits.max_clauses;
                if empty || full {
                    stats.total_clauses = run.steps.len();
                    rounds.push(stats);
                    let outcome = if empty { Outcome::Refuted } else { Outcome::LimitReached };
                    return finish(run, rounds, outcome);
                }
            }
        }
        stats.total_clauses = run.steps.len();
        rounds.push(stats);
        if stats.new_clauses == 0 {
            return finish(run, rounds, Outcome::Saturated);
        }
        new_start = new_end;
    }
    finish(run, rounds, Outcome::LimitReached)
}

struct Run {
    steps: Vec<Step>,
    seen: HashSet<Clause>,
}

impl Run {
    /// Store `clause` unless already present; returns whether it was new.
    fn add(&mut self, clause: Clause, parents: Option<(usize, usize, Var)>) -> bool {
        if !self.seen.insert(clause.clone()) {
            return false;
        }
        self.steps.push(Step { clause, parents });
        true
    }
}

/// A refutation: the steps needed to derive ⊥, in derivation order.
#[derive(Clone, Debug)]
pub struct Proof {
    /// Each line is a clause; derived lines refer to earlier lines by index.
    pub lines: Vec<Step>,
}

impl Saturation {
    /// The refutation, keeping only the ancestors of ⊥, if one was found.
    pub fn proof(&self) -> Option<Proof> {
        let root = self.steps.iter().position(|s| s.clause.is_empty())?;
        let mut needed = vec![false; self.steps.len()];
        mark(&self.steps, root, &mut needed);
        // Parents always precede children, so index order is a valid order.
        let mut renumber = HashMap::new();
        let mut lines = Vec::new();
        for (i, step) in self.steps.iter().enumerate().filter(|(i, _)| needed[*i]) {
            let parents = step.parents.map(|(a, b, x)| (renumber[&a], renumber[&b], x));
            renumber.insert(i, lines.len());
            lines.push(Step {
                clause: step.clause.clone(),
                parents,
            });
        }
        Some(Proof { lines })
    }
}

fn mark(steps: &[Step], i: usize, needed: &mut [bool]) {
    if needed[i] {
        return;
    }
    needed[i] = true;
    if let Some((a, b, _)) = steps[i].parents {
        mark(steps, a, needed);
        mark(steps, b, needed);
    }
}

impl Proof {
    /// Number of resolution steps (derived lines).
    pub fn num_resolutions(&self) -> usize {
        self.lines.iter().filter(|s| s.parents.is_some()).count()
    }

    /// The input clauses the refutation uses.
    pub fn num_inputs(&self) -> usize {
        self.lines.len() - self.num_resolutions()
    }

    /// A numbered derivation, one line per clause, literals named by `name`.
    pub fn derivation(&self, name: &dyn Fn(oxisat::Lit) -> String) -> String {
        let mut out = String::new();
        for (i, step) in self.lines.iter().enumerate() {
            let c = clause_string(&step.clause, name);
            match step.parents {
                None => writeln!(out, "{:>3}. {c}    (input)", i + 1).unwrap(),
                Some((a, b, x)) => {
                    let x = name(x.pos_lit());
                    writeln!(out, "{:>3}. {c}    (from {} and {} on {x})", i + 1, a + 1, b + 1).unwrap()
                }
            }
        }
        out
    }

    /// The refutation drawn as a tree with ⊥ at the root. Shared lemmas are
    /// drawn again where they are reused, which is what makes tree-like
    /// proofs larger than DAG-like ones.
    pub fn tree(&self, name: &dyn Fn(oxisat::Lit) -> String) -> String {
        let mut out = String::new();
        self.draw(self.lines.len() - 1, "", "", name, &mut out);
        out
    }

    /// The default rendering with literals named `x1`, `¬x2`.
    pub fn tree_default(&self) -> String {
        self.tree(&literal_name)
    }

    fn draw(&self, i: usize, head: &str, tail: &str, name: &dyn Fn(oxisat::Lit) -> String, out: &mut String) {
        let step = &self.lines[i];
        let c = clause_string(&step.clause, name);
        match step.parents {
            None => writeln!(out, "{head}{c}").unwrap(),
            Some((a, b, x)) => {
                writeln!(out, "{head}{c}    [on {}]", name(x.pos_lit())).unwrap();
                self.draw(a, &format!("{tail}├─ "), &format!("{tail}│  "), name, out);
                self.draw(b, &format!("{tail}└─ "), &format!("{tail}   "), name, out);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use encode::brute::brute_force_sat;
    use encode::cnf_from_dimacs as cnf;
    use oxisat::Lit;

    /// Replay a proof: every derived line must be the resolvent of its premises.
    fn check_proof(input: &Cnf, proof: &Proof) {
        let inputs: HashSet<Clause> = input.clauses.iter().filter_map(|c| normalize(c)).collect();
        for (i, step) in proof.lines.iter().enumerate() {
            match step.parents {
                None => assert!(inputs.contains(&step.clause)),
                Some((a, b, x)) => {
                    assert!(a < i && b < i);
                    let r = resolve(&proof.lines[a].clause, &proof.lines[b].clause, x);
                    assert_eq!(r.as_ref(), Some(&step.clause));
                }
            }
        }
        assert!(proof.lines.last().unwrap().clause.is_empty());
    }

    #[test]
    fn refutes_all_sign_patterns() {
        // All four clauses over p, q: unsatisfiable.
        let f = cnf(2, &[&[1, 2], &[-1, 2], &[1, -2], &[-1, -2]]);
        let run = saturate(&f, Limits::default());
        assert_eq!(run.outcome, Outcome::Refuted);
        let proof = run.proof().unwrap();
        check_proof(&f, &proof);
        assert_eq!(proof.num_resolutions(), 3);
        assert!(proof.tree_default().starts_with("⊥    [on x"));
    }

    #[test]
    fn saturates_a_satisfiable_set() {
        let f = cnf(3, &[&[1, 2], &[-1, 3], &[-2, -3], &[2, 3]]);
        assert!(brute_force_sat(&f).is_some());
        let run = saturate(&f, Limits::default());
        assert_eq!(run.outcome, Outcome::Saturated);
        assert!(run.proof().is_none());
    }

    #[test]
    fn agrees_with_brute_force_on_small_cnfs() {
        // Deterministic pseudo-random 3-CNFs over 5 variables.
        let mut state = 12345u64;
        let mut next = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) as i32
        };
        let mut counts = [0, 0];
        for _ in 0..60 {
            let clauses: Vec<Vec<Lit>> = (0..26)
                .map(|_| {
                    (0..3)
                        .map(|_| Lit::from_dimacs((next() % 5 + 1) * if next() % 2 == 0 { 1 } else { -1 }).unwrap())
                        .collect()
                })
                .collect();
            let f = Cnf { num_vars: 5, clauses };
            let run = saturate(
                &f,
                Limits {
                    max_clauses: 1_000_000,
                    max_rounds: 1000,
                },
            );
            let sat = brute_force_sat(&f).is_some();
            counts[usize::from(sat)] += 1;
            assert_eq!(run.outcome, if sat { Outcome::Saturated } else { Outcome::Refuted });
            if let Some(proof) = run.proof() {
                check_proof(&f, &proof);
            }
        }
        assert!(counts[0] >= 10 && counts[1] >= 10, "unbalanced test set {counts:?}");
    }

    #[test]
    fn limit_is_reported() {
        let f = cnf(2, &[&[1, 2], &[-1, 2], &[1, -2], &[-1, -2]]);
        let run = saturate(
            &f,
            Limits {
                max_clauses: 5,
                max_rounds: 10,
            },
        );
        assert_eq!(run.outcome, Outcome::LimitReached);
    }
}
