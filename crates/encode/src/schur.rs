//! Schur numbers.
//!
//! `S(k)` is the largest `n` such that `1..=n` can be coloured with `k` colours
//! without a monochromatic solution of `a + b = c` (a *sum-free* colouring).
//! Known values: S(1)=1, S(2)=4, S(3)=13, S(4)=44 (Baumert 1965), S(5)=160
//! (Heule 2017).
//!
//! The literal `var(i, c, k)` of variable `(i - 1)·k + c - 1` (0-based; DIMACS `(i - 1)·k + c`) means "number `i` has colour `c`".
//! The basic encoding is
//!
//! - every number gets at least one colour: `x(i,1) ∨ … ∨ x(i,k)`;
//! - for `a ≤ b`, `a + b ≤ n` and every colour `c`: `¬x(a,c) ∨ ¬x(b,c) ∨ ¬x(a+b,c)`.
//!
//! At-most-one colour per number is not needed: if a number has several
//! colours, keeping any one of them still gives a sum-free colouring.

use crate::cardinality::{AmoEncoding, at_most_one};
use crate::cnf::{CnfExt, cnf_with_vars};
use oxisat::{Cnf, Lit, Var};

/// "Number `i` has colour `c`" (both 1-based) with `k` colours.
pub fn var(i: usize, c: usize, k: usize) -> Lit {
    Var(((i - 1) * k + c - 1) as u32).pos_lit()
}

/// How to break the symmetry that permutes the `k` colours.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Symmetry {
    /// No symmetry breaking: every colouring appears `k!` times up to renaming.
    None,
    /// Fix the colour of 1 to colour 1 (unit clause `x(1,1)`).
    /// Removes a factor `k` of the `k!` symmetric copies.
    FixFirst,
    /// Colours are used in order of first appearance: colour `c ≥ 2` may be
    /// used at `i` only if colour `c - 1` was used at some `j < i`. Every class
    /// of colourings related by renaming keeps exactly one member.
    ColourOrder,
}

/// Encoding options for [`schur_with`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SchurOptions {
    /// Add at-most-one colour per number (needed to count colourings exactly).
    pub at_most_one: Option<AmoEncoding>,
    pub symmetry: Symmetry,
}

/// The canonical encoding used throughout the series: at-least-one, sum-free clauses, and
/// `x(1,1)`.
pub fn schur(n: usize, k: usize) -> Cnf {
    schur_with(
        n,
        k,
        SchurOptions {
            at_most_one: None,
            symmetry: Symmetry::FixFirst,
        },
    )
}

/// The Schur encoding with explicit options.
///
/// Clause order: at-least-one per number, then the sum-free clauses, then the
/// symmetry-breaking clauses, then at-most-one. When `a = b` the clause
/// `¬x(a,c) ∨ ¬x(a,c) ∨ ¬x(2a,c)` repeats a literal (oxisat removes the duplicate when the clause is added).
pub fn schur_with(n: usize, k: usize, options: SchurOptions) -> Cnf {
    let mut cnf = cnf_with_vars(n * k);
    for i in 1..=n {
        cnf.add_clause((1..=k).map(|c| var(i, c, k)).collect::<Vec<_>>());
    }
    for a in 1..=n {
        for b in a..=n.saturating_sub(a) {
            for c in 1..=k {
                cnf.add_clause([!var(a, c, k), !var(b, c, k), !var(a + b, c, k)]);
            }
        }
    }
    match options.symmetry {
        Symmetry::None => {}
        Symmetry::FixFirst => cnf.add_clause([var(1, 1, k)]),
        Symmetry::ColourOrder => {
            for c in 2..=k {
                for i in 1..=n {
                    let mut clause = vec![!var(i, c, k)];
                    clause.extend((1..i).map(|j| var(j, c - 1, k)));
                    cnf.add_clause(clause);
                }
            }
        }
    }
    if let Some(encoding) = options.at_most_one {
        for i in 1..=n {
            let lits: Vec<Lit> = (1..=k).map(|c| var(i, c, k)).collect();
            at_most_one(&mut cnf, &lits, encoding);
        }
    }
    cnf
}

/// Read a colouring off a model: number `i` gets the smallest colour it has.
/// `result[i - 1]` is the colour of `i`, in `1..=k`.
pub fn decode(model: &[bool], n: usize, k: usize) -> Vec<usize> {
    (1..=n)
        .map(|i| (1..=k).find(|&c| model[var(i, c, k).var().index()]).expect("model violates at-least-one"))
        .collect()
}

/// A monochromatic `a + b = c` (with `a ≤ b`) if there is one.
/// `colouring[i - 1]` is the colour of `i`.
pub fn monochromatic_sum(colouring: &[usize]) -> Option<(usize, usize, usize)> {
    let n = colouring.len();
    let colour = |i: usize| colouring[i - 1];
    for a in 1..=n {
        for b in a..=n.saturating_sub(a) {
            if colour(a) == colour(b) && colour(b) == colour(a + b) {
                return Some((a, b, a + b));
            }
        }
    }
    None
}

/// Independent checker: every colour is in `1..=k` and no `a + b = c` is
/// monochromatic. It reads the colouring directly, not any CNF.
pub fn is_schur_colouring(colouring: &[usize], k: usize) -> bool {
    colouring.iter().all(|&c| (1..=k).contains(&c)) && monochromatic_sum(colouring).is_none()
}

/// The numbers of each colour: `classes[c - 1]` lists the numbers coloured `c`.
pub fn colour_classes(colouring: &[usize], k: usize) -> Vec<Vec<usize>> {
    let mut classes = vec![Vec::new(); k];
    for (i, &c) in colouring.iter().enumerate() {
        classes[c - 1].push(i + 1);
    }
    classes
}

/// Result of [`brute_force`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BruteForce {
    /// Colourings examined: always `k^n`, nothing is pruned.
    pub examined: u64,
    /// Sum-free colourings found.
    pub valid: u64,
    /// The first sum-free colouring in enumeration order, if any.
    pub first: Option<Vec<usize>>,
}

/// Try all `k^n` colourings of `1..=n` and check each with [`monochromatic_sum`].
///
/// Nothing is pruned and no symmetry is used: this is the definition of
/// `S(k) ≥ n` checked literally. Colourings are enumerated like an odometer,
/// with the colour of `n` changing fastest.
pub fn brute_force(n: usize, k: usize) -> BruteForce {
    let mut colouring = vec![1; n];
    let mut result = BruteForce {
        examined: 0,
        valid: 0,
        first: None,
    };
    loop {
        result.examined += 1;
        if monochromatic_sum(&colouring).is_none() {
            result.valid += 1;
            if result.first.is_none() {
                result.first = Some(colouring.clone());
            }
        }
        // Advance the odometer; stop after the last colouring.
        let Some(pos) = colouring.iter().rposition(|&c| c < k) else {
            return result;
        };
        colouring[pos] += 1;
        for c in &mut colouring[pos + 1..] {
            *c = 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::brute::{brute_force_sat, count_all_models as count_models};

    #[test]
    fn schur_two_is_four() {
        assert!(brute_force(4, 2).valid > 0);
        assert_eq!(brute_force(5, 2).valid, 0);
        assert_eq!(brute_force(5, 2).examined, 32);
        // The CNF agrees: n = 4 satisfiable, n = 5 not.
        assert!(brute_force_sat(&schur(4, 2)).is_some());
        assert!(brute_force_sat(&schur(5, 2)).is_none());
    }

    #[test]
    fn schur_three_is_thirteen() {
        assert!(brute_force(13, 3).valid > 0);
        assert_eq!(brute_force(14, 3).valid, 0);
        let m = crate::solve::solve(&schur(13, 3)).expect("1..13 is 3-colourable");
        assert!(is_schur_colouring(&decode(&m, 13, 3), 3));
        assert!(crate::solve::solve(&schur(14, 3)).is_none());
    }

    #[test]
    fn schur_four_44_is_colourable() {
        let cnf = schur(44, 4);
        let m = crate::solve::solve(&cnf).expect("1..44 is 4-colourable");
        assert!(oxisat::check_model(&cnf, &m).is_ok());
        assert!(is_schur_colouring(&decode(&m, 44, 4), 4));
    }

    /// About 2.4 million conflicts (run with `cargo test --release -- --ignored`).
    #[test]
    #[ignore]
    fn schur_four_45_is_not_colourable() {
        assert!(crate::solve::solve(&schur(45, 4)).is_none());
    }

    #[test]
    fn decoded_models_pass_the_checker() {
        for n in 1..=8 {
            if let Some(m) = brute_force_sat(&schur(n, 2)) {
                assert!(is_schur_colouring(&decode(&m, n, 2), 2));
            }
        }
    }

    #[test]
    fn clause_counts() {
        // n=44, k=4: 44 ALO + 4·(number of a ≤ b with a + b ≤ 44) + 1.
        let pairs: usize = (1..=22).map(|a| 44 - 2 * a + 1).sum();
        assert_eq!(pairs, 484);
        let cnf = schur(44, 4);
        assert_eq!(cnf.num_vars, 176);
        assert_eq!(cnf.clauses.len(), 44 + 4 * 484 + 1);
    }

    #[test]
    fn exact_counting_matches_brute_force() {
        // With at-most-one the models are exactly the colourings.
        for n in 1..=9 {
            let none = SchurOptions {
                at_most_one: Some(AmoEncoding::Pairwise),
                symmetry: Symmetry::None,
            };
            let counted = count_models(&schur_with(n, 3, none)).models;
            assert_eq!(counted, brute_force(n, 3).valid as u128, "n={n}");
        }
    }

    #[test]
    fn symmetry_breaking_keeps_one_per_class() {
        for n in 1..=9 {
            let all = brute_force(n, 3);
            let options = |symmetry| SchurOptions {
                at_most_one: Some(AmoEncoding::Pairwise),
                symmetry,
            };
            let ordered = count_models(&schur_with(n, 3, options(Symmetry::ColourOrder))).models;
            let fixed = count_models(&schur_with(n, 3, options(Symmetry::FixFirst))).models;
            // FixFirst keeps exactly the colourings with colour(1) = 1: a third.
            assert_eq!(fixed * 3, all.valid as u128);
            // ColourOrder keeps one colouring per renaming class: each class has
            // 3!/(3-u)! members, where u is the number of colours used.
            let classes = count_classes(n);
            assert_eq!(ordered, classes, "n={n}");
        }
    }

    /// Number of renaming classes, computed by brute force via canonical form.
    fn count_classes(n: usize) -> u128 {
        let mut count = 0;
        let mut colouring = vec![1; n];
        loop {
            if monochromatic_sum(&colouring).is_none() && is_canonical(&colouring) {
                count += 1;
            }
            let Some(pos) = colouring.iter().rposition(|&c| c < 3) else {
                return count;
            };
            colouring[pos] += 1;
            for c in &mut colouring[pos + 1..] {
                *c = 1;
            }
        }
    }

    /// Colours appear in the order 1, 2, 3 of first use.
    fn is_canonical(colouring: &[usize]) -> bool {
        let mut next = 1;
        for &c in colouring {
            if c > next {
                return false;
            }
            if c == next {
                next += 1;
            }
        }
        true
    }
}
