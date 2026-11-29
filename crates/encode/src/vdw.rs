//! van der Waerden numbers W(2, k).
//!
//! `W(2, k)` is the smallest `n` such that every 2-colouring of `1..=n` has a
//! monochromatic arithmetic progression `a, a+d, …, a+(k-1)d` (`d ≥ 1`).
//! Known values: W(2,3)=9, W(2,4)=35, W(2,5)=178, W(2,6)=1132.
//!
//! Variable `i` true means "number `i` is red". For every progression we
//! forbid "all red" and "all blue": one clause of negative and one of positive
//! literals.

use crate::cnf::{CnfExt, cnf_with_vars};
use oxisat::{Cnf, Lit, Var};

/// The canonical encoding:
/// both clauses for every progression, then the unit clause `[1]`, which
/// breaks the red/blue swap symmetry.
pub fn vdw(n: usize, k: usize) -> Cnf {
    vdw_with(n, k, true)
}

/// The encoding with or without fixing the colour of 1.
pub fn vdw_with(n: usize, k: usize, fix_first: bool) -> Cnf {
    let mut cnf = cnf_with_vars(n);
    for (a, d) in progressions(n, k) {
        let ap: Vec<Lit> = (0..k).map(|j| number(a + j * d)).collect();
        let negated: Vec<Lit> = ap.iter().map(|&x| !x).collect();
        cnf.add_clause(ap);
        cnf.add_clause(negated);
    }
    if fix_first {
        cnf.add_clause([number(1)]);
    }
    cnf
}

/// The literal "number `i` (1-based) is red": variable `i - 1`.
pub fn number(i: usize) -> Lit {
    Var((i - 1) as u32).pos_lit()
}

/// All `(a, d)` with `d ≥ 1` and `a + (k-1)·d ≤ n`, ordered by `a` then `d`.
pub fn progressions(n: usize, k: usize) -> impl Iterator<Item = (usize, usize)> {
    (1..=n).flat_map(move |a| (1..n).filter(move |&d| a + (k - 1) * d <= n).map(move |d| (a, d)))
}

/// A monochromatic progression of length `k`, as `(a, d)`, if there is one.
/// `colouring[i - 1]` is the colour of `i`.
pub fn monochromatic_progression(colouring: &[bool], k: usize) -> Option<(usize, usize)> {
    let n = colouring.len();
    progressions(n, k).find(|&(a, d)| {
        let first = colouring[a - 1];
        (1..k).all(|j| colouring[a + j * d - 1] == first)
    })
}

/// Result of [`brute_force`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BruteForce {
    /// Colourings examined: always `2^n`.
    pub examined: u64,
    /// Colourings without a monochromatic progression.
    pub valid: u64,
    /// The first valid colouring (true = red), if any.
    pub first: Option<Vec<bool>>,
}

/// Try all `2^n` colourings of `1..=n`; nothing is pruned.
pub fn brute_force(n: usize, k: usize) -> BruteForce {
    let mut result = BruteForce {
        examined: 0,
        valid: 0,
        first: None,
    };
    for bits in 0..1u64 << n {
        // Bit n-1-i is the colour of i+1, so the colour of n changes fastest.
        let colouring: Vec<bool> = (0..n).map(|i| bits >> (n - 1 - i) & 1 == 1).collect();
        result.examined += 1;
        if monochromatic_progression(&colouring, k).is_none() {
            result.valid += 1;
            if result.first.is_none() {
                result.first = Some(colouring);
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::brute::brute_force_sat;

    #[test]
    fn w_2_3_is_nine() {
        assert!(brute_force(8, 3).valid > 0);
        assert_eq!(brute_force(9, 3).valid, 0);
        assert!(brute_force_sat(&vdw(8, 3)).is_some());
        assert!(brute_force_sat(&vdw(9, 3)).is_none());
    }

    #[test]
    fn w_2_4_is_thirty_five() {
        let m = crate::solve::solve(&vdw(34, 4)).expect("1..34 can be 2-coloured");
        assert!(monochromatic_progression(&m, 4).is_none());
        assert!(crate::solve::solve(&vdw(35, 4)).is_none());
    }

    #[test]
    fn symmetry_halves_the_count() {
        for n in 1..=8 {
            let all = crate::brute::brute_force_count(&vdw_with(n, 3, false));
            let fixed = crate::brute::brute_force_count(&vdw_with(n, 3, true));
            assert_eq!(all, 2 * fixed);
            assert_eq!(all, brute_force(n, 3).valid);
        }
    }

    #[test]
    fn progression_count() {
        // Progressions of length 4 in 1..=35: sum over d of (35 - 3d).
        let expected: usize = (1..=11).map(|d| 35 - 3 * d).sum();
        assert_eq!(progressions(35, 4).count(), expected);
        assert_eq!(vdw(35, 4).clauses.len(), 2 * expected + 1);
    }
}
