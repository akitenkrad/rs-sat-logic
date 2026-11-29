//! SplitMix64: a tiny, fast, deterministic PRNG (Steele, Lea, Flood 2014),
//! so that generated instances are reproducible without external crates.

use crate::cnf::{CnfExt, cnf_with_vars};
use oxisat::{Cnf, Var};

#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub fn new(seed: u64) -> Self {
        SplitMix64 { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Uniform integer in `0..n` (`n > 0`).
    pub fn below(&mut self, n: usize) -> usize {
        ((self.next_u64() as u128 * n as u128) >> 64) as usize
    }

    /// Uniform float in `[0, 1)`.
    pub fn next_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / (1u64 << 53) as f64
    }

    /// Fisher–Yates shuffle.
    pub fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            let j = self.below(i + 1);
            items.swap(i, j);
        }
    }

    /// A random permutation of `0..n`.
    pub fn permutation(&mut self, n: usize) -> Vec<usize> {
        let mut p: Vec<usize> = (0..n).collect();
        self.shuffle(&mut p);
        p
    }
}

/// Random 3-SAT: `m` clauses over `n` variables, three distinct variables per
/// clause, each negated with probability 1/2. Around `m ≈ 4.26 n` about half
/// of the instances are satisfiable (the phase transition).
pub fn random_3sat(rng: &mut SplitMix64, n: usize, m: usize) -> Cnf {
    let mut cnf = cnf_with_vars(n);
    for _ in 0..m {
        let mut vars: Vec<usize> = Vec::new();
        while vars.len() < 3 {
            let v = rng.below(n);
            if !vars.contains(&v) {
                vars.push(v);
            }
        }
        let clause: Vec<_> = vars
            .iter()
            .map(|&v| {
                if rng.below(2) == 0 {
                    Var(v as u32).pos_lit()
                } else {
                    Var(v as u32).neg_lit()
                }
            })
            .collect();
        cnf.add_clause(clause);
    }
    cnf
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deterministic_and_in_range() {
        let mut a = SplitMix64::new(42);
        let mut b = SplitMix64::new(42);
        for _ in 0..100 {
            let x = a.below(7);
            assert_eq!(x, b.below(7));
            assert!(x < 7);
        }
        let mut p = SplitMix64::new(1).permutation(10);
        p.sort();
        assert_eq!(p, (0..10).collect::<Vec<_>>());
        let f = random_3sat(&mut SplitMix64::new(3), 20, 85);
        assert_eq!((f.num_vars, f.clauses.len()), (20, 85));
    }
}
