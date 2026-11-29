//! A tiny deterministic PRNG (SplitMix64) and random formulas, so tests and
//! experiments are reproducible without external crates.

use crate::formula::{self, Formula};

/// SplitMix64: a small, fast generator with good statistical quality.
#[derive(Clone, Debug)]
pub struct Rng(u64);

impl Rng {
    /// A generator started from `seed`; equal seeds give equal sequences.
    pub fn new(seed: u64) -> Rng {
        Rng(seed)
    }

    /// The next 64 random bits.
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A number in `0..n` (`n > 0`). The slight modulo bias is irrelevant here.
    pub fn below(&mut self, n: usize) -> usize {
        (self.next_u64() % n as u64) as usize
    }

    /// `true` with probability `num / den`.
    pub fn chance(&mut self, num: u64, den: u64) -> bool {
        self.next_u64() % den < num
    }
}

/// A random formula of depth at most `max_depth` over variables `x1..x{num_vars}`.
///
/// Every connective appears, and the constants ⊤/⊥ appear occasionally, so the
/// formulas exercise every case of the recursive functions.
pub fn random_formula(rng: &mut Rng, num_vars: usize, max_depth: usize) -> Formula {
    if max_depth == 0 || rng.chance(1, 4) {
        return match rng.below(20) {
            0 => Formula::True,
            1 => Formula::False,
            _ => formula::var(&format!("x{}", 1 + rng.below(num_vars))),
        };
    }
    let connective = rng.below(5);
    let a = random_formula(rng, num_vars, max_depth - 1);
    if connective == 0 {
        return formula::not(a);
    }
    let b = random_formula(rng, num_vars, max_depth - 1);
    match connective {
        1 => formula::and(a, b),
        2 => formula::or(a, b),
        3 => formula::implies(a, b),
        _ => formula::iff(a, b),
    }
}
