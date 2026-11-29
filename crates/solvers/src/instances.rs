//! Benchmark families used to exercise the solvers, generated in-process.
//!
//! The clause order and variable numbering follow `prototype/gen.py`
//! exactly, because a CDCL run (and so its conflict count) depends on both.
//! The `encode` crate builds the same formulas with more options; these
//! plain copies keep the solver crate self-contained.

use sat_core::Cnf;

/// Schur: colour `1..=n` with `k` colours so that no `x + y = z` (x ≤ y) is
/// monochromatic. Variable `(i - 1) * k + c` means "i has colour c"; the unit
/// clause at the end fixes the colour of 1 (colour symmetry).
pub fn schur(n: usize, k: usize) -> Cnf {
    let v = |i: usize, c: usize| ((i - 1) * k + c) as i32;
    let mut clauses: Vec<Vec<i32>> = (1..=n).map(|i| (1..=k).map(|c| v(i, c)).collect()).collect();
    for a in 1..=n {
        for b in a..=n.saturating_sub(a) {
            for c in 1..=k {
                clauses.push(vec![-v(a, c), -v(b, c), -v(a + b, c)]);
            }
        }
    }
    clauses.push(vec![v(1, 1)]);
    Cnf { num_vars: n * k, clauses }
}

/// van der Waerden W(2, k): 2-colour `1..=n` (variable i true = colour 1)
/// with no monochromatic arithmetic progression of length `k`. The unit
/// clause fixes the colour of 1.
pub fn vdw(n: usize, k: usize) -> Cnf {
    let mut clauses = Vec::new();
    for a in 1..=n {
        for d in 1..n {
            if a + (k - 1) * d <= n {
                let ap: Vec<i32> = (0..k).map(|j| (a + j * d) as i32).collect();
                let negated: Vec<i32> = ap.iter().map(|&x| -x).collect();
                clauses.push(ap);
                clauses.push(negated);
            }
        }
    }
    clauses.push(vec![1]);
    Cnf { num_vars: n, clauses }
}

/// Number of the edge variable for `{i, j}` (`i < j < n`), in the order
/// `(0,1), (0,2), …, (0,n-1), (1,2), …` used by [`ramsey`].
pub fn edge_var(n: usize, i: usize, j: usize) -> i32 {
    debug_assert!(i < j && j < n);
    (i * n - i * (i + 1) / 2 + (j - i)) as i32
}

/// Ramsey R(k, k) > n: 2-colour the edges of K_n (edge variable true = red)
/// with no monochromatic K_k.
pub fn ramsey(n: usize, k: usize) -> Cnf {
    let mut clauses = Vec::new();
    for s in subsets(n, k) {
        let edges: Vec<i32> = pairs(&s).map(|(i, j)| edge_var(n, i, j)).collect();
        clauses.push(edges.clone());
        clauses.push(edges.iter().map(|&x| -x).collect());
    }
    Cnf {
        num_vars: n * n.saturating_sub(1) / 2,
        clauses,
    }
}

/// All `k`-subsets of `0..n` in lexicographic order (as `itertools.combinations`).
fn subsets(n: usize, k: usize) -> Vec<Vec<usize>> {
    fn extend(start: usize, n: usize, k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        for x in start..n {
            cur.push(x);
            extend(x + 1, n, k, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    extend(0, n, k, &mut Vec::new(), &mut out);
    out
}

fn pairs(s: &[usize]) -> impl Iterator<Item = (usize, usize)> + '_ {
    (0..s.len()).flat_map(move |i| (i + 1..s.len()).map(move |j| (s[i], s[j])))
}

/// The pigeonhole principle PHP(p, h): put `p` pigeons into `h` holes, at
/// most one pigeon per hole. Unsatisfiable when `p > h`. Variable
/// `i * h + j + 1` means "pigeon i sits in hole j".
pub fn pigeonhole(pigeons: usize, holes: usize) -> Cnf {
    let x = |i: usize, j: usize| (i * holes + j + 1) as i32;
    let mut clauses: Vec<Vec<i32>> = (0..pigeons).map(|i| (0..holes).map(|j| x(i, j)).collect()).collect();
    for j in 0..holes {
        for a in 0..pigeons {
            for b in a + 1..pigeons {
                clauses.push(vec![-x(a, j), -x(b, j)]);
            }
        }
    }
    Cnf {
        num_vars: pigeons * holes,
        clauses,
    }
}

/// A tiny deterministic PRNG (xorshift64), enough for generating instances.
#[derive(Clone, Debug)]
pub struct Rng(u64);

impl Rng {
    /// A zero seed would stay zero forever, so it is replaced by a constant.
    pub fn new(seed: u64) -> Rng {
        Rng(if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed })
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// Uniform-ish integer in `0..bound`.
    pub fn below(&mut self, bound: usize) -> usize {
        (self.next_u64() % bound as u64) as usize
    }
}

/// Random 3-SAT: `m` clauses over `n` variables, three distinct variables
/// per clause, each negated with probability 1/2. Around `m ≈ 4.26 n` half
/// of the instances are satisfiable (the phase transition).
pub fn random_3sat(rng: &mut Rng, n: usize, m: usize) -> Cnf {
    let clauses = (0..m)
        .map(|_| {
            let mut vars: Vec<usize> = Vec::new();
            while vars.len() < 3 {
                let v = rng.below(n) + 1;
                if !vars.contains(&v) {
                    vars.push(v);
                }
            }
            vars.iter().map(|&v| if rng.below(2) == 0 { v as i32 } else { -(v as i32) }).collect()
        })
        .collect();
    Cnf { num_vars: n, clauses }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes_match_gen_py() {
        // Header lines of the files written by prototype/gen.py.
        let s = schur(45, 4);
        assert_eq!((s.num_vars, s.clauses.len()), (180, 2070));
        let w = vdw(35, 4);
        assert_eq!((w.num_vars, w.clauses.len()), (35, 375));
        let r = ramsey(17, 4);
        assert_eq!((r.num_vars, r.clauses.len()), (136, 4760));
        assert_eq!(edge_var(17, 0, 1), 1);
        assert_eq!(edge_var(17, 15, 16), 136);
    }

    #[test]
    fn pigeonhole_shape() {
        let p = pigeonhole(4, 3);
        assert_eq!(p.num_vars, 12);
        assert_eq!(p.clauses.len(), 4 + 3 * 6);
    }
}
