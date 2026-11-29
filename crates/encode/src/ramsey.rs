//! Ramsey numbers R(k, k) and the pigeonhole principle.
//!
//! `R(k, k)` is the smallest `n` such that every red/blue colouring of the
//! edges of the complete graph `K_n` contains a monochromatic `K_k`. Known
//! values: R(3,3)=6, R(4,4)=18. "R(k,k) > n" is satisfiable: colour the edges
//! so that no `k` vertices have all their edges the same colour.
//!
//! The pigeonhole principle PHP(p, h) says `p` pigeons do not fit into `h`
//! holes with at most one pigeon per hole when `p > h`. Its CNF is the classic
//! example of a formula whose resolution refutations are exponentially long
//! (Haken 1985).

use crate::cnf::{CnfExt, cnf_with_vars};
use oxisat::{Cnf, Lit, Var};

/// The variable of edge `{i, j}` (`i < j < n`), in the order
/// `(0,1), (0,2), …, (0,n-1), (1,2), …`.
pub fn edge_var(n: usize, i: usize, j: usize) -> Var {
    debug_assert!(i < j && j < n);
    Var((i * n - i * (i + 1) / 2 + (j - i) - 1) as u32)
}

/// "R(k, k) > n": 2-colour the edges of `K_n` (edge variable true = red) with
/// no monochromatic `K_k`. Two clauses per `k`-subset of vertices, in
/// lexicographic order of the subsets.
pub fn ramsey(n: usize, k: usize) -> Cnf {
    let mut cnf = cnf_with_vars(n * n.saturating_sub(1) / 2);
    for s in subsets(n, k) {
        let edges: Vec<Lit> = pairs(&s).map(|(i, j)| edge_var(n, i, j).pos_lit()).collect();
        cnf.add_clause(&edges);
        cnf.add_clause(edges.iter().map(|&x| !x).collect::<Vec<_>>());
    }
    cnf
}

/// A monochromatic `K_k` in an edge colouring of `K_n`, if there is one.
/// `red[edge_var(n, i, j)]` is the colour of `{i, j}`.
pub fn monochromatic_clique(n: usize, k: usize, red: &[bool]) -> Option<Vec<usize>> {
    subsets(n, k).into_iter().find(|s| {
        let colours: Vec<bool> = pairs(s).map(|(i, j)| red[edge_var(n, i, j).index()]).collect();
        colours.iter().all(|&c| c) || colours.iter().all(|&c| !c)
    })
}

/// Brute force over all `2^(n(n-1)/2)` edge colourings: is there one without
/// a monochromatic `K_k`? Feasible up to `n = 6` (32,768 colourings).
pub fn brute_force_exists(n: usize, k: usize) -> bool {
    let m = n * n.saturating_sub(1) / 2;
    assert!(m < 32, "too many edges to enumerate");
    (0..1u64 << m).any(|bits| {
        let red: Vec<bool> = (0..m).map(|e| bits >> e & 1 == 1).collect();
        monochromatic_clique(n, k, &red).is_none()
    })
}

/// All `k`-subsets of `0..n` in lexicographic order.
pub fn subsets(n: usize, k: usize) -> Vec<Vec<usize>> {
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

/// "Pigeon `i` sits in hole `j`" in PHP(·, `holes`).
pub fn pigeon_var(holes: usize, i: usize, j: usize) -> Var {
    Var((i * holes + j) as u32)
}

/// PHP(p, h): every pigeon sits in some hole, no hole holds two pigeons.
/// Unsatisfiable when `p > h`.
pub fn pigeonhole(pigeons: usize, holes: usize) -> Cnf {
    let x = |i, j| pigeon_var(holes, i, j).pos_lit();
    let mut cnf = cnf_with_vars(pigeons * holes);
    for i in 0..pigeons {
        cnf.add_clause((0..holes).map(|j| x(i, j)).collect::<Vec<_>>());
    }
    for j in 0..holes {
        for a in 0..pigeons {
            for b in a + 1..pigeons {
                cnf.add_clause([!x(a, j), !x(b, j)]);
            }
        }
    }
    cnf
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::brute::brute_force_sat;
    use crate::solve::solve;

    #[test]
    fn sizes() {
        let r = ramsey(17, 4);
        assert_eq!((r.num_vars, r.clauses.len()), (136, 4760));
        assert_eq!(edge_var(17, 0, 1), Var(0));
        assert_eq!(edge_var(17, 15, 16), Var(135));
        let p = pigeonhole(4, 3);
        assert_eq!((p.num_vars, p.clauses.len()), (12, 4 + 3 * 6));
    }

    #[test]
    fn r33_is_six() {
        // Brute force on the colourings themselves, and on the CNF.
        assert!(brute_force_exists(5, 3));
        assert!(!brute_force_exists(6, 3));
        assert!(brute_force_sat(&ramsey(5, 3)).is_some());
        assert!(brute_force_sat(&ramsey(6, 3)).is_none());
        // oxisat agrees, and its colouring of K5 passes the checker.
        let m = solve(&ramsey(5, 3)).unwrap();
        assert!(monochromatic_clique(5, 3, &m).is_none());
        assert!(solve(&ramsey(6, 3)).is_none());
    }

    #[test]
    fn pigeonhole_is_unsat_exactly_when_crowded() {
        for h in 1..=5 {
            assert!(solve(&pigeonhole(h, h)).is_some());
            assert!(solve(&pigeonhole(h + 1, h)).is_none());
            if h <= 3 {
                assert!(brute_force_sat(&pigeonhole(h + 1, h)).is_none());
            }
        }
    }
}
