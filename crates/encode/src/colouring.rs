//! Graph colouring, e.g. colouring the regions of a map so that neighbours differ.
//!
//! The literal `var(v, c, k)` of variable `v·k + c - 1` (vertex `v` 0-based, colour `c` 1-based)
//! means "vertex `v` has colour `c`". Each vertex gets exactly one colour, and
//! for every edge `{u, v}` and colour `c`: `¬x(u,c) ∨ ¬x(v,c)`.

use crate::cardinality::{AmoEncoding, exactly_one};
use crate::cnf::{CnfExt, cnf_with_vars};
use oxisat::{Cnf, Lit, Var};

/// An undirected graph with named vertices.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Graph {
    pub names: Vec<String>,
    /// Each edge once, as `(u, v)` with `u < v`.
    pub edges: Vec<(usize, usize)>,
}

impl Graph {
    /// Parse adjacency lines `Region: Neighbour Neighbour …`. `#` starts a
    /// comment. Vertices are numbered in order of first appearance and each
    /// border is stored once, however many times it is listed.
    pub fn parse(text: &str) -> Result<Graph, String> {
        let mut graph = Graph::default();
        for (lineno, raw) in text.lines().enumerate() {
            let line = raw.split('#').next().unwrap().trim();
            if line.is_empty() {
                continue;
            }
            let (head, rest) = line
                .split_once(':')
                .ok_or_else(|| format!("line {}: expected `Region: Neighbours`", lineno + 1))?;
            let u = graph.vertex(head.trim());
            for name in rest.split_whitespace() {
                let v = graph.vertex(name);
                if u == v {
                    return Err(format!("line {}: {name} borders itself", lineno + 1));
                }
                graph.add_edge(u, v);
            }
        }
        Ok(graph)
    }

    /// The index of the vertex called `name`, adding it if new.
    pub fn vertex(&mut self, name: &str) -> usize {
        match self.names.iter().position(|x| x == name) {
            Some(i) => i,
            None => {
                self.names.push(name.to_string());
                self.names.len() - 1
            }
        }
    }

    /// Add the edge `{u, v}` unless it is already present.
    pub fn add_edge(&mut self, u: usize, v: usize) {
        let e = (u.min(v), u.max(v));
        if !self.edges.contains(&e) {
            self.edges.push(e);
        }
    }

    pub fn num_vertices(&self) -> usize {
        self.names.len()
    }

    /// The neighbours of `v`.
    pub fn neighbours(&self, v: usize) -> Vec<usize> {
        self.edges
            .iter()
            .filter_map(|&(a, b)| {
                if a == v {
                    Some(b)
                } else if b == v {
                    Some(a)
                } else {
                    None
                }
            })
            .collect()
    }
}

/// "Vertex `v` (0-based) has colour `c` (1-based)" with `k` colours.
pub fn var(v: usize, c: usize, k: usize) -> Lit {
    Var((v * k + c - 1) as u32).pos_lit()
}

/// CNF for "the graph is `k`-colourable".
pub fn colouring_cnf(graph: &Graph, k: usize, encoding: AmoEncoding) -> Cnf {
    let mut cnf = cnf_with_vars(graph.num_vertices() * k);
    for v in 0..graph.num_vertices() {
        let lits: Vec<Lit> = (1..=k).map(|c| var(v, c, k)).collect();
        exactly_one(&mut cnf, &lits, encoding);
    }
    for &(u, v) in &graph.edges {
        for c in 1..=k {
            cnf.add_clause([!var(u, c, k), !var(v, c, k)]);
        }
    }
    cnf
}

/// Read the colour of each vertex (in `1..=k`) off a model.
pub fn decode(model: &[bool], graph: &Graph, k: usize) -> Vec<usize> {
    (0..graph.num_vertices())
        .map(|v| (1..=k).find(|&c| model[var(v, c, k).var().index()]).expect("uncoloured vertex"))
        .collect()
}

/// Independent checker: colours are in range and no edge joins equal colours.
pub fn is_proper_colouring(graph: &Graph, colours: &[usize], k: usize) -> bool {
    colours.len() == graph.num_vertices()
        && colours.iter().all(|&c| (1..=k).contains(&c))
        && graph.edges.iter().all(|&(u, v)| colours[u] != colours[v])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::brute::count_all_models as count_models;

    /// A wheel: a hub bordering an odd cycle of five needs four colours.
    const WHEEL: &str = "Hub: A B C D E\nA: B\nB: C\nC: D\nD: E\nE: A";

    #[test]
    fn parse_deduplicates_borders() {
        let g = Graph::parse("X: Y Z  # comment\nY: X\n\nZ: Y").unwrap();
        assert_eq!(g.names, ["X", "Y", "Z"]);
        assert_eq!(g.edges, [(0, 1), (0, 2), (1, 2)]);
        assert!(Graph::parse("X Y").is_err());
        assert!(Graph::parse("X: X").is_err());
    }

    #[test]
    fn odd_wheel_needs_four_colours() {
        let g = Graph::parse(WHEEL).unwrap();
        // Colourings of a wheel with 5 spokes and k colours: k · P(C5, k-1), where
        // P(C5, q) = (q-1)^5 - (q-1) is the chromatic polynomial of the 5-cycle.
        let expected = |k: u128| k * ((k - 2).pow(5) - (k - 2));
        for encoding in [AmoEncoding::Pairwise, AmoEncoding::Sequential] {
            assert_eq!(count_models(&colouring_cnf(&g, 3, encoding)).models, 0);
            // The sequential counter's auxiliary variables are determined once
            // exactly one colour is chosen, so models still equal colourings.
            assert_eq!(count_models(&colouring_cnf(&g, 4, encoding)).models, expected(4));
            assert_eq!(count_models(&colouring_cnf(&g, 5, encoding)).models, expected(5));
        }
        let m = crate::brute::brute_force_sat(&colouring_cnf(&g, 4, AmoEncoding::Pairwise));
        assert!(is_proper_colouring(&g, &decode(&m.unwrap(), &g, 4), 4));
    }
}
