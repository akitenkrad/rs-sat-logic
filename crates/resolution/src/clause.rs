//! Clauses as sorted literal lists, and the resolution rule.

use oxisat::{Lit, Var};

/// A clause: literals sorted (by variable, then sign), without duplicates and
/// without a complementary pair. The empty clause is ⊥.
pub type Clause = Vec<Lit>;

/// Sort and deduplicate the literals; `None` if the clause is a tautology
/// (contains both `x` and `¬x`), since such a clause carries no information.
pub fn normalize(lits: &[Lit]) -> Option<Clause> {
    let mut c: Clause = lits.to_vec();
    c.sort_unstable();
    c.dedup();
    if c.windows(2).any(|w| w[0] == !w[1]) { None } else { Some(c) }
}

/// The variables on which `c` and `d` clash (`x ∈ c`, `¬x ∈ d` or vice versa).
pub fn clashes(c: &[Lit], d: &[Lit]) -> Vec<Var> {
    let (mut i, mut j, mut out) = (0, 0, Vec::new());
    while i < c.len() && j < d.len() {
        let (a, b) = (c[i].var(), d[j].var());
        if a < b {
            i += 1;
        } else if b < a {
            j += 1;
        } else {
            if c[i] != d[j] {
                out.push(a);
            }
            i += 1;
            j += 1;
        }
    }
    out
}

/// The resolvent of `c` and `d` on variable `x`: `(c ∖ {±x}) ∪ (d ∖ {±x})`.
///
/// Returns `None` if it is a tautology. When two clauses clash on more than
/// one variable every resolvent is a tautology, so only single clashes matter.
pub fn resolve(c: &[Lit], d: &[Lit], x: Var) -> Option<Clause> {
    let merged: Vec<Lit> = c.iter().chain(d).copied().filter(|l| l.var() != x).collect();
    normalize(&merged)
}

/// `x3` or `¬x3` (1-based, as in DIMACS).
pub fn literal_name(l: Lit) -> String {
    if l.sign() {
        format!("¬x{}", l.var().index() + 1)
    } else {
        format!("x{}", l.var().index() + 1)
    }
}

/// A clause as `x1 ∨ ¬x2`, or `⊥` if empty, naming literals with `name`.
pub fn clause_string(c: &[Lit], name: &dyn Fn(Lit) -> String) -> String {
    if c.is_empty() {
        "⊥".to_string()
    } else {
        c.iter().map(|&l| name(l)).collect::<Vec<_>>().join(" ∨ ")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn c(ds: &[i32]) -> Clause {
        ds.iter().map(|&d| Lit::from_dimacs(d).unwrap()).collect()
    }

    #[test]
    fn normalize_sorts_and_detects_tautologies() {
        assert_eq!(normalize(&c(&[3, -1, 3, 2])), Some(c(&[-1, 2, 3])));
        assert_eq!(normalize(&c(&[1, -1])), None);
        assert_eq!(normalize(&[]), Some(vec![]));
    }

    #[test]
    fn resolution_rule() {
        assert_eq!(clashes(&c(&[1, 2]), &c(&[-1, 3])), [Var(0)]);
        assert_eq!(resolve(&c(&[1, 2]), &c(&[-1, 3]), Var(0)), Some(c(&[2, 3])));
        assert_eq!(resolve(&c(&[1]), &c(&[-1]), Var(0)), Some(vec![]));
        // Two clashes: the resolvent on either variable is a tautology.
        assert_eq!(clashes(&c(&[1, 2]), &c(&[-1, -2])), [Var(0), Var(1)]);
        assert_eq!(resolve(&c(&[1, 2]), &c(&[-1, -2]), Var(0)), None);
        assert_eq!(clause_string(&c(&[-1, 2]), &literal_name), "¬x1 ∨ x2");
    }
}
