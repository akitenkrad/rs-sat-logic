//! Clauses as sorted literal lists, and the resolution rule.

/// A clause: DIMACS literals sorted by variable (then sign), without
/// duplicates and without a complementary pair. The empty clause is ⊥.
pub type Clause = Vec<i32>;

/// Sort and deduplicate the literals; `None` if the clause is a tautology
/// (contains both `x` and `¬x`), since such a clause carries no information.
pub fn normalize(lits: &[i32]) -> Option<Clause> {
    let mut c: Clause = lits.to_vec();
    c.sort_by_key(|&l| (l.unsigned_abs(), l));
    c.dedup();
    if c.windows(2).any(|w| w[0] == -w[1]) { None } else { Some(c) }
}

/// The variables on which `c` and `d` clash (`x ∈ c`, `¬x ∈ d` or vice versa).
pub fn clashes(c: &[i32], d: &[i32]) -> Vec<u32> {
    let (mut i, mut j, mut out) = (0, 0, Vec::new());
    while i < c.len() && j < d.len() {
        let (a, b) = (c[i].unsigned_abs(), d[j].unsigned_abs());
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
pub fn resolve(c: &[i32], d: &[i32], x: u32) -> Option<Clause> {
    let merged: Vec<i32> = c.iter().chain(d).copied().filter(|l| l.unsigned_abs() != x).collect();
    normalize(&merged)
}

/// `x3` or `¬x3`.
pub fn literal_name(lit: i32) -> String {
    if lit > 0 { format!("x{lit}") } else { format!("¬x{}", -lit) }
}

/// A clause as `x1 ∨ ¬x2`, or `⊥` if empty, naming literals with `name`.
pub fn clause_string(c: &[i32], name: &dyn Fn(i32) -> String) -> String {
    if c.is_empty() {
        "⊥".to_string()
    } else {
        c.iter().map(|&l| name(l)).collect::<Vec<_>>().join(" ∨ ")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalize_sorts_and_detects_tautologies() {
        assert_eq!(normalize(&[3, -1, 3, 2]), Some(vec![-1, 2, 3]));
        assert_eq!(normalize(&[1, -1]), None);
        assert_eq!(normalize(&[]), Some(vec![]));
    }

    #[test]
    fn resolution_rule() {
        assert_eq!(clashes(&[1, 2], &[-1, 3]), [1]);
        assert_eq!(resolve(&[1, 2], &[-1, 3], 1), Some(vec![2, 3]));
        assert_eq!(resolve(&[1], &[-1], 1), Some(vec![]));
        // Two clashes: the resolvent on either variable is a tautology.
        assert_eq!(clashes(&[1, 2], &[-1, -2]), [1, 2]);
        assert_eq!(resolve(&[1, 2], &[-1, -2], 1), None);
        assert_eq!(clause_string(&[-1, 2], &literal_name), "¬x1 ∨ x2");
    }
}
