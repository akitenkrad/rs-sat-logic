//! The semantics of propositional logic.
//!
//! A *valuation* assigns a truth value to each variable. The value of a formula
//! under a valuation is defined by structural recursion (the truth tables of
//! the connectives). A formula is *satisfiable* if some valuation makes it true
//! and *valid* (a tautology) if every valuation does. Only the variables that
//! occur in a formula matter, so with `n` variables it suffices to check `2^n`
//! valuations — which is exactly what the functions here do.

use crate::formula::Formula::{self, *};
use std::collections::BTreeMap;

/// A valuation: the truth value of each variable, by name.
pub type Valuation = BTreeMap<String, bool>;

impl Formula {
    /// The truth value of the formula under `v`. Panics on a variable missing from `v`.
    pub fn eval(&self, v: &Valuation) -> bool {
        match self {
            True => true,
            False => false,
            Var(x) => *v.get(x).unwrap_or_else(|| panic!("variable {x} has no value")),
            Not(a) => !a.eval(v),
            And(a, b) => a.eval(v) && b.eval(v),
            Or(a, b) => a.eval(v) || b.eval(v),
            Implies(a, b) => !a.eval(v) || b.eval(v),
            Iff(a, b) => a.eval(v) == b.eval(v),
        }
    }
}

/// All `2^n` valuations of the given variables, in binary counting order with
/// the *last* variable changing fastest (the usual truth-table layout).
pub fn all_valuations(vars: &[String]) -> impl Iterator<Item = Valuation> + '_ {
    let n = vars.len();
    assert!(n < 64, "too many variables to enumerate");
    (0..1u64 << n).map(move |bits| vars.iter().enumerate().map(|(i, x)| (x.clone(), bits >> (n - 1 - i) & 1 == 1)).collect())
}

/// Every valuation of the formula's variables that makes it true.
pub fn models(f: &Formula) -> Vec<Valuation> {
    let vars: Vec<String> = f.variables().into_iter().collect();
    all_valuations(&vars).filter(|v| f.eval(v)).collect()
}

/// `f` is satisfiable: some valuation makes it true.
pub fn is_satisfiable(f: &Formula) -> bool {
    let vars: Vec<String> = f.variables().into_iter().collect();
    all_valuations(&vars).any(|v| f.eval(&v))
}

/// `f` is valid: every valuation makes it true.
///
/// Validity and unsatisfiability are dual: `f` is valid iff `¬f` is
/// unsatisfiable. This function checks the definition directly, so the tests
/// can confirm the duality instead of assuming it.
pub fn is_valid(f: &Formula) -> bool {
    let vars: Vec<String> = f.variables().into_iter().collect();
    all_valuations(&vars).all(|v| f.eval(&v))
}

/// `premises ⊨ conclusion`: every valuation satisfying all premises satisfies the conclusion.
pub fn entails(premises: &[Formula], conclusion: &Formula) -> bool {
    let mut vars = conclusion.variables();
    for p in premises {
        vars.extend(p.variables());
    }
    let vars: Vec<String> = vars.into_iter().collect();
    all_valuations(&vars)
        .filter(|v| premises.iter().all(|p| p.eval(v)))
        .all(|v| conclusion.eval(&v))
}

/// `a ≡ b`: the two formulas have the same value under every valuation.
pub fn equivalent(a: &Formula, b: &Formula) -> bool {
    is_valid(&crate::formula::iff(a.clone(), b.clone()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formula::*;
    use crate::random::{Rng, random_formula};

    #[test]
    fn classic_tautologies_and_contradictions() {
        let (p, q) = (var("P"), var("Q"));
        let excluded_middle = or(p.clone(), not(p.clone()));
        let peirce = implies(implies(implies(p.clone(), q.clone()), p.clone()), p.clone());
        let contradiction = and(p.clone(), not(p.clone()));
        assert!(is_valid(&excluded_middle));
        assert!(is_valid(&peirce));
        assert!(!is_satisfiable(&contradiction));
        assert!(is_satisfiable(&implies(p.clone(), q.clone())));
        assert!(!is_valid(&implies(p.clone(), q.clone())));
        assert!(is_valid(&True) && !is_satisfiable(&False));
    }

    #[test]
    fn validity_is_dual_to_unsatisfiability() {
        let mut rng = Rng::new(2026);
        for _ in 0..300 {
            let f = random_formula(&mut rng, 4, 4);
            assert_eq!(is_valid(&f), !is_satisfiable(&not(f.clone())), "{f}");
            assert_eq!(is_satisfiable(&f), !is_valid(&not(f.clone())), "{f}");
        }
    }

    #[test]
    fn de_morgan_and_entailment() {
        let (p, q) = (var("P"), var("Q"));
        assert!(equivalent(&not(and(p.clone(), q.clone())), &or(not(p.clone()), not(q.clone()))));
        assert!(!equivalent(&implies(p.clone(), q.clone()), &implies(q.clone(), p.clone())));
        // Modus ponens: P, P → Q ⊨ Q.
        assert!(entails(&[p.clone(), implies(p.clone(), q.clone())], &q));
        assert!(!entails(&[implies(p.clone(), q.clone())], &q));
    }

    #[test]
    fn truth_table_order() {
        let vars = vec!["A".to_string(), "B".to_string()];
        let rows: Vec<(bool, bool)> = all_valuations(&vars).map(|v| (v["A"], v["B"])).collect();
        assert_eq!(rows, [(false, false), (false, true), (true, false), (true, true)]);
    }
}
