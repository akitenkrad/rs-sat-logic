//! Deciding satisfiability, validity and entailment with oxisat.
//!
//! The formula goes through the Tseitin transformation and oxisat decides the
//! CNF. Validity and entailment reduce to unsatisfiability:
//!
//! - `φ` is valid iff `¬φ` is unsatisfiable;
//! - `Γ ⊨ φ` iff `Γ ∧ ¬φ` is unsatisfiable.
//!
//! [`crate::semantics`] decides the same questions by enumerating every
//! valuation; the tests check that both agree.

use crate::cnf::tseitin;
use crate::formula::{Formula, and_all, not};
use crate::semantics::Valuation;

/// A model of `f` found by oxisat, restricted to the variables of `f`.
pub fn find_model(f: &Formula) -> Option<Valuation> {
    let t = tseitin(f);
    encode::solve(&t.cnf).map(|m| t.valuation_from_model(&m))
}

/// `f` has a model (decided by oxisat).
pub fn is_satisfiable_sat(f: &Formula) -> bool {
    find_model(f).is_some()
}

/// `f` is true under every valuation: `¬f` is UNSAT.
pub fn is_valid_sat(f: &Formula) -> bool {
    !is_satisfiable_sat(&not(f.clone()))
}

/// `premises ⊨ conclusion`: `premises ∧ ¬conclusion` is UNSAT.
pub fn entails_sat(premises: &[Formula], conclusion: &Formula) -> bool {
    let mut parts = premises.to_vec();
    parts.push(not(conclusion.clone()));
    !is_satisfiable_sat(&and_all(parts))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formula::{implies, var};
    use crate::random::{Rng, random_formula};
    use crate::semantics::{entails, is_satisfiable, is_valid};

    #[test]
    fn agrees_with_truth_tables() {
        let mut rng = Rng::new(11);
        for _ in 0..300 {
            let f = random_formula(&mut rng, 4, 4);
            assert_eq!(is_satisfiable_sat(&f), is_satisfiable(&f), "{f}");
            assert_eq!(is_valid_sat(&f), is_valid(&f), "{f}");
            if let Some(v) = find_model(&f) {
                assert!(f.eval(&v), "{f}");
            }
            let g = random_formula(&mut rng, 4, 3);
            assert_eq!(
                entails_sat(std::slice::from_ref(&f), &g),
                entails(std::slice::from_ref(&f), &g),
                "{f} ⊨ {g}"
            );
        }
    }

    #[test]
    fn validity_and_unsatisfiability_are_dual() {
        let mut rng = Rng::new(5);
        for _ in 0..300 {
            let f = random_formula(&mut rng, 3, 4);
            // f is valid iff ¬f is unsatisfiable, and f is unsatisfiable iff ¬f is valid.
            assert_eq!(is_valid_sat(&f), !is_satisfiable_sat(&not(f.clone())), "{f}");
            assert_eq!(!is_satisfiable_sat(&f), is_valid_sat(&not(f.clone())), "{f}");
        }
        // Modus ponens: {P, P → Q} ⊨ Q, but {P → Q, Q} ⊭ P.
        let (p, q) = (var("P"), var("Q"));
        assert!(entails_sat(&[p.clone(), implies(p.clone(), q.clone())], &q));
        assert!(!entails_sat(&[implies(p.clone(), q.clone()), q], &p));
    }
}
