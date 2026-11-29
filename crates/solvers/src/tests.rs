//! Cross-checks between the four solvers.

use crate::{Drat, Limits, Outcome, cdcl, cdcl_basic, dpll, dpll2wl};
use sat_core::{Cnf, check_model, count_models};

/// The instance generators of `prototype/gen.py`.
fn schur(n: usize, k: usize) -> Cnf {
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

fn vdw(n: usize, k: usize) -> Cnf {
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

fn ramsey(n: usize, k: usize) -> Cnf {
    let mut edge = std::collections::BTreeMap::new();
    for i in 0..n {
        for j in i + 1..n {
            let id = edge.len() as i32 + 1;
            edge.insert((i, j), id);
        }
    }
    let mut clauses = Vec::new();
    for s in subsets(n, k) {
        let es: Vec<i32> = pairs(&s).map(|p| edge[&p]).collect();
        clauses.push(es.clone());
        clauses.push(es.iter().map(|&x| -x).collect());
    }
    Cnf {
        num_vars: edge.len(),
        clauses,
    }
}

fn subsets(n: usize, k: usize) -> Vec<Vec<usize>> {
    if k == 0 {
        return vec![vec![]];
    }
    let mut out = Vec::new();
    for last in k - 1..n {
        for mut s in subsets(last, k - 1) {
            s.push(last);
            out.push(s);
        }
    }
    out.sort();
    out
}

fn pairs(s: &[usize]) -> impl Iterator<Item = (usize, usize)> + '_ {
    (0..s.len()).flat_map(move |i| (i + 1..s.len()).map(move |j| (s[i], s[j])))
}

/// Random 3-SAT with `m` clauses over `n` variables (distinct variables per clause).
fn random_3sat(state: &mut u64, n: usize, m: usize) -> Cnf {
    let mut next = |bound: usize| {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        (*state % bound as u64) as usize
    };
    let clauses = (0..m)
        .map(|_| {
            let mut vars: Vec<usize> = Vec::new();
            while vars.len() < 3 {
                let v = next(n) + 1;
                if !vars.contains(&v) {
                    vars.push(v);
                }
            }
            vars.iter().map(|&v| if next(2) == 0 { v as i32 } else { -(v as i32) }).collect()
        })
        .collect();
    Cnf { num_vars: n, clauses }
}

/// Run all four solvers (and the reference model counter); check that they
/// agree and that every model satisfies the CNF. Returns satisfiability.
fn agree(cnf: &Cnf, name: &str) -> bool {
    let reference = count_models(cnf).models > 0;
    let (d, _, trace1) = dpll::solve_traced(cnf, &Limits::default());
    let (w, _, trace2) = dpll2wl::solve_traced(cnf, &Limits::default());
    assert_eq!(trace1, trace2, "{name}: dpll and dpll2wl decided differently");
    let answers = [
        ("dpll", d.model().map(<[bool]>::to_vec)),
        ("dpll2wl", w.model().map(<[bool]>::to_vec)),
        ("cdcl_basic", cdcl_basic::solve(cnf, None).0),
        ("cdcl", cdcl::solve(cnf, &cdcl::Options::default(), None).0),
    ];
    assert!(d != Outcome::Unknown && w != Outcome::Unknown);
    for (solver, model) in &answers {
        assert_eq!(model.is_some(), reference, "{name}: {solver} disagrees");
        if let Some(m) = model {
            assert!(check_model(cnf, m), "{name}: {solver} returned a wrong model");
        }
    }
    reference
}

#[test]
fn random_3sat_near_the_threshold() {
    let mut state = 0x5EED_2026_1129u64;
    let (mut sat, mut unsat) = (0, 0);
    for i in 0..240 {
        let n = 12 + i % 9; // 12..=20 variables
        let m = (n as f64 * 4.26).round() as usize;
        if agree(&random_3sat(&mut state, n, m), &format!("random #{i}")) {
            sat += 1;
        } else {
            unsat += 1;
        }
    }
    assert!(sat >= 60 && unsat >= 60, "unbalanced: {sat} sat, {unsat} unsat");
}

#[test]
fn every_cdcl_option_combination_agrees() {
    let mut state = 99u64;
    for i in 0..64 {
        let cnf = random_3sat(&mut state, 16, 68);
        let expected = count_models(&cnf).models > 0;
        let opts = cdcl::Options {
            vsids: i & 1 != 0,
            phase_saving: i & 2 != 0,
            restarts: i & 4 != 0,
            deletion: i & 8 != 0,
            minimize: i & 16 != 0,
            luby_unit: if i & 32 != 0 { 1 } else { 100 },
            seed: i as u64,
        };
        let (model, _) = cdcl::solve(&cnf, &opts, None);
        assert_eq!(model.is_some(), expected, "{opts:?}");
        if let Some(m) = model {
            assert!(check_model(&cnf, &m));
        }
    }
}

#[test]
fn prototype_instances_and_reference_counts() {
    // (instance, satisfiable, dpll decisions, cdcl_basic conflicts/decisions)
    // as recorded by the prototype in prototype/runs/step{1,2,3}.tsv.
    let cases = [
        ("schur-3-13", schur(13, 3), true, 18, (5, 16)),
        ("schur-3-14", schur(14, 3), false, 119, (44, 74)),
        ("vdw-2-4-34", vdw(34, 4), true, 88, (73, 80)),
        ("vdw-2-4-35", vdw(35, 4), false, 281, (253, 252)),
    ];
    for (name, cnf, sat, decisions, (conflicts, basic_decisions)) in cases {
        assert_eq!(agree(&cnf, name), sat, "{name}");
        assert_eq!(dpll::solve(&cnf, &Limits::default()).1.decisions, decisions, "{name}");
        assert_eq!(dpll2wl::solve(&cnf, &Limits::default()).1.decisions, decisions, "{name}");
        let basic = cdcl_basic::solve(&cnf, None).1;
        assert_eq!((basic.conflicts, basic.decisions), (conflicts, basic_decisions), "{name}");
    }
    // R(3,3) = 6: K5 can be 2-coloured without a monochromatic triangle, K6 cannot.
    assert!(agree(&ramsey(5, 3), "ramsey-3-3-5"));
    assert!(!agree(&ramsey(6, 3), "ramsey-3-3-6"));
}

#[test]
fn cdcl_solves_schur_4_44() {
    let cnf = schur(44, 4);
    let model = cdcl::solve(&cnf, &cdcl::Options::default(), None).0.expect("SAT");
    assert!(check_model(&cnf, &model));
    assert_eq!(crate::solve(&cnf), Some(model));
}

#[test]
fn trivial_formulas() {
    let empty_clause = Cnf {
        num_vars: 1,
        clauses: vec![vec![1], vec![]],
    };
    let contradictory_units = Cnf {
        num_vars: 1,
        clauses: vec![vec![1], vec![-1]],
    };
    let no_clauses = Cnf {
        num_vars: 3,
        clauses: vec![],
    };
    let no_vars = Cnf {
        num_vars: 0,
        clauses: vec![],
    };
    for cnf in [&empty_clause, &contradictory_units] {
        assert!(!agree(cnf, "trivially unsat"));
    }
    assert!(agree(&no_clauses, "no clauses"));
    assert!(agree(&no_vars, "no variables"));
    // The proof of a trivially UNSAT formula is just the empty clause.
    let mut out = Vec::new();
    let mut drat = Drat::new(&mut out, false);
    assert!(cdcl::solve(&contradictory_units, &cdcl::Options::default(), Some(&mut drat)).0.is_none());
    drat.finish().unwrap();
    assert_eq!(out, b"0\n");
}

#[test]
fn dpll_limits_give_up() {
    let cnf = schur(14, 3);
    let limits = Limits {
        max_decisions: 10,
        ..Limits::default()
    };
    let (outcome, stats) = dpll::solve(&cnf, &limits);
    assert_eq!(outcome, Outcome::Unknown);
    assert_eq!(stats.decisions, 10);
    assert_eq!(dpll2wl::solve(&cnf, &limits).0, Outcome::Unknown);
    let explored = crate::explored_fraction([false, true, true].into_iter());
    assert_eq!(explored, 0.25 + 0.125);
}
