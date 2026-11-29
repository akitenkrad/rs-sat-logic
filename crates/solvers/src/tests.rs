//! Cross-checks between the four solvers.

use crate::instances::{Rng, ramsey, random_3sat, schur, vdw};
use crate::{Drat, Limits, Outcome, cdcl, cdcl_basic, dpll, dpll2wl};
use sat_core::{Cnf, check_model, count_models};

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
    let mut rng = Rng::new(0x5EED_2026_1129);
    let (mut sat, mut unsat) = (0, 0);
    for i in 0..240 {
        let n = 12 + i % 9; // 12..=20 variables
        let m = (n as f64 * 4.26).round() as usize;
        if agree(&random_3sat(&mut rng, n, m), &format!("random #{i}")) {
            sat += 1;
        } else {
            unsat += 1;
        }
    }
    assert!(sat >= 60 && unsat >= 60, "unbalanced: {sat} sat, {unsat} unsat");
}

#[test]
fn every_cdcl_option_combination_agrees() {
    let mut rng = Rng::new(99);
    for i in 0..64 {
        let cnf = random_3sat(&mut rng, 16, 68);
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

/// Path to the oxisat binary, taken from the `OXISAT` environment variable.
fn oxisat_path() -> Option<String> {
    std::env::var("OXISAT").ok().filter(|p| std::path::Path::new(p).exists())
}

/// oxisat's answer (exit code 10 = SAT, 20 = UNSAT), or `None` if `OXISAT`
/// does not point to an oxisat binary.
fn oxisat(cnf: &Cnf) -> Option<bool> {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let path = oxisat_path()?;
    let mut child = Command::new(path).stdin(Stdio::piped()).stdout(Stdio::null()).spawn().ok()?;
    child.stdin.take()?.write_all(sat_core::to_dimacs_string(cnf).as_bytes()).ok()?;
    match child.wait().ok()?.code() {
        Some(10) => Some(true),
        Some(20) => Some(false),
        other => panic!("oxisat exited with {other:?}"),
    }
}

/// All four solvers give oxisat's answer, with valid models. Skipped (with a
/// note) unless `OXISAT=/path/to/oxisat` is set.
#[test]
fn solvers_agree_with_oxisat() {
    use crate::instances::pigeonhole;
    let mut cases: Vec<(String, Cnf)> = vec![
        ("schur-3-13".into(), schur(13, 3)),
        ("schur-3-14".into(), schur(14, 3)),
        ("vdw-2-4-34".into(), vdw(34, 4)),
        ("vdw-2-4-35".into(), vdw(35, 4)),
        ("ramsey-3-3-5".into(), ramsey(5, 3)),
        ("ramsey-3-3-6".into(), ramsey(6, 3)),
        ("php-6-5".into(), pigeonhole(6, 5)),
        ("php-5-5".into(), pigeonhole(5, 5)),
    ];
    let mut rng = Rng::new(0x0815_2026);
    for i in 0..200 {
        let n = 20 + i % 31; // 20..=50 variables
        let m = (n as f64 * 4.26).round() as usize;
        cases.push((format!("random #{i} (n={n})"), random_3sat(&mut rng, n, m)));
    }
    let (mut sat, mut unsat) = (0, 0);
    for (name, cnf) in &cases {
        let Some(expected) = oxisat(cnf) else {
            eprintln!("OXISAT is not set to an oxisat binary; skipping");
            return;
        };
        let (d, _, trace1) = dpll::solve_traced(cnf, &Limits::default());
        let (w, _, trace2) = dpll2wl::solve_traced(cnf, &Limits::default());
        assert_eq!(trace1, trace2, "{name}: dpll and dpll2wl decided differently");
        let answers = [
            ("dpll", d.model().map(<[bool]>::to_vec)),
            ("dpll2wl", w.model().map(<[bool]>::to_vec)),
            ("cdcl_basic", cdcl_basic::solve(cnf, None).0),
            ("cdcl", cdcl::solve(cnf, &cdcl::Options::default(), None).0),
        ];
        for (solver, model) in &answers {
            assert_eq!(model.is_some(), expected, "{name}: {solver} disagrees with oxisat");
            if let Some(m) = model {
                assert!(check_model(cnf, m), "{name}: {solver} returned a wrong model");
            }
        }
        if expected { sat += 1 } else { unsat += 1 }
    }
    eprintln!("agreed with oxisat on {} instances ({sat} SAT, {unsat} UNSAT)", cases.len());
    assert!(sat >= 60 && unsat >= 60, "unbalanced: {sat} sat, {unsat} unsat");
}
