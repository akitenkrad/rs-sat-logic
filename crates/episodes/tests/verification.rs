//! The "verification" column of the design, for the episodes whose checks do
//! not live in a library crate: a second, independent computation agrees with
//! oxisat's answer.

use encode::ramsey::{self, pigeonhole};
use encode::{schur, vdw};
use episodes::limits::{Budget, Outcome, run_with};
use episodes::static_order::StaticOrder;
use oxisat::{
    ActivityReduction, BranchHeuristic, Cnf, Glucose, LbdReduction, Lit, Luby, ReductionPolicy, RestartPolicy, SolveResult, Solver, SolverOptions,
    Stats, Vmtf, Vsids, check_model, reference,
};

fn small_instances() -> Vec<(&'static str, Cnf)> {
    vec![
        ("schur-3-13", schur::schur(13, 3)),
        ("schur-3-14", schur::schur(14, 3)),
        ("vdw-2-4-34", vdw::vdw(34, 4)),
        ("vdw-2-4-35", vdw::vdw(35, 4)),
        ("ramsey-3-3-5", ramsey::ramsey(5, 3)),
        ("ramsey-3-3-6", ramsey::ramsey(6, 3)),
        ("php-6-5", pigeonhole(6, 5)),
    ]
}

/// Episode 7: the naive DPLL and the CDCL solver give the same answers, and both models pass `check_model`.
#[test]
fn reference_dpll_agrees_with_the_solver() {
    for (name, cnf) in small_instances() {
        let mut stats = Stats::default();
        let by_reference = reference::solve_with_stats(&cnf, &mut stats);
        let by_solver = encode::solve(&cnf);
        assert_eq!(by_reference.is_some(), by_solver.is_some(), "{name}");
        if let Some(m) = by_reference {
            assert!(check_model(&cnf, &m).is_ok(), "{name}");
        }
    }
}

/// Episode 7, Theorem 2: the UNSAT DPLL tree for S(2), n=5 yields a
/// tree-like resolution refutation with nine resolution steps.
#[test]
fn dpll_tree_refutes_schur_2_5_in_nine_steps() {
    let summary = episodes::dpll_tree::analyse(&schur::schur(5, 2));
    assert!(!summary.satisfiable);
    assert_eq!(summary.resolution_steps, 9);
}

/// Episode 7, Theorem 2: the reconstructed tree for three queens has the
/// expected size, and its DPLL search counts agree with the reference solver.
#[test]
fn dpll_tree_queens_3_matches_reference() {
    let cnf = puzzles::nqueens::encode_n(3);
    let summary = episodes::dpll_tree::analyse(&cnf);
    let mut reference_stats = Stats::default();
    assert!(reference::solve_with_stats(&cnf, &mut reference_stats).is_none());
    assert!(!summary.satisfiable);
    assert_eq!(summary.resolution_steps, 18);
    assert_eq!(summary.decisions, reference_stats.decisions);
    assert_eq!(summary.propagations, reference_stats.propagations);
    assert_eq!(summary.conflicts, reference_stats.conflicts);
}

fn answer<B: BranchHeuristic, R: RestartPolicy, D: ReductionPolicy>(cnf: &Cnf, opts: SolverOptions) -> SolveResult {
    let mut s = Solver::<B, R, D>::with_components(opts);
    encode::load(&mut s, cnf);
    let r = s.solve();
    if r == SolveResult::Sat {
        assert!(check_model(cnf, &encode::model_bools(&s)).is_ok());
    }
    r
}

/// Episode 9: every combination of components and the ablation options gives the default solver's answer.
#[test]
fn all_component_combinations_agree_with_the_default() {
    let d = SolverOptions::default();
    let options = [
        d,
        SolverOptions { phase_saving: 0, ..d },
        SolverOptions { luby_restart: false, ..d },
        SolverOptions {
            luby_restart: false,
            restart_first: i32::MAX,
            ..d
        },
        SolverOptions { ccmin_mode: 0, ..d },
        SolverOptions {
            learntsize_factor: 1e12,
            ..d
        },
    ];
    let mut cases = small_instances();
    cases.push(("schur-4-44", schur::schur(44, 4)));
    for (name, cnf) in &cases {
        let expected = encode::solver_for(cnf).solve();
        for opts in options {
            let answers = [
                answer::<Vsids, Luby, ActivityReduction>(cnf, opts),
                answer::<Vsids, Luby, LbdReduction>(cnf, opts),
                answer::<Vsids, Glucose, ActivityReduction>(cnf, opts),
                answer::<Vsids, Glucose, LbdReduction>(cnf, opts),
                answer::<Vmtf, Luby, ActivityReduction>(cnf, opts),
                answer::<Vmtf, Luby, LbdReduction>(cnf, opts),
                answer::<Vmtf, Glucose, ActivityReduction>(cnf, opts),
                answer::<Vmtf, Glucose, LbdReduction>(cnf, opts),
                answer::<StaticOrder, Luby, ActivityReduction>(cnf, opts),
                answer::<StaticOrder, Glucose, LbdReduction>(cnf, opts),
            ];
            assert!(answers.iter().all(|&a| a == expected), "{name} {opts:?}: {answers:?}");
        }
    }
}

/// Episode 9: on Schur 4 colours, n = 45, every combination says UNSAT (run with `--ignored`).
#[test]
#[ignore]
fn schur_4_45_is_unsat_for_the_main_combinations() {
    let cnf = schur::schur(45, 4);
    let d = SolverOptions::default();
    for run in [
        run_with::<Vsids, Luby, ActivityReduction>(&cnf, d, Budget::UNLIMITED),
        run_with::<Vmtf, Glucose, LbdReduction>(&cnf, d, Budget::UNLIMITED),
        run_with::<StaticOrder, Luby, ActivityReduction>(&cnf, d, Budget::UNLIMITED),
    ] {
        assert_eq!(run.outcome, Outcome::Unsat);
    }
}

/// Episode 8: every learnt clause C (received by a proof sink, or left in `learnt_clauses()`)
/// satisfies "F ∧ ¬C is UNSAT", decided by a second solver; on a small instance also by brute force.
#[test]
fn learnt_clauses_are_implied() {
    for (name, cnf) in [
        ("schur-2-5", schur::schur(5, 2)),
        ("schur-3-14", schur::schur(14, 3)),
        ("php-6-5", pigeonhole(6, 5)),
    ] {
        let mut s = Solver::new();
        let sink = proof::MemoryProof::new();
        s.set_proof(Box::new(sink.clone()));
        encode::load(&mut s, &cnf);
        assert_eq!(s.solve(), SolveResult::Unsat);
        let mut clauses: Vec<Vec<Lit>> = sink.steps().into_iter().filter(|st| !st.deletion).map(|st| st.lits).collect();
        assert!(!clauses.is_empty());
        clauses.extend(s.learnt_clauses().map(<[Lit]>::to_vec));
        let mut checker = encode::solver_for(&cnf);
        for c in &clauses {
            let negated: Vec<Lit> = c.iter().map(|&l| !l).collect();
            assert_eq!(checker.solve_with(&negated), SolveResult::Unsat, "{name}: {c:?}");
            if cnf.num_vars <= 12 {
                let mut f = cnf.clone();
                f.clauses.extend(negated.iter().map(|&l| vec![l]));
                assert!(encode::brute::brute_force_sat(&f).is_none(), "{name}: {c:?}");
            }
        }
    }
}

/// Episode 11: PHP(n+1, n) is UNSAT for the solver and for the naive DPLL; R(3,3) = 6 by brute force.
#[test]
fn pigeonhole_and_r33() {
    for holes in 2..=6 {
        let cnf = pigeonhole(holes + 1, holes);
        assert!(encode::solve(&cnf).is_none());
        assert!(reference::solve(&cnf).is_none());
    }
    assert!(ramsey::brute_force_exists(5, 3) && !ramsey::brute_force_exists(6, 3));
    assert!(encode::solve(&ramsey::ramsey(5, 3)).is_some());
    assert!(encode::solve(&ramsey::ramsey(6, 3)).is_none());
}

/// Episode 5: the island map needs 4 colours (oxisat and brute force agree), and the
/// UNSAT core of borders for 3 colours is minimal.
#[test]
fn island_map_colours_and_core() {
    use encode::colouring::{Graph, colouring_cnf, is_proper_colouring, var};
    use encode::{AmoEncoding, CnfExt};
    let text = std::fs::read_to_string(episodes::data_path("maps/island.txt")).unwrap();
    let g = Graph::parse(&text).unwrap();
    let brute = |k: usize| {
        let n = g.num_vertices();
        (0..(k as u64).pow(n as u32)).any(|mut x| {
            let colours: Vec<usize> = (0..n)
                .map(|_| {
                    let c = (x % k as u64) as usize + 1;
                    x /= k as u64;
                    c
                })
                .collect();
            is_proper_colouring(&g, &colours, k)
        })
    };
    for k in 1..=4 {
        let sat = encode::solve(&colouring_cnf(&g, k, AmoEncoding::Pairwise)).is_some();
        assert_eq!(sat, k == 4);
        assert_eq!(brute(k), sat, "k = {k}");
    }
    let k = 3;
    let mut cnf = colouring_cnf(
        &Graph {
            names: g.names.clone(),
            edges: vec![],
        },
        k,
        AmoEncoding::Pairwise,
    );
    let selectors = cnf.new_vars(g.edges.len());
    for (e, &(u, v)) in g.edges.iter().enumerate() {
        for c in 1..=k {
            cnf.add_clause([selectors[e].neg_lit(), !var(u, c, k), !var(v, c, k)]);
        }
    }
    let mut s = encode::solver_for(&cnf);
    let all: Vec<Lit> = selectors.iter().map(|v| v.pos_lit()).collect();
    let (core, _) = episodes::core::minimal_core(&mut s, &all).unwrap();
    assert!(episodes::core::is_minimal(&mut s, &core));
    assert!(s.okay());
}
