//! Episode 5: many solutions and optimisation. oxisat used repeatedly:
//! solve, add a clause, solve again (counting N-Queens solutions with blocking
//! clauses, checking that a Sudoku has a unique solution, finding the least
//! number of colours of a map); a plan written with time-indexed variables
//! (triangular peg solitaire, replayed on the board); and an UNSAT core with
//! selector variables, `solve_with` and `conflict()`.

use encode::colouring::{Graph, colouring_cnf, decode, is_proper_colouring, var};
use encode::{AmoEncoding, CnfExt};
use episodes::{data_path, group, heading, print_table, secs, stats_cells, timed};
use oxisat::{Cnf, Lit, SolveResult, Var};
use puzzles::{nqueens, peg_solitaire, sudoku};

fn main() {
    println!("# Episode 5: many solutions, optimisation and UNSAT cores");
    nqueens_counts();
    sudoku_uniqueness();
    let graph = island();
    least_colours(&graph);
    unsat_core(&graph);
    peg_solitaire_plans();
}

fn island() -> Graph {
    let text = std::fs::read_to_string(data_path("maps/island.txt")).expect("cannot read the map");
    Graph::parse(&text).expect("bad map file")
}

fn nqueens_counts() {
    heading("N-Queens: counting solutions with blocking clauses versus backtracking");
    let mut rows = Vec::new();
    for n in 1..=10 {
        let cnf = nqueens::encode_n(n);
        let (by_sat, sat_secs) = timed(|| nqueens::count_by_sat(n));
        let (by_backtracking, bt_secs) = timed(|| nqueens::count_by_backtracking(n));
        assert_eq!(by_sat, by_backtracking, "n = {n}");
        rows.push(vec![
            n.to_string(),
            cnf.num_vars.to_string(),
            cnf.clauses.len().to_string(),
            by_sat.to_string(),
            by_backtracking.to_string(),
            secs(sat_secs),
            format!("{bt_secs:.4}"),
        ]);
    }
    print_table(
        &[
            "n",
            "vars",
            "clauses",
            "count (oxisat + blocking clauses)",
            "count (backtracking)",
            "oxisat time (s)",
            "backtracking time (s)",
        ],
        &rows,
    );
    println!("\nEach SAT answer is followed by the clause \"not this placement\" and another solve on the same solver;");
    println!("the last solve is UNSAT. The counts agree with a backtracking search that never builds a CNF.");
}

fn sudoku_uniqueness() {
    heading("Sudoku: is the solution unique? (solve, block it, solve again)");
    let mut rows = Vec::new();
    for (name, puzzle) in sudoku::instances().into_iter().filter(|(_, p)| p.box_size <= 4) {
        let cnf = sudoku::encode(&puzzle);
        let mut s = encode::solver_for(&cnf);
        let ((first, second), t) = timed(|| {
            let first = s.solve();
            assert_eq!(first, SolveResult::Sat);
            let grid = sudoku::decode(&puzzle, &encode::model_bools(&s));
            sudoku::verify(&puzzle, &grid).expect("the grid breaks a rule");
            let cells = sudoku_cell_vars(&puzzle, &cnf);
            let block = encode::solve::blocking_clause(&encode::model_bools(&s), &cells);
            s.add_clause(&block);
            (first, s.solve())
        });
        assert_eq!(second, SolveResult::Unsat, "{name} must be unique");
        let mut row = vec![
            name.to_string(),
            puzzle.num_givens().to_string(),
            format!("{first:?}"),
            format!("{second:?}"),
        ];
        row.extend(stats_cells(s.stats()));
        row.push(secs(t));
        rows.push(row);
    }
    print_table(
        &[
            "puzzle",
            "givens",
            "1st solve",
            "2nd solve (blocked)",
            "conflicts",
            "decisions",
            "propagations",
            "time (s)",
        ],
        &rows,
    );
    println!("\nStatistics are totals over both solves.");
}

/// The decision variables of a Sudoku encoding: every (cell, digit) variable.
fn sudoku_cell_vars(puzzle: &sudoku::Sudoku, _cnf: &Cnf) -> Vec<Var> {
    let n = puzzle.box_size * puzzle.box_size;
    encode::first_vars(n * n * n)
}

/// All colourings of the map with `k` colours by brute force, stopping at the first.
fn brute_colourable(graph: &Graph, k: usize) -> bool {
    let n = graph.num_vertices();
    let mut colours = vec![1; n];
    loop {
        if is_proper_colouring(graph, &colours, k) {
            return true;
        }
        let Some(pos) = colours.iter().rposition(|&c| c < k) else { return false };
        colours[pos] += 1;
        for c in &mut colours[pos + 1..] {
            *c = 1;
        }
    }
}

fn least_colours(graph: &Graph) {
    heading("The least number of colours for the island map");
    let mut rows = Vec::new();
    let mut least = None;
    for k in 1..=5 {
        let cnf = colouring_cnf(graph, k, AmoEncoding::Pairwise);
        let mut s = encode::solver_for(&cnf);
        let (r, t) = timed(|| s.solve());
        let (brute, brute_secs) = timed(|| brute_colourable(graph, k));
        assert_eq!(r == SolveResult::Sat, brute, "k = {k}");
        if r == SolveResult::Sat {
            assert!(is_proper_colouring(graph, &decode(&encode::model_bools(&s), graph, k), k));
            least.get_or_insert(k);
        }
        let mut row = vec![k.to_string(), format!("{r:?}")];
        row.extend(stats_cells(s.stats()));
        row.extend([
            secs(t),
            if brute { "yes".into() } else { "no".into() },
            group((k as u128).pow(graph.num_vertices() as u32)),
            secs(brute_secs),
        ]);
        rows.push(row);
        if r == SolveResult::Sat {
            break;
        }
    }
    print_table(
        &[
            "colours k",
            "oxisat",
            "conflicts",
            "decisions",
            "propagations",
            "time (s)",
            "brute force: colourable",
            "colourings",
            "brute force (s)",
        ],
        &rows,
    );
    println!(
        "\nThe least k with a SAT answer is {}; brute force over all k^{} colourings agrees for every k tried.",
        least.expect("some k works"),
        graph.num_vertices()
    );
}

fn unsat_core(graph: &Graph) {
    heading("Why 3 colours are not enough: an UNSAT core of borders");
    // Every border {u, v} gets a selector s_e: the clauses ¬s_e ∨ ¬x(u,c) ∨ ¬x(v,c).
    let k = 3;
    let mut cnf = colouring_cnf(
        &Graph {
            names: graph.names.clone(),
            edges: vec![],
        },
        k,
        AmoEncoding::Pairwise,
    );
    let selectors: Vec<Var> = cnf.new_vars(graph.edges.len());
    for (e, &(u, v)) in graph.edges.iter().enumerate() {
        for c in 1..=k {
            cnf.add_clause([selectors[e].neg_lit(), !var(u, c, k), !var(v, c, k)]);
        }
    }
    let mut s = encode::solver_for(&cnf);
    let all: Vec<Lit> = selectors.iter().map(|v| v.pos_lit()).collect();
    assert_eq!(s.solve_with(&all), SolveResult::Unsat);
    let first: Vec<Lit> = s.conflict().iter().map(|&l| !l).collect();
    println!(
        "solve_with(all {} border selectors) = UNSAT; conflict() names {} of them.",
        all.len(),
        first.len()
    );
    // Shrink to a minimal core (drop a selector whenever the rest is still UNSAT), then check minimality.
    let (core, calls) = episodes::core::minimal_core(&mut s, &all).expect("3 colours are not enough");
    assert!(episodes::core::is_minimal(&mut s, &core), "the core is not minimal");
    assert!(s.okay(), "assumptions never make the solver itself UNSAT");
    let name = |l: &Lit| {
        let e = selectors.iter().position(|v| *v == l.var()).unwrap();
        let (u, v) = graph.edges[e];
        format!("{}–{}", graph.names[u], graph.names[v])
    };
    let mut regions: Vec<&str> = core
        .iter()
        .flat_map(|l| {
            let e = selectors.iter().position(|v| *v == l.var()).unwrap();
            [graph.names[graph.edges[e].0].as_str(), graph.names[graph.edges[e].1].as_str()]
        })
        .collect();
    regions.sort();
    regions.dedup();
    print_table(
        &["", "borders"],
        &[
            vec!["all borders".into(), graph.edges.len().to_string()],
            vec!["first conflict()".into(), first.len().to_string()],
            vec!["minimal core".into(), core.len().to_string()],
            vec!["solve_with calls".into(), calls.to_string()],
        ],
    );
    println!(
        "\nMinimal core ({} borders among {} regions): {}",
        core.len(),
        regions.len(),
        core.iter().map(name).collect::<Vec<_>>().join(", ")
    );
    println!("Removing any one of these borders makes the map 3-colourable (checked by solve_with).");
    // Is the core a wheel: one hub bordering every other region of the core, the rest a cycle?
    let degree = |r: &str| core.iter().filter(|l| name(l).split('–').any(|x| x == r)).count();
    let spokes = regions.len() - 1;
    let hub = regions.iter().find(|r| degree(r) == spokes);
    let rim_ok = regions.iter().filter(|r| Some(*r) != hub).all(|r| degree(r) == 3);
    if let Some(hub) = hub
        && rim_ok
        && core.len() == 2 * spokes
    {
        println!(
            "The core is a wheel: {hub} borders the other {spokes} regions, which form a cycle of length {spokes}{}.",
            if spokes % 2 == 1 {
                " (odd, so the rim alone needs 3 colours and the hub a fourth)"
            } else {
                ""
            }
        );
    }
}

fn peg_solitaire_plans() {
    heading("Triangular peg solitaire (15 holes): a plan with time-indexed variables");
    println!("peg(t, h): hole h has a peg after t jumps; move(t, m): jump m is made at step t (13 steps).\n");
    let mut rows = Vec::new();
    let mut first = None;
    for start in 0..peg_solitaire::HOLES {
        let inst = peg_solitaire::PegSolitaire { start, final_hole: None };
        let cnf = peg_solitaire::encode(&inst);
        let mut s = encode::solver_for(&cnf);
        let (r, t) = timed(|| s.solve());
        let replay = if r == SolveResult::Sat {
            let moves = peg_solitaire::decode(&inst, &encode::model_bools(&s));
            peg_solitaire::verify(&inst, &moves).expect("the plan breaks a rule when replayed");
            if first.is_none() {
                first = Some((inst, moves));
            }
            "OK".to_string()
        } else {
            "-".into()
        };
        let mut row = vec![start.to_string(), if r == SolveResult::Sat { "yes".into() } else { "no".into() }];
        row.extend(stats_cells(s.stats()));
        row.extend([replay, secs(t)]);
        rows.push(row);
    }
    print_table(
        &[
            "empty hole",
            "one peg left?",
            "conflicts",
            "decisions",
            "propagations",
            "replay",
            "time (s)",
        ],
        &rows,
    );
    if let Some((inst, moves)) = first {
        println!("\nA solution from empty hole {}, replayed on the board:\n", inst.start);
        episodes::code_block(&peg_solitaire::render(&inst, &moves));
    }
}
