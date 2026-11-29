//! Episode 8: CDCL. The learnt clauses of oxisat, read three ways: in its
//! trace (`OXISAT_TRACE=1`), through `learnt_clauses()`, and through a proof
//! sink that receives every one of them. Each learnt clause C is checked to be
//! a logical consequence of the original clauses F: F ∧ ¬C is UNSAT (decided by
//! a second oxisat solver, and on a small instance also by brute force and by
//! Davis–Putnam resolution). Then Kakuro, Star Battle (learnt clauses read in puzzle terms)
//! and a 25×25 Sudoku.
//!
//! usage: ep08 [trace]
//!   trace  solve W(2,3) at n = 9 only; run as
//!          `OXISAT_TRACE=1 cargo run --release --bin ep08 -- trace`
//!          to see oxisat's decisions, conflicts and learnt clauses on stderr

use encode::brute::brute_force_sat;
use encode::ramsey::pigeonhole;
use encode::{schur, vdw};
use episodes::limits::Args;
use episodes::{group, heading, print_table, secs, stats_cells, timed};
use oxisat::{Cnf, Lit, SolveResult, Solver};
use proof::{MemoryProof, Step};
use puzzles::{kakuro, star_battle, sudoku};
use resolution::{DpOutcome, VarOrder, davis_putnam};

fn main() {
    let args = Args::parse();
    println!("# Episode 8: conflict-driven clause learning");
    if args.has("trace") {
        trace();
        return;
    }
    println!("\nFor oxisat's trace of the small example below, run");
    println!("`OXISAT_TRACE=1 cargo run --release --bin ep08 -- trace` (the trace is written to stderr).");
    small_example();
    learnt_clauses_are_consequences();
    kakuro_puzzles();
    star_battle_puzzles();
    big_sudoku();
}

/// `R3` (number 3 is red) or `B3` (number 3 is blue, i.e. not red) in the van der Waerden encoding.
fn vdw_name(l: Lit) -> String {
    format!("{}{}", if l.sign() { "B" } else { "R" }, l.var().index() + 1)
}

fn clause_text(c: &[Lit], name: &dyn Fn(Lit) -> String) -> String {
    if c.is_empty() {
        "⊥".to_string()
    } else {
        c.iter().map(|&l| name(l)).collect::<Vec<_>>().join(" ∨ ")
    }
}

/// Solve with a `MemoryProof` attached; the result, the solver and the proof steps.
fn solve_with_proof(cnf: &Cnf) -> (SolveResult, Solver, Vec<Step>) {
    let mut s = Solver::new();
    let sink = MemoryProof::new();
    s.set_proof(Box::new(sink.clone()));
    encode::load(&mut s, cnf);
    let r = s.solve();
    (r, s, sink.take())
}

fn trace() {
    let tracing = std::env::var_os("OXISAT_TRACE").is_some_and(|v| v == "1");
    heading("W(2,3) at n = 9: 2-colour 1..9 with no monochromatic 3-term progression (variable i: number i is red)");
    if !tracing {
        println!("OXISAT_TRACE is not 1: no trace. Run `OXISAT_TRACE=1 cargo run --release --bin ep08 -- trace`.");
    }
    let cnf = vdw::vdw(9, 3);
    let (r, s, steps) = solve_with_proof(&cnf);
    println!("result: {r:?}; {} conflicts, {} decisions", s.stats().conflicts, s.stats().decisions);
    println!("\nThe learnt clauses (also received by the proof sink), in DIMACS numbering and as colours:\n");
    for (i, step) in steps.iter().filter(|s| !s.deletion).enumerate() {
        let dimacs: Vec<String> = step.lits.iter().map(|l| l.to_dimacs().to_string()).collect();
        println!("  {}. {} 0    {}", i + 1, dimacs.join(" "), clause_text(&step.lits, &vdw_name));
    }
    println!("The trace lines on stderr: `d <decisions> <level> <literal>` for a decision, then a line per");
    println!("conflict and per learnt clause (literals in DIMACS numbering).");
}

fn small_example() {
    heading("Every learnt clause of W(2,3) at n = 9 (1..9 cannot be 2-coloured), checked three ways");
    println!("R3: number 3 is red; B3: number 3 is blue (not red). The encoding fixes 1 to red.\n");
    let cnf = vdw::vdw(9, 3);
    let (r, _, steps) = solve_with_proof(&cnf);
    assert_eq!(r, SolveResult::Unsat);
    let mut checker = Solver::new();
    encode::load(&mut checker, &cnf);
    let mut rows = Vec::new();
    for (i, step) in steps.iter().filter(|s| !s.deletion).enumerate() {
        let c = &step.lits;
        let negated: Vec<Lit> = c.iter().map(|&l| !l).collect();
        // 1. oxisat: F under the assumptions ¬C.
        let by_oxisat = checker.solve_with(&negated) == SolveResult::Unsat;
        // 2. Brute force over all 2^9 assignments of F ∧ ¬C.
        let mut f_not_c = cnf.clone();
        for &l in &negated {
            f_not_c.clauses.push(vec![l]);
        }
        let by_brute = brute_force_sat(&f_not_c).is_none();
        // 3. Resolution: Davis–Putnam elimination (episode 6) on F ∧ ¬C derives ⊥.
        let dp = davis_putnam(&f_not_c, VarOrder::MinGrowth, 100_000);
        let by_resolution = match dp.outcome {
            DpOutcome::Unsatisfiable => format!("⊥ after {} eliminations", dp.steps.len()),
            DpOutcome::Satisfiable => "satisfiable".into(),
            DpOutcome::LimitReached => "limit".into(),
        };
        assert_eq!(dp.outcome, DpOutcome::Unsatisfiable);
        assert!(by_oxisat && by_brute);
        rows.push(vec![
            (i + 1).to_string(),
            clause_text(c, &vdw_name),
            yes(by_oxisat),
            yes(by_brute),
            by_resolution,
        ]);
    }
    print_table(
        &[
            "#",
            "learnt clause C",
            "F ∧ ¬C UNSAT (oxisat)",
            "(brute force)",
            "Davis–Putnam resolution",
        ],
        &rows,
    );
    println!("\nThe last learnt clause is ⊥ (the empty clause): F itself is UNSAT.");
}

fn yes(b: bool) -> String {
    if b { "yes".into() } else { "NO".into() }
}

fn learnt_clauses_are_consequences() {
    heading("Learnt clauses on larger UNSAT instances: each C satisfies \"F ∧ ¬C is UNSAT\"");
    let cases = [
        ("schur-3-14", schur::schur(14, 3)),
        ("vdw-2-4-35", vdw::vdw(35, 4)),
        ("php-7-6", pigeonhole(7, 6)),
    ];
    let mut rows = Vec::new();
    for (name, cnf) in &cases {
        let ((r, s, steps), solve_secs) = timed(|| solve_with_proof(cnf));
        assert_eq!(r, SolveResult::Unsat);
        let in_db: Vec<Vec<Lit>> = s.learnt_clauses().map(<[Lit]>::to_vec).collect();
        let units = in_db.iter().filter(|c| c.len() == 1).count();
        assert_eq!(in_db.len() - units, s.num_learnts(), "learnt_clauses() = stored clauses + learnt units");
        let lemmas: Vec<&Vec<Lit>> = steps.iter().filter(|s| !s.deletion).map(|s| &s.lits).collect();
        let mut checker = Solver::new();
        encode::load(&mut checker, cnf);
        let ((ok, total), check_secs) = timed(|| {
            let mut ok = 0;
            for c in lemmas.iter().copied().chain(in_db.iter()) {
                let negated: Vec<Lit> = c.iter().map(|&l| !l).collect();
                if checker.solve_with(&negated) == SolveResult::Unsat {
                    ok += 1;
                }
            }
            (ok, lemmas.len() + in_db.len())
        });
        assert_eq!(ok, total, "{name}: a learnt clause is not implied");
        let avg = lemmas.iter().map(|c| c.len()).sum::<usize>() as f64 / lemmas.len().max(1) as f64;
        let mut row = vec![name.to_string()];
        row.extend(stats_cells(s.stats()));
        row.extend([
            secs(solve_secs),
            group(lemmas.len() as u128),
            format!("{avg:.1}"),
            format!("{} + {}", group(s.num_learnts() as u128), group(units as u128)),
            format!("{} / {}", group(ok as u128), group(total as u128)),
            secs(check_secs),
        ]);
        rows.push(row);
    }
    print_table(
        &[
            "instance",
            "conflicts",
            "decisions",
            "propagations",
            "solve (s)",
            "learnt (proof sink)",
            "avg length",
            "learnt_clauses(): stored + units",
            "F ∧ ¬C UNSAT",
            "check (s)",
        ],
        &rows,
    );
    println!("\nThe sink sees every learnt clause; learnt_clauses() shows the stored ones not yet deleted (num_learnts())");
    println!("and the learnt units. Each check is one");
    println!("call of solve_with(¬C) on a second solver holding only the original clauses F.");
}

fn kakuro_puzzles() {
    heading("Kakuro with oxisat");
    let mut rows = Vec::new();
    let mut shown = None;
    for (name, puzzle) in kakuro::instances() {
        let cnf = kakuro::encode(&puzzle);
        let ((r, s, _), t) = timed(|| solve_with_proof(&cnf));
        assert_eq!(r, SolveResult::Sat);
        let digits = kakuro::decode(&puzzle, &encode::model_bools(&s));
        let check = kakuro::verify(&puzzle, &digits).map_or_else(|e| format!("FAILED: {e}"), |()| "OK".into());
        let solutions = kakuro::count_solutions(&puzzle, 2);
        assert_eq!(solutions, 1, "{name} must have a unique solution");
        let mut row = vec![
            name.to_string(),
            format!("{}×{}", puzzle.width, puzzle.height),
            kakuro::runs(&puzzle).len().to_string(),
            format!("{} / {}", group(cnf.num_vars as u128), group(cnf.clauses.len() as u128)),
        ];
        row.extend(stats_cells(s.stats()));
        row.extend([check, "unique".into(), secs(t)]);
        rows.push(row);
        if shown.is_none() {
            shown = Some((name, puzzle, digits));
        }
    }
    print_table(
        &[
            "puzzle",
            "size",
            "runs",
            "vars / clauses",
            "conflicts",
            "decisions",
            "propagations",
            "rules check",
            "solutions",
            "time (s)",
        ],
        &rows,
    );
    if let Some((name, puzzle, digits)) = shown {
        println!("\n{name}:\n");
        episodes::code_block(&kakuro::render_instance(&puzzle));
        println!();
        episodes::code_block(&kakuro::render(&puzzle, &digits));
    }
}

/// A clause over star variables in words; `None` if it mentions auxiliary variables.
fn star_clause_in_words(n: usize, clause: &[Lit]) -> Option<String> {
    let mut parts = Vec::new();
    for &l in clause {
        let v = l.var().index();
        if v >= n * n {
            return None;
        }
        let (r, c) = (v / n + 1, v % n + 1);
        parts.push(if l.sign() {
            format!("no star at (r{r},c{c})")
        } else {
            format!("star at (r{r},c{c})")
        });
    }
    Some(if parts.is_empty() { "contradiction".into() } else { parts.join(" or ") })
}

fn star_battle_puzzles() {
    heading("Star Battle with oxisat");
    let mut rows = Vec::new();
    let mut lemma_source = None;
    for (name, puzzle) in star_battle::instances() {
        let cnf = star_battle::encode(&puzzle);
        let ((r, s, _), t) = timed(|| solve_with_proof(&cnf));
        assert_eq!(r, SolveResult::Sat);
        let stars = star_battle::decode(&puzzle, &encode::model_bools(&s));
        let check = star_battle::verify(&puzzle, &stars).map_or_else(|e| format!("FAILED: {e}"), |()| "OK".into());
        let solutions = star_battle::count_solutions(&puzzle, 2);
        assert_eq!(solutions, 1, "{name} must have a unique solution");
        let mut row = vec![
            name.to_string(),
            format!("{}×{}", puzzle.size, puzzle.size),
            puzzle.stars.to_string(),
            format!("{} / {}", group(cnf.num_vars as u128), group(cnf.clauses.len() as u128)),
        ];
        row.extend(stats_cells(s.stats()));
        row.extend([check, "unique".into(), secs(t)]);
        rows.push(row);
        // The learnt clauses still known to the solver (none are deleted on instances this small).
        let lemmas: Vec<Vec<Lit>> = s.learnt_clauses().map(<[Lit]>::to_vec).collect();
        let readable = lemmas.iter().filter(|c| star_clause_in_words(puzzle.size, c).is_some()).count();
        if lemma_source.as_ref().is_none_or(|(_, _, _, _, best)| readable > *best) {
            lemma_source = Some((name, puzzle, stars, lemmas, readable));
        }
    }
    print_table(
        &[
            "puzzle",
            "size",
            "stars",
            "vars / clauses",
            "conflicts",
            "decisions",
            "propagations",
            "rules check",
            "solutions",
            "time (s)",
        ],
        &rows,
    );
    let Some((name, puzzle, stars, lemmas, _)) = lemma_source else { return };
    println!("\n{name}:\n");
    episodes::code_block(&star_battle::render_instance(&puzzle));
    println!();
    episodes::code_block(&star_battle::render(&puzzle, &stars));
    println!();
    let readable: Vec<String> = lemmas.iter().filter_map(|c| star_clause_in_words(puzzle.size, c)).collect();
    println!(
        "{name}: {} learnt clauses in learnt_clauses(), {} of them over star variables only (the others mention the\n\
         counter variables of the cardinality encoding). The readable ones, as learnt_clauses() lists them\n         (stored clauses, then learnt units):\n",
        lemmas.len(),
        readable.len()
    );
    for (i, words) in readable.iter().take(12).enumerate() {
        println!("  {:>2}. {words}", i + 1);
    }
}

fn big_sudoku() {
    heading("A 25×25 Sudoku");
    let (name, puzzle) = sudoku::instances()
        .into_iter()
        .find(|(n, _)| n.starts_with("25x25"))
        .expect("a 25×25 instance");
    let cnf = sudoku::encode(&puzzle);
    let ((r, s, _), t) = timed(|| solve_with_proof(&cnf));
    assert_eq!(r, SolveResult::Sat);
    let grid = sudoku::decode(&puzzle, &encode::model_bools(&s));
    let check = sudoku::verify(&puzzle, &grid).map_or_else(|e| format!("FAILED: {e}"), |()| "OK".into());
    let (unique, unique_secs) = timed(|| sudoku::count_solutions(&puzzle, 2) == 1);
    let mut row = vec![
        name.to_string(),
        format!("{} / {}", group(cnf.num_vars as u128), group(cnf.clauses.len() as u128)),
    ];
    row.extend(stats_cells(s.stats()));
    row.extend([
        secs(t),
        check,
        if unique { "unique".into() } else { "not unique".into() },
        secs(unique_secs),
    ]);
    print_table(
        &[
            "puzzle",
            "vars / clauses",
            "conflicts",
            "decisions",
            "propagations",
            "time (s)",
            "rules check",
            "solutions",
            "uniqueness check (s)",
        ],
        &[row],
    );
}
