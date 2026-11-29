//! Episode 8: CDCL. Clause learning (1UIP) and backjumping, then deletion of
//! learnt clauses; Kakuro, Star Battle (learnt clauses read in puzzle terms)
//! and triangular peg solitaire (a time-indexed planning encoding).
//!
//! usage: ep08 [--full] [--conflicts N]
//!   --full       run basic CDCL on schur-4-45 to the end (about 150 s)
//!   --conflicts  conflict budget for the basic runs without --full (default 150000)

use episodes::{group, heading, print_table, timed};
use puzzles::{kakuro, peg_solitaire, star_battle};
use sat_core::{Cnf, check_model};
use solvers::instances::{ramsey, schur, vdw};
use solvers::{Drat, Limits, Outcome, Stats, cdcl, cdcl_basic, dpll2wl};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let full = args.iter().any(|a| a == "--full");
    let budget = flag_value(&args, "--conflicts").unwrap_or(150_000);
    println!("# Episode 8: conflict-driven clause learning");
    dpll_versus_cdcl();
    schur_4_45(if full { u64::MAX } else { budget });
    kakuro_puzzles();
    star_battle_puzzles();
    peg_solitaire_starts();
}

fn flag_value(args: &[String], flag: &str) -> Option<u64> {
    let i = args.iter().position(|a| a == flag)?;
    Some(
        args.get(i + 1)
            .and_then(|v| v.parse().ok())
            .unwrap_or_else(|| panic!("{flag} needs a number")),
    )
}

fn verdict(outcome: &Outcome, cnf: &Cnf) -> String {
    match outcome {
        Outcome::Sat(m) if check_model(cnf, m) => "SAT (model OK)".into(),
        Outcome::Sat(_) => "SAT (MODEL WRONG)".into(),
        Outcome::Unsat => "UNSAT".into(),
        Outcome::Unknown => "gave up".into(),
    }
}

fn to_outcome((model, stats): (Option<Vec<bool>>, Stats)) -> (Outcome, Stats) {
    (model.map_or(Outcome::Unsat, Outcome::Sat), stats)
}

fn dpll_versus_cdcl() {
    heading("DPLL + 2WL versus basic CDCL (same static order: lowest variable, false first)");
    let cases = [
        ("schur-3-14", schur(14, 3)),
        ("vdw-2-4-35", vdw(35, 4)),
        ("schur-4-44", schur(44, 4)),
        ("ramsey-4-4-17", ramsey(17, 4)),
    ];
    let mut rows = Vec::new();
    for (name, cnf) in &cases {
        let ((d, ds), dsecs) = timed(|| dpll2wl::solve(cnf, &Limits::seconds(20.0)));
        let ((c, cs), csecs) = timed(|| cdcl_basic::solve_limited(cnf, None, &Limits::seconds(20.0)));
        rows.push(vec![
            name.to_string(),
            verdict(&d, cnf),
            group(ds.decisions as u128),
            format!("{dsecs:.2}"),
            verdict(&c, cnf),
            group(cs.decisions as u128),
            group(cs.conflicts as u128),
            format!("{csecs:.2}"),
        ]);
    }
    print_table(
        &["instance", "DPLL", "decisions", "time (s)", "CDCL", "decisions", "conflicts", "time (s)"],
        &rows,
    );
    println!("\nLimit: 20 s per run.");
}

/// The configuration of `cdcl` with every technique off except (optionally) deletion.
fn static_options(deletion: bool) -> cdcl::Options {
    cdcl::Options {
        vsids: false,
        phase_saving: false,
        restarts: false,
        deletion,
        minimize: false,
        ..cdcl::Options::default()
    }
}

/// A solver call to be timed.
type SolverRun<'a> = Box<dyn Fn() -> (Outcome, Stats) + 'a>;

fn schur_4_45(budget: u64) {
    let limits = Limits {
        max_conflicts: budget,
        ..Limits::default()
    };
    let title = if budget == u64::MAX {
        "Schur S(4), n = 45: basic CDCL, then deletion of learnt clauses".to_string()
    } else {
        format!(
            "Schur S(4), n = 45: basic CDCL (first {} conflicts), then deletion of learnt clauses",
            group(budget as u128)
        )
    };
    heading(&title);
    let cnf = schur(45, 4);
    let runs: [(&str, SolverRun); 3] = [
        ("cdcl_basic", Box::new(|| cdcl_basic::solve_limited(&cnf, None, &limits))),
        (
            "cdcl, all options off",
            Box::new(|| cdcl::solve_limited(&cnf, &static_options(false), None, &limits)),
        ),
        (
            "cdcl, + deletion",
            Box::new(|| to_outcome(cdcl::solve(&cnf, &static_options(true), None))),
        ),
    ];
    let mut rows = Vec::new();
    for (name, run) in runs {
        let ((outcome, stats), secs) = timed(run);
        rows.push(vec![
            name.to_string(),
            verdict(&outcome, &cnf),
            group(stats.conflicts as u128),
            group(stats.decisions as u128),
            group((stats.learnt - stats.deleted) as u128),
            group(stats.deleted as u128),
            group(stats.propagations as u128),
            format!("{:.1}", stats.watch_visits as f64 / stats.propagations.max(1) as f64),
            format!("{secs:.1}"),
        ]);
    }
    print_table(
        &[
            "solver",
            "result",
            "conflicts",
            "decisions",
            "learnt kept",
            "deleted",
            "propagations",
            "watch visits / propagation",
            "time (s)",
        ],
        &rows,
    );
    println!("\n\"cdcl, all options off\" is the full solver with VSIDS, phase saving, restarts, deletion and");
    println!("minimisation switched off: it repeats cdcl_basic's search exactly. Deletion keeps the search");
    println!("almost the same size (conflicts) but makes every propagation cheaper (watch visits).");
    if budget != u64::MAX {
        println!("Run with --full to let basic CDCL finish (about 150 s).");
    }
}

fn kakuro_puzzles() {
    heading("Kakuro with basic CDCL");
    let mut rows = Vec::new();
    let mut shown = None;
    for (name, puzzle) in kakuro::instances() {
        let cnf = kakuro::encode(&puzzle);
        let ((model, stats), secs) = timed(|| cdcl_basic::solve(&cnf, None));
        let model = model.expect("bundled Kakuro are solvable");
        let digits = kakuro::decode(&puzzle, &model);
        let check = kakuro::verify(&puzzle, &digits).map_or_else(|e| format!("FAILED: {e}"), |()| "OK".into());
        let solutions = kakuro::count_solutions(&puzzle, 2);
        rows.push(vec![
            name.to_string(),
            format!("{}×{}", puzzle.width, puzzle.height),
            kakuro::runs(&puzzle).len().to_string(),
            format!("{} / {}", group(cnf.num_vars as u128), group(cnf.clauses.len() as u128)),
            group(stats.decisions as u128),
            group(stats.conflicts as u128),
            check,
            if solutions == 1 {
                "unique".into()
            } else {
                format!("{solutions}+ solutions")
            },
            format!("{secs:.3}"),
        ]);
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
            "decisions",
            "conflicts",
            "rules check",
            "solutions",
            "time (s)",
        ],
        &rows,
    );
    if let Some((name, puzzle, digits)) = shown {
        println!("\n{name}:\n\n{}\n{}", kakuro::render_instance(&puzzle), kakuro::render(&puzzle, &digits));
    }
}

/// A learnt clause over star variables, in words; `None` if it mentions auxiliary variables.
fn star_clause_in_words(n: usize, clause: &[i32]) -> Option<String> {
    let mut parts = Vec::new();
    for &l in clause {
        let v = l.unsigned_abs() as usize;
        if v == 0 || v > n * n {
            return None;
        }
        let (r, c) = ((v - 1) / n + 1, (v - 1) % n + 1);
        parts.push(if l > 0 {
            format!("star at (r{r},c{c})")
        } else {
            format!("no star at (r{r},c{c})")
        });
    }
    Some(if parts.is_empty() { "contradiction".into() } else { parts.join(" or ") })
}

fn star_battle_puzzles() {
    heading("Star Battle with basic CDCL");
    let mut rows = Vec::new();
    let mut lemma_source = None;
    for (name, puzzle) in star_battle::instances() {
        let cnf = star_battle::encode(&puzzle);
        let mut proof = Vec::new();
        let mut drat = Drat::new(&mut proof, false);
        let ((model, stats), secs) = timed(|| cdcl_basic::solve(&cnf, Some(&mut drat)));
        drat.finish().expect("writing to memory");
        let model = model.expect("bundled Star Battle are solvable");
        let stars = star_battle::decode(&puzzle, &model);
        let check = star_battle::verify(&puzzle, &stars).map_or_else(|e| format!("FAILED: {e}"), |()| "OK".into());
        let solutions = star_battle::count_solutions(&puzzle, 2);
        rows.push(vec![
            name.to_string(),
            format!("{}×{}", puzzle.size, puzzle.size),
            puzzle.stars.to_string(),
            format!("{} / {}", group(cnf.num_vars as u128), group(cnf.clauses.len() as u128)),
            group(stats.decisions as u128),
            group(stats.conflicts as u128),
            check,
            if solutions == 1 {
                "unique".into()
            } else {
                format!("{solutions}+ solutions")
            },
            format!("{secs:.3}"),
        ]);
        let readable = readable_lemmas(puzzle.size, &proof).len();
        if lemma_source.as_ref().is_none_or(|(_, _, _, _, best)| readable > *best) {
            lemma_source = Some((name, puzzle, stars, proof, readable));
        }
    }
    print_table(
        &[
            "puzzle",
            "size",
            "stars",
            "vars / clauses",
            "decisions",
            "conflicts",
            "rules check",
            "solutions",
            "time (s)",
        ],
        &rows,
    );
    let Some((name, puzzle, stars, proof, _)) = lemma_source else { return };
    println!(
        "\n{name}:\n\n{}\n{}",
        star_battle::render_instance(&puzzle),
        star_battle::render(&puzzle, &stars)
    );
    let lemmas = parse_lemmas(&proof);
    let readable = readable_lemmas(puzzle.size, &proof);
    println!(
        "{name}: {} learnt clauses, {} of them over star variables only (the others mention the\n\
         counter variables of the cardinality encoding). The readable ones, in learning order:\n",
        lemmas.len(),
        readable.len()
    );
    for (i, words) in readable.iter().take(12).enumerate() {
        println!("  {:>2}. {words}", i + 1);
    }
}

/// The added clauses of a text DRAT proof.
fn parse_lemmas(proof: &[u8]) -> Vec<Vec<i32>> {
    String::from_utf8_lossy(proof)
        .lines()
        .filter(|l| !l.starts_with('d'))
        .map(|l| l.split_whitespace().filter_map(|t| t.parse().ok()).take_while(|&x| x != 0).collect())
        .collect()
}

/// The learnt clauses that mention only star variables, in words.
fn readable_lemmas(n: usize, proof: &[u8]) -> Vec<String> {
    parse_lemmas(proof).iter().filter_map(|c| star_clause_in_words(n, c)).collect()
}

fn peg_solitaire_starts() {
    heading("Triangular peg solitaire (15 holes): which starting holes can end with one peg?");
    let mut rows = Vec::new();
    let mut first = None;
    for start in 0..peg_solitaire::HOLES {
        let inst = peg_solitaire::PegSolitaire { start, final_hole: None };
        let cnf = peg_solitaire::encode(&inst);
        let ((model, stats), secs) = timed(|| cdcl_basic::solve(&cnf, None));
        let replay = match &model {
            Some(m) => {
                let moves = peg_solitaire::decode(&inst, m);
                let ok = peg_solitaire::verify(&inst, &moves);
                if first.is_none() && ok.is_ok() {
                    first = Some((inst, moves));
                }
                ok.map_or_else(|e| format!("FAILED: {e}"), |()| "OK".into())
            }
            None => "-".into(),
        };
        rows.push(vec![
            start.to_string(),
            if model.is_some() { "yes".into() } else { "no".into() },
            group(stats.decisions as u128),
            group(stats.conflicts as u128),
            replay,
            format!("{secs:.3}"),
        ]);
    }
    print_table(&["empty hole", "one peg left?", "decisions", "conflicts", "replay", "time (s)"], &rows);
    let solvable = peg_solitaire::solvable_starts();
    println!(
        "\nSolvable starting holes (via solvers::solve): {:?}",
        (0..peg_solitaire::HOLES).filter(|&h| solvable[h]).collect::<Vec<_>>()
    );
    let mut rows = Vec::new();
    for (name, inst) in peg_solitaire::instances() {
        let cnf = peg_solitaire::encode(&inst);
        let ((model, stats), secs) = timed(|| cdcl_basic::solve(&cnf, None));
        let replay = model.as_ref().map_or("-".into(), |m| {
            peg_solitaire::verify(&inst, &peg_solitaire::decode(&inst, m)).map_or_else(|e| format!("FAILED: {e}"), |()| "OK".into())
        });
        rows.push(vec![
            name.to_string(),
            inst.final_hole.map_or("any".into(), |h| h.to_string()),
            if model.is_some() { "SAT".into() } else { "UNSAT".into() },
            group(stats.conflicts as u128),
            replay,
            format!("{secs:.3}"),
        ]);
    }
    println!();
    print_table(&["instance", "last peg in", "result", "conflicts", "replay", "time (s)"], &rows);
    if let Some((inst, moves)) = first {
        println!("\nA solution from empty hole {}, replayed on the board:\n", inst.start);
        println!("{}", peg_solitaire::render(&inst, &moves));
    }
}
