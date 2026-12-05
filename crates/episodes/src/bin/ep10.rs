//! Episode 10: certificates. oxisat proves Schur 4 colours, n = 45, UNSAT and
//! hands every step of its proof to a `ProofSink`; a self-made sink
//! (`proof::MemoryProof`) keeps them in memory. The proof is checked by the
//! self-made forward RUP checker and, if `DRAT_TRIM` names the drat-trim
//! binary, by drat-trim. Tampered proofs must be rejected.
//!
//! usage: DRAT_TRIM=/path/to/drat-trim ep10 [--ignore-deletions-seconds S]
//!   --ignore-deletions-seconds  limit for checking the n = 45 proof with
//!                               deletions ignored (default 60)

use encode::ramsey::pigeonhole;
use encode::{schur, vdw, write_dimacs};
use episodes::limits::{Args, finish, run_with_timeout};
use episodes::{group, heading, out_path, print_table, secs, stats_cells, timed};
use oxisat::{Cnf, Lit, SolveResult, Solver};
use proof::{MemoryProof, Report, Step, Verdict, check, check_steps, steps_to_binary};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;

fn main() {
    let args = Args::parse();
    println!("# Episode 10: DRAT proofs and the RUP checker");
    let drat_trim = std::env::var("DRAT_TRIM").ok().map(PathBuf::from).filter(|p| p.exists());
    match &drat_trim {
        Some(_) => println!("\ndrat-trim: found (DRAT_TRIM)"),
        None => println!("\ndrat-trim: DRAT_TRIM is not set or does not exist; drat-trim checks are skipped"),
    }

    let instances: Vec<(&str, Cnf)> = vec![
        ("schur-3-14", schur::schur(14, 3)),
        ("vdw-2-4-35", vdw::vdw(35, 4)),
        ("php-9-8", pigeonhole(9, 8)),
        ("schur-4-45", schur::schur(45, 4)),
    ];
    heading("Solve, collect the proof in memory, check it twice");
    let mut rows = Vec::new();
    let mut big = None;
    for (name, cnf) in &instances {
        let (steps, stats, solve_secs) = prove(cnf);
        let lemmas = steps.iter().filter(|s| !s.deletion).count();
        let binary = steps_to_binary(&steps);
        let (report, check_secs) = timed(|| check_steps(cnf, &steps, false));
        assert_eq!(report.verdict, Verdict::Verified, "{name}");
        let (cnf_path, proof_path) = (out_path(&format!("ep10-{name}.cnf")), out_path(&format!("ep10-{name}.bdrat")));
        write_dimacs(cnf, &cnf_path).expect("cannot write CNF");
        std::fs::write(&proof_path, &binary).expect("cannot write proof");
        let trim = drat_trim.as_deref().map(|exe| run_drat_trim(exe, &cnf_path, &proof_path));
        if let Some((ok, _)) = trim {
            assert!(ok, "drat-trim rejected {name}");
        }
        let mut row = vec![name.to_string()];
        row.extend(stats_cells(&stats));
        row.extend([
            secs(solve_secs),
            group(lemmas as u128),
            group((steps.len() - lemmas) as u128),
            format!("{:.1}", binary.len() as f64 / 1e6),
            verdict_label(&report.verdict),
            secs(check_secs),
        ]);
        row.extend(match trim {
            Some((ok, t)) => [if ok { "VERIFIED".to_string() } else { "NOT VERIFIED".into() }, secs(t)],
            None => ["skipped".to_string(), "-".into()],
        });
        rows.push(row);
        if *name == "schur-4-45" {
            big = Some((cnf.clone(), steps, report, cnf_path, proof_path));
        }
    }
    print_table(
        &[
            "instance",
            "conflicts",
            "decisions",
            "propagations",
            "solve (s)",
            "lemmas",
            "deletions",
            "binary DRAT (MB)",
            "RUP checker",
            "check (s)",
            "drat-trim",
            "drat-trim (s)",
        ],
        &rows,
    );
    println!("\nThe solve time includes collecting the proof; the files are out/ep10-<instance>.cnf and .bdrat.");

    let (cnf, steps, report, cnf_path, proof_path) = big.expect("schur-4-45 was run");
    heading("The RUP checker on schur-4-45");
    print_report(&report);

    heading("Tampered proofs of schur-4-45");
    let mut rows = Vec::new();
    let first = steps.iter().position(|s| !s.deletion).expect("the proof has lemmas");
    // 1. A lemma rewritten into a false clause: the colour of 1 is fixed (x1), so ¬x1 is not RUP.
    let mut rewritten = steps.clone();
    rewritten[first].lits = vec![Lit::from_dimacs(-1).unwrap()];
    rows.push(tamper_row(
        &format!("first lemma (step {}) rewritten to ¬x1", first + 1),
        &cnf,
        &steps_to_binary(&rewritten),
        &drat_trim,
        &cnf_path,
        "rewritten",
    ));
    // 2. One literal of a lemma in the middle of the proof dropped.
    let middle = (steps.len() / 2..steps.len())
        .find(|&i| !steps[i].deletion && steps[i].lits.len() >= 3)
        .expect("a long lemma");
    let mut shortened = steps.clone();
    let dropped = shortened[middle].lits.pop().unwrap();
    rows.push(tamper_row(
        &format!("literal {} dropped from lemma at step {}", dropped.to_dimacs(), middle + 1),
        &cnf,
        &steps_to_binary(&shortened),
        &drat_trim,
        &cnf_path,
        "shortened",
    ));
    // 3. Drop a literal from a lemma outside drat-trim's backwards core, and
    // edit the matching deletion so that the shortened lemma does not linger.
    match &drat_trim {
        Some(exe) => {
            let core_path = out_path("ep10-core-lemmas.tmp");
            let _ = std::fs::remove_file(&core_path);
            let (ok, _) = run_drat_trim_with_core(exe, &cnf_path, &proof_path, &core_path);
            assert!(ok, "drat-trim rejected the original proof while extracting its core");
            let core_bytes = std::fs::read(&core_path).expect("cannot read drat-trim core lemmas");
            std::fs::remove_file(&core_path).expect("cannot remove temporary core lemmas");
            let core = proof::parse_proof(&core_bytes, cnf.num_vars).expect("cannot parse drat-trim core lemmas");
            let candidate = select_unused_candidate(&steps, &core).expect("no unused lemma with a matching deletion");
            let mut unused = steps.clone();
            let dropped = unused[candidate.addition].lits.pop().expect("candidate has at least three literals");
            assert_eq!(dropped, candidate.dropped);
            let deletion_lits = &mut unused[candidate.deletion].lits;
            let deletion_pos = deletion_lits
                .iter()
                .position(|&lit| lit == dropped)
                .expect("deletion contains dropped literal");
            deletion_lits.remove(deletion_pos);
            rows.push(tamper_row(
                &format!(
                    "literal {} dropped from lemma at step {} (not in drat-trim's core; its deletion at step {} edited to match)",
                    dropped.to_dimacs(),
                    candidate.addition + 1,
                    candidate.deletion + 1
                ),
                &cnf,
                &steps_to_binary(&unused),
                &drat_trim,
                &cnf_path,
                "unused",
            ));
        }
        None => rows.push(vec![
            "skipped: needs drat-trim for the core".into(),
            "-".into(),
            "-".into(),
            "skipped".into(),
        ]),
    }
    // 4. The binary file cut in the middle of a record.
    let binary = std::fs::read(&proof_path).expect("cannot read proof");
    let mut cut = binary.len() / 2;
    while binary[cut - 1] == 0 {
        cut += 1; // the byte before the cut must not end a record
    }
    rows.push(tamper_row(
        &format!("binary cut at byte {} of {}", group(cut as u128), group(binary.len() as u128)),
        &cnf,
        &binary[..cut],
        &drat_trim,
        &cnf_path,
        "cut",
    ));
    // 5. The last step (the empty clause) removed.
    let without_empty = steps_to_binary(&steps[..steps.len() - 1]);
    rows.push(tamper_row(
        "final empty clause removed",
        &cnf,
        &without_empty,
        &drat_trim,
        &cnf_path,
        "noempty",
    ));
    print_table(&["tampering", "RUP checker", "reason", "drat-trim"], &rows);
    println!("\nThe forward checker checks every lemma in order. drat-trim works backwards from the empty clause and");
    println!("checks only the lemmas needed to derive it. Thus, if a middle lemma is in that core, both reject");
    println!("the damaged proof; if it is not, drat-trim accepts it and only the forward checker rejects it. Without");
    println!("the final empty clause both still accept: the lemmas before it already make unit propagation fail");
    println!("at the top level, which proves UNSAT just as well.");

    let seconds = args.f64("ignore-deletions-seconds", 60.0);
    heading(&format!("Ignoring deletions (limit {seconds} s)"));
    let applied = report.deletions_applied;
    let result = run_with_timeout(seconds, move || check_steps(&cnf, &steps, true));
    match result {
        Some((r, t)) => {
            assert_eq!(r.verdict, Verdict::Verified);
            println!(
                "VERIFIED in {} s with all {} deletions ignored; {} propagations.",
                secs(t),
                group(applied as u128),
                group(r.propagations as u128)
            );
        }
        None => println!(
            "not finished within {seconds} s with the {} deletions ignored (aborted).",
            group(applied as u128)
        ),
    }
    finish();
}

/// Solve an UNSAT instance with a `MemoryProof` attached.
fn prove(cnf: &Cnf) -> (Vec<Step>, oxisat::Stats, f64) {
    let ((steps, stats), t) = timed(|| {
        let mut s = Solver::new();
        let sink = MemoryProof::new();
        s.set_proof(Box::new(sink.clone()));
        encode::load(&mut s, cnf);
        assert_eq!(s.solve(), SolveResult::Unsat, "instance must be UNSAT");
        (sink.take(), *s.stats())
    });
    (steps, stats, t)
}

fn verdict_label(v: &Verdict) -> String {
    match v {
        Verdict::Verified => "VERIFIED".into(),
        Verdict::NotVerified { .. } => "NOT VERIFIED".into(),
    }
}

fn print_report(r: &Report) {
    print_table(
        &[
            "proof steps",
            "lemmas checked",
            "deletions applied",
            "deletions ignored (top-level reasons)",
            "propagations",
            "verdict",
        ],
        &[vec![
            group(r.steps as u128),
            group(r.lemmas_checked as u128),
            group(r.deletions_applied as u128),
            group(r.deletions_ignored as u128),
            group(r.propagations as u128),
            verdict_label(&r.verdict),
        ]],
    );
}

fn tamper_row(label: &str, cnf: &Cnf, proof: &[u8], drat_trim: &Option<PathBuf>, cnf_path: &Path, tag: &str) -> Vec<String> {
    let verdict = check(cnf, proof, false);
    let reason = match &verdict {
        Verdict::Verified => "-".to_string(),
        Verdict::NotVerified { step, reason } => format!("step {}: {}", step + 1, shorten(reason)),
    };
    let trim = match drat_trim {
        Some(exe) => {
            let path = out_path(&format!("ep10-tampered-{tag}.bdrat"));
            std::fs::write(&path, proof).expect("cannot write proof");
            let (ok, _) = run_drat_trim(exe, cnf_path, &path);
            if ok { "VERIFIED".to_string() } else { "NOT VERIFIED".into() }
        }
        None => "skipped".into(),
    };
    vec![label.to_string(), verdict_label(&verdict), reason, trim]
}

fn shorten(s: &str) -> String {
    if s.chars().count() > 60 {
        format!("{}…", s.chars().take(60).collect::<String>())
    } else {
        s.to_string()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct UnusedCandidate {
    addition: usize,
    deletion: usize,
    dropped: Lit,
}

fn clause_key(lits: &[Lit]) -> Vec<Lit> {
    let mut key = lits.to_vec();
    key.sort_unstable();
    key.dedup();
    key
}

/// Match each deletion to the last unmatched addition of the same literal
/// set, then choose the non-core long lemma with the shortest lifetime.
fn select_unused_candidate(steps: &[Step], core: &[Step]) -> Option<UnusedCandidate> {
    let core_lemmas: HashSet<Vec<Lit>> = core.iter().filter(|step| !step.deletion).map(|step| clause_key(&step.lits)).collect();
    let mut pending: HashMap<Vec<Lit>, Vec<usize>> = HashMap::new();
    let mut best: Option<UnusedCandidate> = None;
    for (index, step) in steps.iter().enumerate() {
        let key = clause_key(&step.lits);
        if core_lemmas.contains(&key) {
            continue;
        }
        if step.deletion {
            let Some(additions) = pending.get_mut(&key) else {
                continue;
            };
            let Some(addition) = additions.pop() else {
                continue;
            };
            if steps[addition].lits.len() < 3 {
                continue;
            }
            let candidate = UnusedCandidate {
                addition,
                deletion: index,
                dropped: *steps[addition].lits.last().expect("long lemma has a last literal"),
            };
            let rank = (candidate.deletion - candidate.addition, candidate.addition);
            if best.is_none_or(|current| rank < (current.deletion - current.addition, current.addition)) {
                best = Some(candidate);
            }
        } else {
            pending.entry(key).or_default().push(index);
        }
    }
    best
}

/// Run drat-trim; whether it printed `s VERIFIED`, and the wall-clock time.
fn run_drat_trim(exe: &Path, cnf: &Path, proof: &Path) -> (bool, f64) {
    let (output, t) = timed(|| Command::new(exe).arg(cnf).arg(proof).output().expect("cannot run drat-trim"));
    let text = String::from_utf8_lossy(&output.stdout);
    (text.lines().any(|l| l.trim() == "s VERIFIED"), t)
}

/// Run drat-trim and ask it to write the lemmas in its backwards core.
fn run_drat_trim_with_core(exe: &Path, cnf: &Path, proof: &Path, core: &Path) -> (bool, f64) {
    let (output, t) = timed(|| {
        Command::new(exe)
            .arg(cnf)
            .arg(proof)
            .arg("-l")
            .arg(core)
            .output()
            .expect("cannot run drat-trim")
    });
    let text = String::from_utf8_lossy(&output.stdout);
    (text.lines().any(|line| line.trim() == "s VERIFIED"), t)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lits(values: &[i32]) -> Vec<Lit> {
        values.iter().map(|&value| Lit::from_dimacs(value).unwrap()).collect()
    }

    #[test]
    fn unused_candidate_uses_lifo_deletions_and_shortest_lifetime() {
        let steps = vec![
            Step {
                deletion: false,
                lits: lits(&[1, 2, 3]),
            },
            Step {
                deletion: false,
                lits: lits(&[4, 5, 6]),
            },
            Step {
                deletion: false,
                lits: lits(&[1, 2, 3]),
            },
            Step {
                deletion: true,
                lits: lits(&[3, 1, 2]),
            },
            Step {
                deletion: true,
                lits: lits(&[2, 3, 1]),
            },
        ];
        let core = vec![Step {
            deletion: false,
            lits: lits(&[6, 4, 5]),
        }];

        let candidate = select_unused_candidate(&steps, &core).unwrap();
        assert_eq!(candidate.addition, 2);
        assert_eq!(candidate.deletion, 3);
        assert_eq!(candidate.dropped.to_dimacs(), 3);
    }
}
