//! Episode 10: proofs we can check. DRAT proofs from the CDCL solver, the
//! forward RUP checker of the `proof` crate, the role of deletions, and
//! tampered proofs that must be rejected. Together with the model for
//! n = 44 this completes the computer proof of S(4) = 44.
//!
//! usage: ep10 [--full]
//!   --full   also check the schur-4-45 proof with deletions ignored (about 6 minutes)
//! Set DRAT_TRIM=/path/to/drat-trim to check every proof with drat-trim as well.
//! Proof files are written to out/.

use episodes::{group, heading, out_path, print_table, timed};
use proof::{Verdict, check_report};
use sat_core::{Cnf, check_model, write_dimacs};
use solvers::instances::{pigeonhole, schur, vdw};
use solvers::{Drat, Stats, cdcl};
use std::fs::File;
use std::io::BufWriter;
use std::path::Path;
use std::process::Command;

fn main() {
    let full = std::env::args().any(|a| a == "--full");
    let drat_trim = std::env::var("DRAT_TRIM").ok();
    println!("# Episode 10: DRAT proofs and a RUP checker");
    let s445 = proofs(drat_trim.as_deref());
    deletions(full, &s445);
    tampering(&s445, drat_trim.as_deref());
    conclusion(&s445);
}

/// A solved UNSAT instance with its proof files.
struct Proved {
    name: &'static str,
    cnf: Cnf,
    binary: Vec<u8>,
}

fn verdict_text(v: &Verdict) -> String {
    match v {
        Verdict::Verified => "VERIFIED".into(),
        Verdict::NotVerified { step, reason } => format!("NOT VERIFIED (step {step}: {reason})"),
    }
}

/// Solve with the full CDCL solver, writing a DRAT proof to `path`.
fn solve_with_proof(cnf: &Cnf, path: &Path, binary: bool) -> (Option<Vec<bool>>, Stats, f64) {
    let mut file = BufWriter::with_capacity(1 << 20, File::create(path).expect("cannot create the proof file"));
    let mut drat = Drat::new(&mut file, binary);
    let ((model, stats), secs) = timed(|| cdcl::solve(cnf, &cdcl::Options::default(), Some(&mut drat)));
    drat.finish().expect("cannot write the proof");
    (model, stats, secs)
}

/// drat-trim's verdict and wall time, or `None` when DRAT_TRIM is not set.
fn run_drat_trim(drat_trim: Option<&str>, cnf_path: &Path, proof_path: &Path) -> Option<(String, f64)> {
    let tool = drat_trim?;
    let (output, secs) = timed(|| Command::new(tool).arg(cnf_path).arg(proof_path).output().expect("cannot run drat-trim"));
    let stdout = String::from_utf8_lossy(&output.stdout);
    let verdict = stdout
        .split(['\r', '\n']) // drat-trim starts its lines with a carriage return
        .find_map(|l| l.strip_prefix("s "))
        .unwrap_or("no verdict")
        .to_string();
    Some((verdict, secs))
}

fn file_size(path: &Path) -> u64 {
    std::fs::metadata(path).map_or(0, |m| m.len())
}

fn proofs(drat_trim: Option<&str>) -> Proved {
    heading("DRAT proofs of UNSAT instances, checked by the RUP checker");
    let cases: Vec<(&'static str, Cnf)> = vec![
        ("schur-3-14", schur(14, 3)),
        ("vdw-2-4-35", vdw(35, 4)),
        ("php-9-8", pigeonhole(9, 8)),
        ("schur-4-45", schur(45, 4)),
    ];
    let mut rows = Vec::new();
    let mut last = None;
    for (name, cnf) in cases {
        let cnf_path = out_path(&format!("ep10-{name}.cnf"));
        write_dimacs(&cnf, &cnf_path).expect("cannot write the CNF");
        let text_path = out_path(&format!("ep10-{name}.drat"));
        let bin_path = out_path(&format!("ep10-{name}.bdrat"));
        let (model, _, _) = solve_with_proof(&cnf, &text_path, false);
        assert!(model.is_none(), "{name} must be UNSAT");
        let (_, stats, solve_secs) = solve_with_proof(&cnf, &bin_path, true);
        let binary = std::fs::read(&bin_path).expect("cannot read the proof back");
        let (report, check_secs) = timed(|| check_report(&cnf, &binary, false));
        let trim = run_drat_trim(drat_trim, &cnf_path, &bin_path);
        rows.push(vec![
            name.to_string(),
            group(stats.conflicts as u128),
            group(stats.learnt as u128),
            group(stats.deleted as u128),
            group(file_size(&text_path) as u128),
            group(file_size(&bin_path) as u128),
            format!("{solve_secs:.2}"),
            verdict_text(&report.verdict),
            format!("{check_secs:.2}"),
            trim.map_or("(DRAT_TRIM not set)".into(), |(v, s)| format!("{v} ({s:.1} s)")),
        ]);
        last = Some(Proved { name, cnf, binary });
    }
    print_table(
        &[
            "instance",
            "conflicts",
            "lemmas",
            "deletions",
            "text (bytes)",
            "binary (bytes)",
            "solve (s)",
            "RUP checker",
            "check (s)",
            "drat-trim",
        ],
        &rows,
    );
    println!("\nThe lemma count includes the final empty clause. Files: out/ep10-*.{{cnf,drat,bdrat}}.");
    last.expect("schur-4-45 is the last case")
}

fn deletions(full: bool, s445: &Proved) {
    heading("Why the proof records deletions: checking with deletions ignored");
    let mut cases: Vec<(&str, Cnf, Vec<u8>)> = Vec::new();
    for (name, cnf) in [("vdw-2-4-35", vdw(35, 4)), ("php-9-8", pigeonhole(9, 8))] {
        let binary = std::fs::read(out_path(&format!("ep10-{name}.bdrat"))).expect("written above");
        cases.push((name, cnf, binary));
    }
    if full {
        cases.push((s445.name, s445.cnf.clone(), s445.binary.clone()));
    }
    let mut rows = Vec::new();
    for (name, cnf, binary) in &cases {
        for ignore in [false, true] {
            let (report, secs) = timed(|| check_report(cnf, binary, ignore));
            rows.push(vec![
                name.to_string(),
                if ignore { "ignored".into() } else { "applied".into() },
                group(report.deletions_applied as u128),
                group(report.propagations as u128),
                verdict_text(&report.verdict),
                format!("{secs:.2}"),
            ]);
        }
    }
    print_table(&["instance", "deletions", "applied", "propagations", "verdict", "time (s)"], &rows);
    if !full {
        println!("\nRun with --full to include schur-4-45 (the prototype needed 379 s with deletions ignored).");
    }
}

/// Byte offsets where binary DRAT records start (plus the end). A 0 byte only
/// ever terminates a record: literal numbers are at least 2 and the last byte
/// of their encoding is non-zero.
fn record_starts(binary: &[u8]) -> Vec<usize> {
    std::iter::once(0)
        .chain((0..binary.len()).filter(|&i| binary[i] == 0).map(|i| i + 1))
        .collect()
}

fn tampering(s445: &Proved, drat_trim: Option<&str>) {
    heading(&format!("Tampered proofs of {} must be rejected", s445.name));
    let k = 4;
    let colour_var = |i: usize, c: usize| (i - 1) * k + c; // "i has colour c"
    let starts = record_starts(&s445.binary);
    let records = starts.len() - 1;

    // 1. A false lemma in front: "2 has colour 2" is consistent with the formula
    //    (2 could just as well get colour 3), so it is not implied and not RUP.
    let fake = 2 * colour_var(2, 2) as u8; // positive literal: 2·var
    let mut false_first = vec![b'a', fake, 0];
    false_first.extend(&s445.binary);
    // 2. The end cut off at a record boundary: the empty clause is missing.
    let truncated_end = s445.binary[..starts[records - 100]].to_vec();
    // 3. Cut in the middle of a record (after its marker byte and one more byte).
    let mid = starts[records / 2] + 2;
    let truncated_mid = s445.binary[..mid].to_vec();
    // 4. The first 50,000 records removed: later lemmas lose their support.
    let no_prefix = s445.binary[starts[50_000]..].to_vec();

    let cases = [
        (format!("lemma \"2 has colour 2\" ({}) prepended", colour_var(2, 2)), false_first),
        ("last 100 records removed".to_string(), truncated_end),
        (format!("cut inside a record (byte {})", group(mid as u128)), truncated_mid),
        ("first 50,000 records removed".to_string(), no_prefix),
    ];
    let cnf_path = out_path(&format!("ep10-{}.cnf", s445.name));
    let mut rows = Vec::new();
    for (i, (what, bytes)) in cases.iter().enumerate() {
        let (report, secs) = timed(|| check_report(&s445.cnf, bytes, false));
        let path = out_path(&format!("ep10-tampered-{}.bdrat", i + 1));
        std::fs::write(&path, bytes).expect("cannot write the tampered proof");
        let trim = run_drat_trim(drat_trim, &cnf_path, &path);
        rows.push(vec![
            what.clone(),
            verdict_text(&report.verdict),
            format!("{secs:.2}"),
            trim.map_or("(DRAT_TRIM not set)".into(), |(v, s)| format!("{v} ({s:.1} s)")),
        ]);
    }
    print_table(&["tampering", "RUP checker", "time (s)", "drat-trim"], &rows);
}

fn conclusion(s445: &Proved) {
    heading("S(4) = 44");
    let cnf44 = schur(44, 4);
    let model = solvers::solve(&cnf44).expect("n = 44 is colourable");
    let model_ok = check_model(&cnf44, &model);
    let proof_ok = proof::check(&s445.cnf, &s445.binary, false) == Verdict::Verified;
    println!("n = 44: SAT, model {}", if model_ok { "checked against every clause" } else { "WRONG" });
    println!(
        "n = 45: UNSAT, DRAT proof {}",
        if proof_ok { "VERIFIED by the RUP checker" } else { "NOT VERIFIED" }
    );
    let colours: Vec<usize> = (1..=44).map(|i| (1..=4).find(|&c| model[(i - 1) * 4 + c - 1]).unwrap_or(0)).collect();
    let monochromatic = (1..=44)
        .flat_map(|x| (x..=44 - x).map(move |y| (x, y)))
        .find(|&(x, y)| colours[x - 1] == colours[y - 1] && colours[y - 1] == colours[x + y - 1]);
    println!(
        "Independent check of the colouring (every x + y = z, x <= y): {}",
        monochromatic.map_or("no monochromatic sum".into(), |(x, y)| format!("{x} + {y} is monochromatic!"))
    );
    println!("\nA colouring of 1..44 (colour classes):");
    for c in 1..=4 {
        let class: Vec<String> = (1..=44).filter(|&i| colours[i - 1] == c).map(|i| i.to_string()).collect();
        println!("  colour {c}: {}", class.join(" "));
    }
}
