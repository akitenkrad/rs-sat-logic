//! oxisat's DRAT proofs, collected by `MemoryProof` or written by `DratWriter`,
//! checked by the RUP checker and, when `DRAT_TRIM` names the binary, by
//! drat-trim. Tampered proofs must be rejected.

use encode::ramsey::{pigeonhole, ramsey};
use encode::rng::{SplitMix64, random_3sat};
use encode::{load, schur, vdw, write_dimacs};
use oxisat::{Cnf, DratFormat, DratWriter, SolveResult, Solver};
use proof::{MemoryProof, Step, Verdict, check, check_steps, steps_to_binary, steps_to_text};
use std::path::PathBuf;
use std::process::Command;

/// Solve an UNSAT instance with a `MemoryProof` attached and return the steps.
fn memory_proof(cnf: &Cnf) -> Vec<Step> {
    let mut s = Solver::new();
    let sink = MemoryProof::new();
    s.set_proof(Box::new(sink.clone()));
    load(&mut s, cnf);
    assert_eq!(s.solve(), SolveResult::Unsat, "instance must be UNSAT");
    sink.take()
}

/// The same proof written by oxisat's own `DratWriter`.
fn writer_proof(cnf: &Cnf, format: DratFormat) -> Vec<u8> {
    let mut s = Solver::new();
    s.set_proof(Box::new(DratWriter::new(SharedBuf, format)));
    load(&mut s, cnf);
    assert_eq!(s.solve(), SolveResult::Unsat);
    s.flush_proof().unwrap();
    let mut out = Vec::new();
    // `take_proof` hands back the boxed sink; the bytes are in the shared buffer it wrote to.
    drop(s.take_proof());
    BUF.with(|b| out.append(&mut b.borrow_mut()));
    out
}

thread_local! {
    static BUF: std::cell::RefCell<Vec<u8>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// A writer appending to a thread-local buffer, so the bytes outlive the boxed sink.
#[derive(Default)]
struct SharedBuf;

impl std::io::Write for SharedBuf {
    fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
        BUF.with(|b| b.borrow_mut().extend_from_slice(data));
        Ok(data.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn random_unsat(n: usize, seed: u64) -> Cnf {
    let mut rng = SplitMix64::new(seed);
    loop {
        let cnf = random_3sat(&mut rng, n, n * 44 / 10);
        if encode::solve(&cnf).is_none() {
            return cnf;
        }
    }
}

fn instances() -> Vec<(&'static str, Cnf)> {
    vec![
        ("schur-2-5", schur::schur(5, 2)),
        ("schur-3-14", schur::schur(14, 3)),
        ("vdw-2-4-35", vdw::vdw(35, 4)),
        ("php-7-6", pigeonhole(7, 6)),
        ("ramsey-3-3-6", ramsey(6, 3)),
        ("random-150", random_unsat(150, 7)),
    ]
}

/// Run drat-trim if `DRAT_TRIM` names an existing file; `None` otherwise.
fn drat_trim(name: &str, cnf: &Cnf, proof: &[u8]) -> Option<bool> {
    let exe = std::env::var("DRAT_TRIM").ok().filter(|p| std::path::Path::new(p).exists())?;
    let dir: PathBuf = std::env::temp_dir().join(format!("rs-sat-logic-proof-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (cnf_path, proof_path) = (dir.join(format!("{name}.cnf")), dir.join(format!("{name}.drat")));
    write_dimacs(cnf, &cnf_path).unwrap();
    std::fs::write(&proof_path, proof).unwrap();
    let output = Command::new(&exe).arg(&cnf_path).arg(&proof_path).output().unwrap();
    let _ = std::fs::remove_file(&cnf_path);
    let _ = std::fs::remove_file(&proof_path);
    let text = String::from_utf8_lossy(&output.stdout);
    Some(text.lines().any(|l| l.trim() == "s VERIFIED"))
}

#[test]
fn oxisat_proofs_are_verified() {
    let mut deletions_seen = false;
    for (name, cnf) in instances() {
        let steps = memory_proof(&cnf);
        assert_eq!(check_steps(&cnf, &steps, false).verdict, Verdict::Verified, "{name}");
        assert_eq!(check_steps(&cnf, &steps, true).verdict, Verdict::Verified, "{name} ignoring deletions");
        deletions_seen |= steps.iter().any(|s| s.deletion);
        // The memory sink saw exactly what DratWriter writes.
        let binary = writer_proof(&cnf, DratFormat::Binary);
        assert_eq!(steps_to_binary(&steps), binary, "{name}");
        let text = writer_proof(&cnf, DratFormat::Text);
        assert_eq!(steps_to_text(&steps).into_bytes(), text, "{name}");
        assert_eq!(check(&cnf, &binary, false), Verdict::Verified, "{name} binary");
        assert_eq!(check(&cnf, &text, false), Verdict::Verified, "{name} text");
        if let Some(ok) = drat_trim(name, &cnf, &binary) {
            assert!(ok, "drat-trim rejected {name}");
        }
    }
    assert!(deletions_seen, "no proof exercised deletions");
}

fn rejected(cnf: &Cnf, proof: &[u8]) -> bool {
    matches!(check(cnf, proof, false), Verdict::NotVerified { .. })
}

#[test]
fn tampered_proofs_are_rejected() {
    // Both instances contain the unit clause x1 (colour of 1 fixed), so ¬x1 is not RUP.
    for (name, cnf) in [("schur-3-14", schur::schur(14, 3)), ("vdw-2-4-35", vdw::vdw(35, 4))] {
        let mut steps = memory_proof(&cnf);
        let first = steps.iter().position(|s| !s.deletion).unwrap();
        // A lemma rewritten into a false clause.
        steps[first].lits = vec![encode::dimacs_lit(-1)];
        let verdict = check_steps(&cnf, &steps, false).verdict;
        assert!(
            matches!(verdict, Verdict::NotVerified { step, .. } if step == first),
            "{name}: rewritten lemma"
        );
        let binary = steps_to_binary(&steps);
        assert!(rejected(&cnf, &binary), "{name}: rewritten lemma (binary)");
        if let Some(ok) = drat_trim(name, &cnf, &binary) {
            assert!(!ok, "{name}: drat-trim accepted a rewritten lemma");
        }
    }
    let cnf = random_unsat(150, 7);
    let steps = memory_proof(&cnf);
    assert!(steps.len() > 100);
    // Only the first half of the steps: no empty clause.
    let half = steps_to_binary(&steps[..steps.len() / 2]);
    assert!(rejected(&cnf, &half), "truncated at a step boundary");
    // Binary cut in the middle of a record. A 0 byte only ends a record
    // (literal numbers are at least 2 and their last byte is non-zero).
    let binary = steps_to_binary(&steps);
    let boundaries: Vec<usize> = std::iter::once(0)
        .chain((0..binary.len()).filter(|&i| binary[i] == 0).map(|i| i + 1))
        .collect();
    let cuts: Vec<usize> = (1..binary.len()).filter(|i| boundaries.binary_search(i).is_err()).step_by(997).collect();
    assert!(cuts.len() > 3);
    for cut in cuts {
        let verdict = check(&cnf, &binary[..cut], false);
        assert!(matches!(verdict, Verdict::NotVerified { .. }), "cut at byte {cut}");
    }
    // A text proof cut mid-line.
    let mut text = steps_to_text(&steps[..steps.len() / 2]).into_bytes();
    text.extend(b"12 -7");
    assert!(rejected(&cnf, &text), "text proof cut mid-line");
}

/// Schur 4 colours, n = 45: about 2.3 million conflicts (run with `--release -- --ignored`).
#[test]
#[ignore]
fn schur_4_45_proof_is_verified() {
    let cnf = schur::schur(45, 4);
    let steps = memory_proof(&cnf);
    let report = check_steps(&cnf, &steps, false);
    assert_eq!(report.verdict, Verdict::Verified);
    let binary = steps_to_binary(&steps);
    if let Some(ok) = drat_trim("schur-4-45", &cnf, &binary) {
        assert!(ok, "drat-trim rejected schur-4-45");
    }
    // A truncated binary proof of the real instance is rejected.
    let cut = binary.len() / 2 + 1;
    assert!(rejected(&cnf, &binary[..cut]) || binary[cut - 1] == 0);
}
