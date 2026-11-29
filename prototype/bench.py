#!/usr/bin/env python3
"""Run solver binaries on the test CNFs with time limits and print a TSV table.

usage: bench.py OUT.tsv BIN [BIN ...] [-- extra solver args]
A BIN may carry a label: label=bin (e.g. no-restart=cdcl) with args after '::'
e.g.  bench.py runs/ab.tsv 'norestart=cdcl::--no-restart'
"""
import re, subprocess, sys, time, os

HERE = os.path.dirname(os.path.abspath(__file__))
CNF = os.path.join(HERE, "..", "goal", "cnf")
FILES = ["schur-3-13", "schur-3-14", "vdw-2-4-34", "vdw-2-4-35", "ramsey-4-4-17",
         "schur-4-44", "schur-4-45", "ramsey-4-4-18"]
only = os.environ.get("ONLY")
if only:
    FILES = only.split(",")

def run(label, binary, args, f):
    limit = 600 if f == "schur-4-45" else 120
    cmd = [os.path.join(HERE, "target", "release", binary), os.path.join(CNF, f + ".cnf")] + args
    t0 = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=limit)
        out, err, to = p.stdout, p.stderr, False
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
        err = (e.stderr or b"").decode() if isinstance(e.stderr, bytes) else (e.stderr or "")
        to = True
    wall = time.time() - t0
    stat = lambda k: (re.search(rf"^c {k}: (\d+)", out, re.M) or [None, "-"])[1]
    if to:
        res = f"TIMEOUT({limit}s)"
    else:
        res = "SAT" if "s SATISFIABLE" in out else "UNSAT" if "s UNSATISFIABLE" in out else "??"
    model = "OK" if "model check: OK" in out else ("FAILED" if "FAILED" in out else "")
    prog = [l for l in err.splitlines() if l.startswith("c progress")]
    row = [label, f, res, f"{wall:.2f}", stat("conflicts"), stat("decisions"), model,
           prog[-1] if (to and prog) else ""]
    return "\t".join(row)

def main():
    out = sys.argv[1]
    with open(out, "w") as fh:
        fh.write("solver\tcnf\tresult\twall_s\tconflicts\tdecisions\tmodel\tlast_progress\n")
        for spec in sys.argv[2:]:
            label, _, rest = spec.partition("=") if "=" in spec else (spec, "", spec)
            binary, _, a = rest.partition("::")
            args = a.split() if a else []
            for f in FILES:
                line = run(label, binary, args, f)
                print(line, flush=True)
                fh.write(line + "\n")
                fh.flush()

main()
