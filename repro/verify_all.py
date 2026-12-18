#!/usr/bin/env python3
"""verify_all.py: fail-closed verifier for the Turan K_k^3 (Ma-Zhao) Lean verification kit, version 1.0.0.

Python 3 standard library only. Run from the kit root:

    python3 -IB repro/verify_all.py                      # static checks + recorded results
    python3 -IB repro/verify_all.py --lean /path/to/lean # also a live Lean 4.37.0 compile of both files

What each label means (a label is printed only for checks that were actually run):

  STATIC_OK                 The SHA-256 manifest of the kit and the pinned SHA-256 of both Lean files
                            match. Each file begins with `module` and has `public import Init` as its
                            only import. A forbidden-token scan of each whole file (comments included)
                            finds nothing.
  RECORDED_DUAL_ISA_OK      The four shipped records of official Lean 4.37.0 checks (2 files x
                            {x86_64, aarch64}) refer to these exact files and to the official
                            binaries. Each reports exit 0 with zero errors and zero warnings, lists
                            every required declaration, and every listed declaration depends only on
                            propext, Classical.choice and Quot.sound (MZ.test5 and MZ.test6 depend on
                            none). The x86_64 and aarch64 axiom tables are identical.
                            These are RECORDS of earlier runs; nothing is re-run by this check.
  LIVE_LEAN_OK              (only with --lean) The given Lean binary reports version 4.37.0 and
                            compiles both files, one at a time, with exit 0, no error or warning and
                            no sorryAx. Every `#print axioms` line names only standard axioms, and
                            every required declaration is present.

Overall verdict:
  PASS_STATIC_AND_RECORDED          static checks + recorded dual-ISA results; live Lean NOT run
  PASS_STATIC_RECORDED_AND_LIVE     the above plus a live Lean compile on this machine
  FAIL                              any check failed (exit 1)
  CONTROLS_FAILED                   a built-in negative control was not rejected (exit 2)

Built-in controls run first, on in-memory mutants, and each must be rejected or the verifier
refuses to give a verdict:
  - a forbidden token;
  - a second import;
  - a record with a non-standard axiom;
  - a record hiding a warning behind PASS;
  - a record missing a required declaration;
  - a record of a different file;
  - an aarch64 record whose axiom table differs from x86_64;
  - a transcript with a duplicated declaration line.
"""
import copy
import hashlib
import json
import os
import re
import subprocess
import sys

FILES = {
    "solution": {
        "path": "repro/lean/Solution.lean",
        "sha256": "33be49dab2afd96478b3a3c282afcf5733fa4b65144c19aeb7792affcd4f45cb",
        "required": ["turan_triples", "turan_five", "turan_six", "MZ.asEdges", "MZ.allGood",
                     "MZ.test5", "MZ.test6"],
        "axiom_free": ["MZ.test5", "MZ.test6"],
    },
    "uniform": {
        "path": "repro/lean/Ma_Zhao_Uniform.lean",
        "sha256": "244fdc20e1a3b3f1c46b9eb9f8a8a924ad50565caef3f041eee36eb92478ae17",
        "required": ["MZ.ma_zhao", "MZ.uniform_explicit", "MZ.triple_count", "MZ.ma_zhao_explicit"],
        "axiom_free": [],
    },
}
ISAS = ["x86_64", "aarch64"]
LEAN_BIN_SHA256 = {"x86_64": "d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490",
                   "aarch64": "0575085986a3f5e80231fe297f710449847b31248919325df4af334b8cd33735"}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = [r"\bsorry\b", r"\badmit\b", r"native_decide", r"bv_decide", r"implemented_by",
             r"\bextern\b", r"\bunsafe\b", r"\bopaque\b", r"partial\s+def", r"\baxiom\b",
             r"\bmacro\b", r"\belab\b", r"\bsyntax\b", r"\bnotation\b", r"#eval", r"#exit",
             r"run_cmd", r"run_tac", r"\binitialize\b", r"ofReduceBool", r"trustCompiler",
             r"\bIO\b", r"open\s+Lean", r"\bLean\.", r"\battribute\b", r"debug\.", r"@\[csimp"]


def record_path(isa, key):
    return f"repro/receipts/lean_check_{isa}_{key}.json"


def transcript_path(isa, key):
    return f"transcripts/lean-axioms-{isa}-{key}.txt"


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def scan_source(text):
    """Return a list of problems found in one Lean source text."""
    bad = []
    for pat in FORBIDDEN:
        for m in re.finditer(pat, text):
            line = text.count("\n", 0, m.start()) + 1
            bad.append(f"forbidden token {pat!r} at line {line}")
    lines = text.splitlines()
    if not lines or lines[0].strip() != "module":
        bad.append("first line is not `module`")
    imports = [l.strip() for l in lines if re.match(r"\s*(public\s+)?import\s", l)]
    if imports != ["public import Init"]:
        bad.append(f"imports are {imports}, expected exactly ['public import Init']")
    return bad


def check_record(rec, isa, key):
    """Return a list of problems in one recorded Lean check."""
    spec = FILES[key]
    bad = []
    tag = f"{isa}/{key}"
    if rec.get("isa") != isa:
        bad.append(f"{tag}: record isa is {rec.get('isa')!r}")
    if "version 4.37.0" not in str(rec.get("lean_version", "")):
        bad.append(f"{tag}: Lean version is not 4.37.0")
    if rec.get("lean_bin_sha256") != LEAN_BIN_SHA256.get(isa):
        bad.append(f"{tag}: Lean binary sha256 does not match the official {isa} 4.37.0 release")
    if rec.get("file_sha256") != spec["sha256"]:
        bad.append(f"{tag}: record refers to a different file")
    if rec.get("verdict") != "PASS" or rec.get("exit_code") != 0:
        bad.append(f"{tag}: recorded verdict/exit is {rec.get('verdict')}/{rec.get('exit_code')}")
    if rec.get("errors_count") != 0 or rec.get("warnings_count") != 0:
        bad.append(f"{tag}: recorded errors/warnings {rec.get('errors_count')}/{rec.get('warnings_count')}")
    th = rec.get("theorems")
    if not isinstance(th, dict) or not th:
        return bad + [f"{tag}: no theorem list"]
    if sorted(th) != sorted(spec["required"]):
        bad.append(f"{tag}: recorded declarations {sorted(th)} differ from {sorted(spec['required'])}")
    for name, axs in th.items():
        if not isinstance(axs, list) or not set(axs) <= STANDARD:
            bad.append(f"{tag}: {name} depends on {axs}")
    for name in spec["axiom_free"]:
        if th.get(name) not in ([], None):
            bad.append(f"{tag}: {name} expected to depend on no axioms")
    return bad


def parse_axiom_lines(text):
    """Parse `'name' depends on axioms: [a, b]` lines. Duplicates are reported."""
    out, dups = {}, []
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        name = m.group(1)
        if name in out:
            dups.append(name)
        out[name] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
        if m.group(1) in out:
            dups.append(m.group(1))
        out[m.group(1)] = []
    return out, dups


def check_transcript(text, tag, key):
    spec = FILES[key]
    bad = []
    th, dups = parse_axiom_lines(text)
    if dups:
        bad.append(f"{tag} transcript: duplicated declaration lines {sorted(set(dups))}")
    if sorted(th) != sorted(spec["required"]):
        bad.append(f"{tag} transcript: declarations {sorted(th)} differ from {sorted(spec['required'])}")
    for name, axs in th.items():
        if not set(axs) <= STANDARD:
            bad.append(f"{tag} transcript: {name} depends on {axs}")
    return bad


def check_isa_agreement(records):
    bad = []
    for key in FILES:
        if records[("x86_64", key)].get("theorems") != records[("aarch64", key)].get("theorems"):
            bad.append(f"{key}: x86_64 and aarch64 axiom tables differ")
    return bad


def run_controls(texts, records):
    """Each in-memory mutant must be rejected. Returns the controls that were NOT rejected."""
    failures = []
    t = texts["solution"]
    if not scan_source(t + "\ntheorem t : False := by sorry\n"):
        failures.append("forbidden-token mutant accepted")
    if not scan_source(t.replace("public import Init", "public import Init\npublic import Lean", 1)):
        failures.append("extra-import mutant accepted")
    base = records[("x86_64", "solution")]
    r = copy.deepcopy(base); r["theorems"]["turan_triples"] = ["propext", "sorryAx"]
    if not check_record(r, "x86_64", "solution"):
        failures.append("non-standard-axiom record accepted")
    r = copy.deepcopy(base); r["warnings_count"] = 1
    if not check_record(r, "x86_64", "solution"):
        failures.append("record hiding a warning behind PASS accepted")
    r = copy.deepcopy(base); del r["theorems"]["turan_five"]
    if not check_record(r, "x86_64", "solution"):
        failures.append("record missing a required declaration accepted")
    r = copy.deepcopy(base); r["file_sha256"] = "0" * 64
    if not check_record(r, "x86_64", "solution"):
        failures.append("record of a different file accepted")
    recs = copy.deepcopy(records); recs[("aarch64", "uniform")]["theorems"]["MZ.ma_zhao"] = ["propext"]
    if not check_isa_agreement(recs):
        failures.append("ISA disagreement accepted")
    line = "'turan_triples' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    good = "".join(f"'{n}' depends on axioms: [propext]\n" for n in base["theorems"])
    if not check_transcript(good + line, "control", "solution"):
        failures.append("transcript with a duplicated declaration line accepted")
    return failures


def live_lean(lean, path, key):
    bad = []
    try:
        v = subprocess.run([lean, "--version"], capture_output=True, text=True, timeout=60)
    except Exception as e:
        return [f"cannot run {lean}: {e}"]
    if "version 4.37.0" not in v.stdout:
        return [f"Lean binary is not 4.37.0: {v.stdout.strip()}"]
    try:
        p = subprocess.run([lean, "-j", "1", os.path.basename(path)], cwd=os.path.dirname(path),
                           capture_output=True, text=True, timeout=3600)
    except subprocess.TimeoutExpired:
        return [f"{key}: live Lean compile timed out after 3600 s"]
    out = p.stdout + p.stderr
    if p.returncode != 0:
        bad.append(f"{key}: live Lean exit code {p.returncode}")
    if re.search(r"\berror\b", out):
        bad.append(f"{key}: live Lean output contains an error")
    if re.search(r"\bwarning\b", out):
        bad.append(f"{key}: live Lean output contains a warning")
    if "sorryAx" in out:
        bad.append(f"{key}: live Lean output mentions sorryAx")
    bad += check_transcript(out, f"live/{key}", key)
    return bad


def main():
    args = sys.argv[1:]
    lean = None
    if "--lean" in args:
        i = args.index("--lean")
        if i + 1 >= len(args):
            print("usage: python3 -IB repro/verify_all.py [--lean /path/to/lean]")
            return 2
        lean = args[i + 1]
    root = os.getcwd()
    for spec in FILES.values():
        if not os.path.exists(os.path.join(root, spec["path"])):
            print(f"FAIL: run from the kit root ({spec['path']} not found)")
            return 1

    texts = {k: open(os.path.join(root, s["path"]), encoding="utf-8").read() for k, s in FILES.items()}
    records = {(isa, k): json.load(open(os.path.join(root, record_path(isa, k)), encoding="utf-8"))
               for isa in ISAS for k in FILES}

    failed_controls = run_controls(texts, records)
    if failed_controls:
        print("CONTROLS_FAILED:", "; ".join(failed_controls))
        return 2
    print("controls: 8/8 negative controls rejected as required")

    problems = []
    sums = os.path.join(root, "SHA256SUMS")
    if not os.path.exists(sums):
        problems.append("SHA256SUMS missing")
    else:
        listed = 0
        for line in open(sums, encoding="utf-8"):
            line = line.strip()
            if not line:
                continue
            digest, name = line.split(None, 1)
            name = name.lstrip("*")
            listed += 1
            if not os.path.exists(os.path.join(root, name)):
                problems.append(f"manifest file missing: {name}")
            elif sha256_file(os.path.join(root, name)) != digest:
                problems.append(f"sha256 mismatch: {name}")
        print(f"manifest: {listed} entries checked")
    for key, spec in FILES.items():
        if sha256_file(os.path.join(root, spec["path"])) != spec["sha256"]:
            problems.append(f"{spec['path']}: sha256 differs from the pinned value")
        problems += [f"{spec['path']}: {p}" for p in scan_source(texts[key])]
    if problems:
        print("FAIL:", "; ".join(problems))
        return 1
    print("STATIC_OK")

    for isa in ISAS:
        for key in FILES:
            problems += check_record(records[(isa, key)], isa, key)
            tpath = os.path.join(root, transcript_path(isa, key))
            if os.path.exists(tpath):
                problems += check_transcript(open(tpath, encoding="utf-8").read(), f"{isa}/{key}", key)
            else:
                problems.append(f"transcript missing for {isa}/{key}")
    problems += check_isa_agreement(records)
    if problems:
        print("FAIL:", "; ".join(problems))
        return 1
    print("RECORDED_DUAL_ISA_OK (records of earlier official runs; not re-run here)")

    if lean is None:
        print("live Lean: NOT RUN (pass --lean /path/to/lean-4.37.0/bin/lean to run it)")
        print("VERDICT: PASS_STATIC_AND_RECORDED")
        return 0
    for key, spec in FILES.items():
        problems += live_lean(lean, os.path.join(root, spec["path"]), key)
    if problems:
        print("FAIL:", "; ".join(problems))
        return 1
    print("LIVE_LEAN_OK")
    print("VERDICT: PASS_STATIC_RECORDED_AND_LIVE")
    return 0


if __name__ == "__main__":
    sys.exit(main())
