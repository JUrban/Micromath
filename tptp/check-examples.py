#!/usr/bin/env python3
"""Run external tools against a small corpus; no Micromath proof translation."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
EXAMPLES = [
    ("local/resolution.p", "Unsatisfiable", False),
    ("local/equality.p", "Unsatisfiable", False),
    ("local/factoring.p", "Unsatisfiable", False),
    ("local/fof.p", "Theorem", False),
    ("local/quantifiers.p", "Theorem", False),
    ("local/skolem-function.p", "Unsatisfiable", False),
    ("local/avatar.p", "Unsatisfiable", True),
    ("local/typed.p", "Theorem", False),
    ("local/countersatisfiable.p", "CounterSatisfiable", False),
    ("Problems/PUZ/PUZ001+1.p", "Theorem", False),
    ("Problems/MGT/MGT031-1.p", "Satisfiable", False),
    ("Problems/SYN/SYN075-1.p", "Unsatisfiable", False),
    ("Problems/SYN/SYN075+1.p", "Theorem", False),
    ("Problems/BOO/BOO003-4.p", "Unsatisfiable", False),
    ("Problems/PUZ/PUZ001-1.p", "Unsatisfiable", False),
    ("Problems/MGT/MGT019+2.p", "CounterSatisfiable", False),
]


def run(command, stdout, stderr, timeout, stdin=None, cwd=None):
    start = time.monotonic()
    with stdout.open("wb") as out, stderr.open("wb") as err:
        try:
            process = subprocess.run(command, stdin=stdin, stdout=out, stderr=err,
                                     timeout=timeout, cwd=cwd, check=False)
            code = process.returncode
        except subprocess.TimeoutExpired:
            code = "timeout"
    return {"command": command, "exit": code,
            "seconds": round(time.monotonic() - start, 3)}


def inspect(args, proof, stem):
    command = [args.swipl, "-q", "-s", str(HERE / "inspect-proof.pl"), "--",
               str(args.isinglass), str(stem.with_suffix(".ir"))]
    with proof.open("rb") as source:
        result = run(command, stem.with_suffix(".json"), stem.with_suffix(".err"),
                     args.timeout, stdin=source, cwd=args.isinglass)
    try:
        result.update(json.loads(stem.with_suffix(".json").read_text()))
    except (ValueError, UnicodeError):
        result["outcome"] = "timeout" if result["exit"] == "timeout" else "error"
    return result


def version(command):
    return subprocess.check_output(command, text=True, timeout=10).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="*",
                        help="optional problems with a TPTP Status header; default: bundled corpus")
    parser.add_argument("--vampire", default="/vampire/build/vampire")
    parser.add_argument("--isinglass", type=Path, default=Path("/isinglass"))
    parser.add_argument("--swipl", default="swipl")
    parser.add_argument("--timeout", type=int, default=15,
                        help="seconds per external tool (default: 15)")
    parser.add_argument("--include", type=Path, default=HERE / "examples",
                        help="TPTP root for include directives (default: tptp/examples)")
    parser.add_argument("--output", type=Path, default=HERE.parent / "build/tptp",
                        help="directory for proofs, IR, errors, and report.json")
    args = parser.parse_args()
    args.isinglass = args.isinglass.resolve()
    args.output = args.output.resolve()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    for key in ("vampire", "swipl"):
        executable = shutil.which(getattr(args, key))
        if not executable:
            parser.error(f"{key} executable not found: {getattr(args, key)}")
        setattr(args, key, str(Path(executable).resolve()))
    if not (args.isinglass / "src/main.pl").is_file():
        parser.error(f"Isinglass src/main.pl not found in {args.isinglass}")
    examples = EXAMPLES
    if args.files:
        examples = []
        for path in args.files:
            match = re.search(r"^%\s*Status\s*:\s*(\w+)", path.read_text(), re.M)
            if not match:
                parser.error(f"no TPTP Status header in {path}")
            examples.append((str(path.resolve()), match[1], False))
    if len({Path(path).stem for path, _, _ in examples}) != len(examples):
        parser.error("input basenames must be distinct (used for output filenames)")
    args.output.mkdir(parents=True, exist_ok=True)
    report = {"vampire": version([args.vampire, "--version"]),
              "prolog": version([args.swipl, "--version"]), "examples": []}
    revision = subprocess.run(["git", "-C", str(args.isinglass), "rev-parse", "HEAD"],
                              capture_output=True, text=True, timeout=10, check=False)
    report["isinglass_revision"] = revision.stdout.strip() or "unknown"

    # Guard against reporting success merely because Isinglass exits zero.
    unknown = args.output / "unknown-rule.tstp"
    unknown.write_text("fof(a,axiom,p,file('input.p',a)).\n"
                       "fof(b,plain,$false,inference(unknown_rule,[],[a])).\n")
    guard = inspect(args, unknown, args.output / "unknown-rule")
    empty = args.output / "empty.tstp"
    empty.write_text("")
    empty_guard = inspect(args, empty, args.output / "empty")
    report["guards"] = {"unknown_rule": guard, "empty": empty_guard}
    if not (guard.get("outcome") == "incomplete" and guard["exit"] == 1
            and empty_guard["exit"] != 0):
        raise RuntimeError("inspection guard failed; see output files")

    failures = 0
    for relative, expected, avatar in examples:
        path = HERE / "examples" / relative
        stem = args.output / path.stem
        proof = stem.with_suffix(".tstp")
        command = [args.vampire, "--proof", "tptp",
                   "--newcnf", "off", "--avatar", "on" if avatar else "off",
                   "--include", str(args.include.resolve()),
                   "-t", str(args.timeout), str(path)]
        result = {"file": relative, "expected": expected}
        result["vampire"] = run(command, proof, stem.with_suffix(".vampire.err"),
                                args.timeout + 2)
        statuses = re.findall(r"^% SZS status (\w+)", proof.read_text(), re.M)
        result["status"] = statuses[-1] if statuses else None
        if result["vampire"]["exit"] != 0 or result["status"] != expected:
            outcome = "solver-failed-or-unexpected-status"
        elif expected in ("Satisfiable", "CounterSatisfiable"):
            outcome = "negative-control (model not checked)"
        else:
            result["isinglass"] = inspect(args, proof, stem)
            outcome = result["isinglass"]["outcome"]
        result["outcome"] = outcome
        report["examples"].append(result)
        detail = result.get("isinglass", {})
        counts = (f"; {detail['ir_steps']} IR steps, "
                  f"{len(detail['pending'])} unresolved" if "ir_steps" in detail else "")
        print(f"{path.name:26} {outcome}{counts}", flush=True)
        if outcome not in ("reconstructed", "negative-control (model not checked)"):
            failures += 1

    report_path = args.output / "report.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Report: {report_path}; {failures} incomplete/failed examples")
    return 1 if failures else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, subprocess.SubprocessError, RuntimeError) as error:
        print(f"check-examples: {error}", file=sys.stderr)
        sys.exit(2)
