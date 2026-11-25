#!/usr/bin/env python3
"""Offline finite pilot, adversarial witnesses, independent kernel replay.

Generated dumps/proofs live in a temporary directory and are removed; only a
small measurements report survives. No graph-theoretic soundness is asserted.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
DATA = ROOT / "prover/four-color/data"
PILOT = str(ROOT / "build/four-color/pilot")
REPORT = ROOT / "build/four-color/pilot-results.json"


def reference_boundary_states(config):
    """Independent differential oracle: cfcolor.v's H/Y/R edge-trace recurrence.

    Adapted from Microsoft/Inria's CeCILL-B reference; see data/NOTICE.md.
    It neither constructs darts nor invokes the pilot's graph-color search.
    """
    words = config.read_text().split()
    program = words[3+int(words[2]):-1]
    traces = {(1, 1), (2, 2), (3, 3)}
    for op in reversed(program):
        new = set()
        for trace in traces:
            if op == "Y":
                others = tuple(c for c in (1, 2, 3) if c != trace[0])
                new.add(others+trace[1:]); new.add(others[::-1]+trace[1:])
            elif op == "H":
                if trace[0] == trace[1]:
                    new.update((c, c)+trace[2:] for c in (1, 2, 3) if c != trace[0])
                else:
                    new.add((trace[1], trace[0])+trace[2:])
            else:
                rotation = int(op)
                new.add(trace[rotation:]+trace[:rotation])
        traces = new
    result = set()
    for trace in traces:
        colors = [0]
        for c in trace[:-1]: colors.append(colors[-1] ^ c)
        assert colors[-1] ^ trace[-1] == 0
        rename = {}
        # cpcolor1 follows cpring; the pilot follows cfring = rev(cpring).
        result.add(tuple(rename.setdefault(c, len(rename)) for c in reversed(colors)))
    return result


def boundary_states(n):
    def visit(prefix):
        if len(prefix) == n:
            if prefix[-1] != prefix[0]: yield prefix
            return
        for c in range(min(4, max(prefix)+2)):
            if c != prefix[-1]: yield from visit(prefix+(c,))
    return list(visit((0,)))


def run(args, *, ok=True, slots=False):
    env = os.environ.copy()
    # Make the measured backend explicit; do not inherit development overrides.
    for key in list(env):
        if key.startswith(("MICROMATH_FILTER_", "MICROMATH_SAT_")):
            del env[key]
    if slots:
        env["MICROMATH_SLOT_STATS"] = "1"
    start = time.perf_counter()
    with tempfile.TemporaryFile(mode="w+") as log:
        process = subprocess.Popen(list(map(str, args)), stdout=log, stderr=log, env=env)
        _, status, usage = os.wait4(process.pid, 0)
        process.returncode = os.waitstatus_to_exitcode(status)
        log.seek(0)
        text = log.read()
    if (process.returncode == 0) != ok:
        raise AssertionError(f"Unexpected exit {process.returncode}: {args}\n{text[-6000:]}")
    return dict(output=text, seconds=time.perf_counter()-start,
                cpu_seconds=usage.ru_utime+usage.ru_stime, peak_rss_kib=usage.ru_maxrss)


def measure_proof(challenge, proof, command):
    result = run(command, slots=True)
    result["bytes"] = proof.stat().st_size
    result["highest_exported_slot"] = int(run(["./proof-slots", proof])["output"].strip())
    check = run(["./check-solution", challenge, proof])
    assert "challenge proven" in check["output"]
    result["check_seconds"] = check["seconds"]
    result["check_cpu_seconds"] = check["cpu_seconds"]
    output = result.pop("output")
    # Slot instrumentation emits a row per RUP addition. Retain aggregates,
    # not thousands of historical rows in this deliberately compact report.
    result["log"] = "\n".join(line for line in output.splitlines() if not line.startswith("SLOTS "))+"\n"
    steps = re.search(r"exported (\d+) of (\d+) kernel steps", output)
    if not steps:
        steps = re.search(r"Proof: (\d+) exported / (\d+) generated steps", output)
    assert steps, output
    result["exported_steps"], result["generated_steps"] = map(int, steps.groups())
    slot_rows = [json.loads(line[6:]) for line in output.splitlines() if line.startswith("SLOTS ")]
    if slot_rows:
        result["peak_live_theorems"] = max(row["peak_live"] for row in slot_rows)
        result["peak_scratch_theorems"] = max(row["peak_scratch"] for row in slot_rows)
    return result


report = {"scope": "conditional finite obligations, NOT four-color/reducibility soundness", "cases": {}}
with tempfile.TemporaryDirectory(prefix="pilot-test-", dir=ROOT / "build/four-color") as tmp:
    tmp = Path(tmp)
    bools = tmp / "bool.umd"
    run(["./build-axioms", "--fragment", "bool", bools])
    expected = {"cf001": (31, 16, 15, 15), "cf002": (91, 39, 52, 31),
                "cf006": (820, 266, 554, 215), "cf328": (2461, 500, 1391, 288)}
    for name, counts in expected.items():
        config, cert, prefix = DATA / f"{name}.config", tmp / f"{name}.cert", tmp / name
        search = run([PILOT, "search", config, cert, prefix])
        match = re.search(r"total=(\d+) extendable=(\d+) Kempe-eliminated=(\d+) contract=(\d+) uncovered=(\d+)", search["output"])
        assert match and tuple(map(int, match.groups())) == (*counts, 0), search["output"]
        ring = int(re.search(r"ring=(\d+)",search["output"])[1])
        states = boundary_states(ring)
        initial = set()
        for line in prefix.with_suffix(".cnf").read_text().splitlines():
            if line.startswith(("p", "c")): continue
            literals = list(map(int,line.split()))[:-1]
            if len(literals) == 1 and literals[0] < 0: initial.add(states[-literals[0]-1])
        assert initial == reference_boundary_states(config), "reference boundary orientation/color mismatch"
        checked = run([PILOT, "check", config, cert, tmp / f"{name}-replay"])
        for suffix in ("cnf", "lrat"):
            assert prefix.with_suffix("."+suffix).read_bytes() == (tmp / f"{name}-replay.{suffix}").read_bytes()
        challenge, proof = prefix.with_suffix(".umd"), prefix.with_suffix(".ump")
        run(["./sat/build-challenge", bools, prefix.with_suffix(".cnf"), challenge])
        measurement = measure_proof(challenge, proof, ["./sat/prove-lrat", challenge, prefix.with_suffix(".lrat"), proof])
        measurement.update(search=search, finite_check=checked, finite_certificate_bytes=cert.stat().st_size,
                           boundary_states=counts[0], extendable=counts[1], eliminated=counts[2], contract=counts[3])
        report["cases"][name] = measurement
        print(f"{name}: {measurement['exported_steps']:,} exported / {measurement['generated_steps']:,} generated; {measurement['bytes']:,} bytes")
        if name == "cf006":
            baseline = tmp / "cf006-selectors"
            run([PILOT, "check", config, cert, baseline, "--selectors"])
            bchallenge, bproof = baseline.with_suffix(".umd"), baseline.with_suffix(".ump")
            run(["./sat/build-challenge", bools, baseline.with_suffix(".cnf"), bchallenge])
            report["cases"]["cf006-selectors"] = measure_proof(bchallenge,bproof,
                ["./sat/prove-lrat",bchallenge,baseline.with_suffix(".lrat"),bproof])

    # Exact-map binding, missing cover, invalid swap, truncation and junk.
    cert = tmp / "cf001.cert"
    lines = cert.read_text().splitlines()
    n = int(lines[0].split()[2])
    first = n + 2  # header, map rows, elimination count, first elimination
    bad = tmp / "bad.cert"
    variants = [lines[:-1], lines+["unexpected"]]
    changed = lines.copy(); changed[first] = " ".join(changed[first].split()[:2]+["0"]); variants.append(changed)
    changed = lines.copy(); changed[first+1] = "0 0"; variants.append(changed)
    changed = lines.copy(); changed[0] = " ".join(changed[0].split()[:-1]+["0"]); variants.append(changed)
    for variant in variants:
        bad.write_text("\n".join(variant)+"\n")
        run([PILOT,"check",DATA/"cf001.config",bad],ok=False)
    run([PILOT,"check",DATA/"cf002.config",cert],ok=False)
    bad_config = tmp / "bad.config"
    config = (DATA/"cf001.config").read_text()
    for change in (config.replace("1 13","1 999"), config.replace("1 13","2 13 13"), config.replace("end", "end garbage")):
        bad_config.write_text(change)
        run([PILOT,"search",bad_config,bad],ok=False)

    # RUP must actually be replayed, not accepted because C accepted a certificate.
    bad_lrat = tmp/"bad.lrat"; bad_lrat.write_text("999999 0 0\n")
    run(["./sat/prove-lrat",tmp/"cf001.umd",bad_lrat,tmp/"bad.ump"],ok=False)

    fixture, hp = DATA/"present7-first.hubcap", tmp/"hubcap"
    run([PILOT,"hubcap",fixture,hp])
    original = fixture.read_text()
    bad_hubcap = tmp/"bad.hubcap"
    for change in (original.replace("1 2 5","1 2 6"), original.replace("s 4 G 7","s 1 G 7"),
                   original.replace("2 6 7 0","2 6 6 0"), original.replace("1 5 0","1 2 0")):
        bad_hubcap.write_text(change)
        run([PILOT,"hubcap",bad_hubcap,tmp/"bad-hubcap"],ok=False)
    base = tmp/"finitary.umd"
    run(["./build-axioms","--fragment","finitary",base])
    run(["./smt/build-lia-challenge",base,hp.with_suffix(".smt2"),hp.with_suffix(".umd")])
    report["cases"]["hubcap"] = measure_proof(hp.with_suffix(".umd"),hp.with_suffix(".ump"),
        ["./smt/prove-lia",hp.with_suffix(".umd"),hp.with_suffix(".sexp"),hp.with_suffix(".ump")])

REPORT.write_text(json.dumps(report,indent=2)+"\n")
print("Four-color pilot checks passed; measurements:",REPORT.relative_to(ROOT))
