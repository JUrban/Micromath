"""Optimized Cantor-Bernstein proof, replay, cost bounds, and raw export."""
import pathlib
import re
import subprocess
import tempfile


with tempfile.TemporaryDirectory(prefix="mini-logic-cb-replay-") as directory:
    root = pathlib.Path(directory)
    axioms, challenge, proof = (str(root / name) for name in
                                ("axioms.umd", "challenge.umd", "solution.ump"))
    subprocess.run(["./build-axioms", axioms], check=True)
    subprocess.run(["./definitions/build-cantor-bernstein-challenge", axioms, challenge], check=True)
    sampled_step = 30000
    result = subprocess.run(["./prover/prove-cantor-bernstein", challenge, proof,
                             f"--profile-step={sampled_step}"], capture_output=True, check=True)
    print("\n".join(line for line in result.stderr.decode().splitlines()
                    if not line.startswith(("PROFILE ", "SAMPLE ", "CHILD "))))
    match = re.search(rb"Exported (\d+) of (\d+) kernel steps", result.stderr)
    assert match, result
    exported, calls = map(int, match.groups())
    assert 0 < exported < calls, (exported, calls)
    # Count work actually performed, before export removes dead/duplicate steps.
    # Unrestricted image/binder transport is shared with the recursion library.
    assert calls < 81_500 and exported < 49_400, (calls, exported)
    # Exclusive lemma costs partition all executed work. Inclusive counts
    # overlap when one mathematical lemma calls another.
    profile = {}
    for line in result.stderr.decode().splitlines():
        if line.startswith("PROFILE ") and " | " in line:
            name, numbers = line[8:].split(" | ")
            profile[name] = list(map(int, numbers.split()))
    assert sum(row[2] for row in profile.values()) == calls
    assert all(row[1] >= row[2] and sum(row[3:]) == row[2] for row in profile.values())
    assert profile["cb_function_preimage"][0] == 1 and profile["direct_projection"][0] == 2
    assert "fun_inverse_injection" not in profile and "cb_glued_bijection" not in profile
    assert not any(name.startswith("logic_eq_") for name in profile)
    assert "eq_conditional_select" not in profile
    assert profile["conditional_predicate"][0] == 2
    assert pathlib.Path(proof).stat().st_size < 466_000
    conditional = re.search(rb"Conditional equality: (\d+) kernel calls", result.stderr)
    assert conditional and 0 < int(conditional[1]) < calls
    # Every sampled invocation partitions into its direct work and children.
    # Child rows aggregate same-named siblings; SAMPLE rows follow the one
    # particular invocation containing the selected instruction.
    samples, children = {}, {}
    for line in result.stderr.decode().splitlines():
        if line.startswith("SAMPLE "):
            label, numbers = line.split(" | ")
            level = int(label.split()[1])
            samples[level] = list(map(int, numbers.split()))
        elif line.startswith("CHILD "):
            label, numbers = line.split(" | ")
            level = int(label.split()[1])
            children[level] = children.get(level, 0) + int(numbers.split()[1])
    assert samples[0][2] == calls
    assert sorted(samples) == list(range(len(samples)))
    for level, (first, last, total, direct) in samples.items():
        assert first <= sampled_step <= last and total == last - first + 1
        assert direct + children.get(level, 0) == total
        if level:
            assert samples[level-1][0] <= first <= last <= samples[level-1][1]
    result = subprocess.run(["./check-solution", challenge, proof],
                            capture_output=True, check=True)
    assert result.stdout == b"challenge proven\n", result
    print(f"Cantor-Bernstein independently replayed ({pathlib.Path(proof).stat().st_size:,} proof bytes).")
    # The optional raw path must still be checkable, and postprocessing that
    # trace must produce exactly the same certificate as direct export.
    raw, compact = str(root / "raw.ump"), str(root / "compact.ump")
    baseline = subprocess.run(["./prover/prove-cantor-bernstein", challenge, raw, "--raw"], capture_output=True, check=True)
    assert f"Exported {calls} of {calls} kernel steps (raw)".encode() in baseline.stderr
    result = subprocess.run(["./check-solution", challenge, raw], capture_output=True, check=True)
    assert result.stdout == b"challenge proven\n", result
    subprocess.run(["./build/tests/optimize-proof", challenge, raw, compact], capture_output=True, check=True)
    # Compare in chunks so the test need not retain two certificates in RAM.
    with open(proof, "rb") as first, open(compact, "rb") as second:
        while True:
            a, b = first.read(65536), second.read(65536)
            assert a == b
            if not a:
                break
    print("Raw replay and standalone optimization agree with direct export.")
    # The valid prefix cannot hide an invalid final instruction or truncation.
    with open(proof, "r+b") as f:
        f.seek(-1, 2)
        f.truncate()
    result = subprocess.run(["./check-solution", challenge, proof], capture_output=True)
    assert result.returncode != 0 and result.stdout == b"invalid solution\n", result
