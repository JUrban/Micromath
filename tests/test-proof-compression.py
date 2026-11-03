"""Streaming transport, including decoder failure after a valid proof body."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def run(*args, ok=True, **kwargs):
    result = subprocess.run(list(map(str, args)), capture_output=True, timeout=30, **kwargs)
    assert (result.returncode == 0) == ok, (args, result)
    return result


if not shutil.which("zstd"):
    print("Skipping optional proof compression checks: zstd not installed.")
    raise SystemExit(0)

with tempfile.TemporaryDirectory(prefix="mini-logic-zstd-") as directory:
    root = Path(directory)
    axioms, challenge = root / "axioms.dump", root / "challenge.dump"
    plain = root / "solution.proof"
    # Filenames are passed directly to open, never interpreted by a shell.
    compressed = root / "solution ' $(false); proof.zst"
    run("./build-axioms", "--boolean", axioms)
    run("./sat/build-challenge", axioms, "sat/examples/unsat5.cnf", challenge)
    for options in ((), ("--raw",), ("--zstd-level", "1"),
                    ("--raw", "--zstd-level", "1"), ("--zstd-level", "3", "--raw")):
        for output in (plain, compressed):
            run("./sat/prove-lrat", challenge, "sat/examples/unsat5.lrat", output, *options)
            assert run("./check-solution", challenge, output).stdout == b"challenge proven\n"
        body = plain.read_bytes()
        assert run("zstd", "-dc", compressed).stdout == body
        # stdin/stdout remain available for external pipelines.
        assert run("./check-solution", challenge, "-", input=body).stdout == b"challenge proven\n"
        streamed = run("./sat/prove-lrat", challenge, "sat/examples/unsat5.lrat", "-", *options)
        assert streamed.stdout == body

    for options in (("--zstd-level",), ("--zstd-level", "0"),
                    ("--zstd-level", "20"), ("--zstd-level", "-1"),
                    ("--zstd-level", "1x"), ("--zstd-level", "999999999999999999")):
        result = run("./sat/prove-lrat", challenge, "sat/examples/unsat5.lrat",
                     compressed, *options, ok=False)
        assert b"--zstd-level requires" in result.stderr

    optimized = root / "optimized.proof.zst"
    run("./build/tests/optimize-proof", challenge, compressed, optimized)
    assert run("./check-solution", challenge, optimized).stdout == b"challenge proven\n"
    run("./build/tests/sat/prove-clauses", challenge, compressed)
    assert b"absorptions proven" in run("./build/tests/sat/check-clauses", challenge, compressed).stdout

    valid = optimized.read_bytes()
    damaged = root / "damaged.proof.zst"
    for data in (b"", valid[:5], valid[:-1], valid[:-4],
                 valid[:-1] + bytes([valid[-1] ^ 1]), valid + b"garbage"):
        damaged.write_bytes(data)
        assert run("./check-solution", challenge, damaged, ok=False).stdout == b"invalid solution\n"

    # A decoder that emits a complete valid stream and then fails must never
    # produce a successful verdict, even though replay itself has succeeded.
    binary = root / "bin"
    binary.mkdir()
    decoder = binary / "zstd"
    decoder.write_text('#!/bin/sh\n/bin/cat "$PROOF_BODY"\nexit 1\n')
    decoder.chmod(0o755)
    env = dict(os.environ, PATH=str(binary), PROOF_BODY=str(plain))
    assert run("./check-solution", challenge, optimized, env=env, ok=False).stdout == b"invalid solution\n"
    # Absent zstd fails explicitly; uncompressed files still work without it.
    decoder.unlink()
    assert run("./check-solution", challenge, optimized, env=env, ok=False).stdout == b"invalid solution\n"
    assert run("./check-solution", challenge, plain, env=env).stdout == b"challenge proven\n"
    run("./sat/prove-lrat", challenge, "sat/examples/unsat5.lrat", compressed, env=env, ok=False)
    full = root / "full.zst"
    full.symlink_to("/dev/full")
    run("./sat/prove-lrat", challenge, "sat/examples/unsat5.lrat", full, ok=False)

print("Passed compressed/raw proof round trips, pipelines, and transport failure checks.")
