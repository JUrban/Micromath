"""CLI file failures identify the path, operation, and OS error on stderr."""
import errno
import os
from pathlib import Path
import subprocess
import tempfile


def run(*args, **kwargs):
    return subprocess.run(list(map(str, args)), capture_output=True, timeout=30, **kwargs)


def success(*args):
    p = run(*args)
    assert p.returncode == 0, (args, p.stderr)
    return p


with tempfile.TemporaryDirectory(prefix="mini-logic-file-errors-") as directory:
    root = Path(directory)
    missing = root / "missing ' input"
    absent_dir = root / "missing directory" / "output.proof"
    axioms, dump, cnf, model, proof = [root / name for name in
                                    ("axioms.dump", "challenge.dump", "input.cnf", "model", "proof")]
    cnf.write_text("p cnf 1 1\n1 0\n")
    model.write_text("1 0\n")
    success("./build-axioms", "--boolean", axioms)
    success("./sat/build-challenge", axioms, cnf, dump)
    checks = 0

    def failure(args, path, action, number=errno.ENOENT, **kwargs):
        global checks
        p = run(*args, **kwargs)
        assert p.returncode != 0, args
        assert str(path).encode() in p.stderr, (args, p.stderr)
        assert action.encode() in p.stderr and os.strerror(number).encode() in p.stderr, (args, p.stderr)
        assert b"Logic failure" not in p.stderr, (args, p.stderr)
        assert p.stdout == (b"invalid solution\n" if args[0] == "./check-solution" else b""), (args, p.stdout)
        checks += 1
        return p

    for program, rest in (
        ("./sat/disprove-model", [model, proof]),
        ("./sat/prove-lrat", ["sat/examples/unsat5.lrat", proof]),
        ("./build/tests/sat/prove-clauses", [proof]),
        ("./build/tests/sat/check-clauses", [proof]),
        ("./sat/build-challenge", [cnf, dump]),
        ("./definitions/build-cantor-bernstein-challenge", [dump]),
        ("./prover/prove-cantor-bernstein", [proof]),
        ("./print-dump", []),
        ("./check-solution", [proof]),
        ("./build/tests/optimize-proof", [proof, absent_dir]),
    ):
        failure([program, missing, *rest], missing, "open for reading")

    for program, rest in (
        ("./sat/disprove-model", [proof]),
        ("./sat/prove-lrat", [proof]),
        ("./build/tests/sat/check-clauses", []),
        ("./check-solution", []),
        ("./build/tests/optimize-proof", [proof]),
    ):
        proof.write_bytes(b"preserve existing output")
        failure([program, dump, missing, *rest], missing, "open for reading")
        assert proof.read_bytes() == b"preserve existing output"
    failure(["./sat/build-challenge", axioms, missing, dump], missing, "open for reading")
    failure(["./build-axioms", "--boolean", absent_dir], absent_dir, "open for writing")
    failure(["./sat/build-challenge", axioms, cnf, absent_dir], absent_dir, "open for writing")

    for target, number in ((absent_dir, errno.ENOENT), (root, errno.EISDIR),
                           (Path(str(absent_dir) + ".zst"), errno.ENOENT)):
        failure(["./sat/disprove-model", dump, model, target], target, "open for writing", number)
        failure(["./build/tests/sat/prove-clauses", dump, target], target, "open for writing", number)

    empty_path = root / "empty-bin"
    empty_path.mkdir()
    env = dict(os.environ, PATH=str(empty_path))
    compressed = root / "existing.proof.zst"
    compressed.write_bytes(b"not used: zstd is missing")
    for program in ("./check-solution", "./build/tests/sat/check-clauses"):
        # Missing input and missing executable must be distinguishable.
        failure([program, dump, str(missing) + ".zst"], str(missing) + ".zst", "open for reading", env=env)
        failure([program, dump, compressed], compressed, "start zstd", env=env)
    failure(["./sat/disprove-model", dump, model, compressed], compressed, "start zstd", env=env)

    # Errors in a snapshot are not misreported using a stale errno value.
    invalid = root / "broken.dump"
    invalid.write_bytes(b"broken")
    p = run("./sat/disprove-model", invalid, model, proof)
    assert p.returncode and str(invalid).encode() in p.stderr
    assert b"invalid, incomplete, or unreadable snapshot" in p.stderr and b"No such file" not in p.stderr

    # Reading a missing LRAT must not be conflated with a proof output failure.
    success("./sat/build-challenge", axioms, "sat/examples/unsat5.cnf", dump)
    failure(["./sat/prove-lrat", dump, "sat/examples/unsat5.lrat", absent_dir], absent_dir, "open for writing")
    # Ordinary streams continue to work with no zstd installation.
    p = run("./sat/prove-lrat", dump, "sat/examples/unsat5.lrat", proof, env=env)
    assert p.returncode == 0, p.stderr
    failure(["./build/tests/optimize-proof", dump, proof, absent_dir], absent_dir, "open for writing")
    assert success("./check-solution", dump, proof).stdout == b"challenge proven\n"

print(f"Passed {checks} file-error diagnostics, malformed input, and successful replay checks.")
