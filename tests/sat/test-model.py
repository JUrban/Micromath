"""SAT assignments become independently checked concrete counterexamples."""
from itertools import product
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def run(*args, ok=True, **kwargs):
    p = subprocess.run(list(map(str, args)), capture_output=True, **kwargs)
    assert (p.returncode == 0) == ok, (args, p.stdout, p.stderr)
    return p


with tempfile.TemporaryDirectory(prefix="sat-model-") as directory:
    root = Path(directory)
    axioms, cnf, dump, model, proof = [root / name for name in
        ("axioms.dump", "input.cnf", "challenge.dump", "model.txt", "solution.proof")]
    run("./build-axioms", "--boolean", axioms)
    checks = 0

    def setup(n, clauses):
        cnf.write_text(f"p cnf {n} {len(clauses)}\n" + "".join(
            " ".join(map(str, c + [0])) + "\n" for c in clauses))
        run("./sat/build-challenge", axioms, cnf, dump)
        cnf.unlink()  # Translation must work without DIMACS.

    def translate(text, raw=False, output=proof):
        global checks
        model.write_text(text)
        result = run("./sat/disprove-model", dump, model, output, *(["--raw"] if raw else []))
        assert run("./check-solution", dump, output).stdout == b"challenge disproven\n"
        checks += 1
        return result.stderr.decode()

    # Unique satisfying assignments detect incorrect leaf ordering, root-only
    # variables, either projection, and unbalanced variable-tree boundaries.
    for n in range(6):
        for signs in product((-1, 1), repeat=n):
            literals = [s * (i + 1) for i, s in enumerate(signs)]
            clauses = [[v] for v in literals]
            if n > 1:
                # Exercise every OR truth-table entry in intermediate nodes.
                clauses += [[1, 2, -1, -2], [1, 1, -1], [1, 1, -1]]
            setup(n, clauses)
            text = "SAT\n" + " ".join(map(str, literals + [0])) + "\n"
            for raw in (False, True):
                translate(text, raw)

    for n in (7, 17, 129, 4097):
        literals = [i if i % 3 else -i for i in range(1, n + 1)]
        setup(n, [[v] for v in literals])
        text = "c solver output\ns SATISFIABLE\n" + "".join(
            "v " + " ".join(map(str, literals[i:i+8])) + "\n" for i in range(0, n, 8)) + "v 0\n"
        stats = translate(text)
        steps = int(re.search(r"assignment/evaluation (\d+)", stats)[1])
        assert steps < 20 * n + 100, stats
        print(f"Model {n}: {proof.stat().st_size} bytes; {stats.strip()}")

    setup(3, [[-1], [-2], [3]])
    translate("3 0\n")  # Partial model: omitted variables are false.
    translate("SAT\n3 3 -1 -2 0\nc trailing comment\n")
    model_text = "s SATISFIABLE\nv -1 -2\nv 3 0\n"
    translate(model_text)
    if shutil.which("zstd"):
        compressed = root / "solution.proof.zst"
        translate(model_text, output=compressed)
        assert run("zstd", "-dc", compressed).stdout == proof.read_bytes()
    streamed = run("./sat/disprove-model", dump, "-", "-", input=model_text.encode())
    assert streamed.stdout == proof.read_bytes()
    assert run("./check-solution", dump, "-", input=streamed.stdout).stdout == b"challenge disproven\n"
    proof.write_bytes(streamed.stdout[:-1])
    assert run("./check-solution", dump, proof, ok=False).stdout == b"invalid solution\n"

    rejected = 0
    def reject(text):
        global rejected
        model.write_text(text)
        proof.write_bytes(b"do not overwrite on invalid input")
        run("./sat/disprove-model", dump, model, proof, ok=False)
        assert proof.read_bytes() == b"do not overwrite on invalid input"
        rejected += 1

    for text in ("", "SAT\n", "3", "0", "1 2 3 0", "3 -3 0", "4 0", "-4 0",
                 "s UNSATISFIABLE\n0", "UNSAT\n", "s UNKNOWN\n0", "v garbage 0",
                 "3 0 1", "3 0 0", "3 0 v", "3 SAT 0", "SAT SAT 3 0",
                 "s SATISFIABLE\nv 99999999999999999999999 0", "3\x00 0"):
        reject(text)
    setup(0, [[]])
    reject("0")
    for n in (0, 1, 2, 3, 5):
        setup(n, [])  # Metadata preserves even unused root-only variables.
        translate("0")
        translate(" ".join(map(str, list(range(1, n + 1)) + [0])))

    print(f"Passed {checks} independent SAT disproof replays; rejected {rejected} invalid inputs.")
