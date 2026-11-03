"""Generate all clause absorptions, replay independently, and reject missing goals."""
from pathlib import Path
import re
import struct
import subprocess
import tempfile


def run(*args):
    return subprocess.run(args, capture_output=True, check=True)


def number(n):
    out = bytearray()
    while n >= 128:
        out.append((n & 127) | 128)
        n >>= 7
    out.append(n)
    return out


with tempfile.TemporaryDirectory(prefix='sat-clause-proofs-') as directory:
    root = Path(directory)
    axioms, cnf, dump, proof = [root / name for name in ('axioms.dump', 'input.cnf', 'challenge.dump', 'clauses.proof')]
    run('./build-axioms', '--boolean', str(axioms))
    checks = 0
    costs = {}

    def check(nvars, clauses):
        global checks
        cnf.write_text(f'p cnf {nvars} {len(clauses)}\n' + ''.join(
            ' '.join(map(str, c + [0])) + '\n' for c in clauses))
        run('./sat/build-challenge', str(axioms), str(cnf), str(dump))
        before = dump.read_bytes()
        generated = run('./build/tests/sat/prove-clauses', str(dump), str(proof))
        checked = run('./build/tests/sat/check-clauses', str(dump), str(proof))
        assert checked.stdout == f'All {len(clauses)} clause absorptions proven\n'.encode()
        assert not generated.stdout and not checked.stderr and dump.read_bytes() == before
        steps = int(re.search(rb'(\d+) exported steps', generated.stderr)[1])
        valid = proof.read_bytes()
        if clauses:
            # A valid kernel reflexivity proof is insufficient to establish
            # the batch; the checker must inspect all requested equalities.
            last, slots = struct.unpack_from('<2Q', before, 8)
            irrelevant = b'MLPROOF\1\5' + number(last) + number(slots + 100) + b'\0'
            for invalid in (valid[:-1], valid + b'extra', b'MLPROOF\1\xff\0', irrelevant):
                proof.write_bytes(invalid)
                failed = subprocess.run(['./build/tests/sat/check-clauses', str(dump), str(proof)], capture_output=True)
                assert failed.returncode and not failed.stdout and failed.stderr
            proof.write_bytes(valid)
        checks += 1
        library, instances = map(int, re.search(
            rb'library (\d+) kernel steps, clause instances (\d+) kernel steps', generated.stderr).groups())
        assert library + instances == steps  # This benchmark exports the raw trace.
        return steps, len(valid), library, instances

    check(0, [])
    check(0, [[]])
    check(0, [[], []])
    check(1, [[1]])
    check(1, [[-1]])
    check(1, [[1], [-1], [1], [], []])
    check(4, [[1, 2], [-1, 3], [-2, 3], [-3], [4, -4]])
    for n in (2, 3, 4, 7, 8, 9, 17, 64, 128, 256, 1024):
        costs[n] = check(4, [[1, -2, 3] if i % 3 else [-4] for i in range(n)])
    assert costs[128][0] < 2 * costs[64][0]
    assert costs[256][0] < 2 * costs[128][0]
    # Each new conjunction contributes one shared 13-call instantiation for
    # both children. Its generic library is independent of the CNF size.
    for n in (128, 256):
        assert costs[n][2] == costs[n//2][2]
        assert costs[n][3] - costs[n//2][3] == 13 * (n//2)
    # Same conjunction shape, radically different leaf bodies: the proof
    # works on named clauses without walking their literal trees.
    narrow = check(4, [[1] for _ in range(9)])
    wide = check(4, [[1, -2, 3, -4] * 256 for _ in range(9)])
    assert narrow[0] == wide[0]
    # The loader rejects broken clause names and a different CNF structure.
    original = dump.read_bytes()
    for old, new in ((b'cl1', b'cl0'), (b'cl1', b'cl2'), (b'cnf', b'bad')):
        dump.write_bytes(original.replace(old, new, 1))
        bad = subprocess.run(['./build/tests/sat/check-clauses', str(dump), str(proof)], capture_output=True)
        assert bad.returncode and not bad.stdout
    dump.write_bytes(original)

print(f'Passed {checks} independent clause-proof batches, malformed/missing-goal rejection, '
      'literal-width independence and linear proof growth.')
for n in (64, 128, 256, 1024):
    print(f'  {n} clauses: library {costs[n][2]}, instances {costs[n][3]} kernel steps; '
          f'{costs[n][0]} exported steps, {costs[n][1]} bytes (complete batch).')
