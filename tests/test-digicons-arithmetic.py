"""Canonical digiCons arithmetic: endpoints, carries, comparison and saved reuse."""
from pathlib import Path
import random
import re
import subprocess
import tempfile

TOOL = './build/tests/test-numeral-add'


def run(*args):
    p = subprocess.run(list(map(str, args)), capture_output=True, text=True)
    assert p.returncode == 0, (args, p.stdout, p.stderr)
    return p


with tempfile.TemporaryDirectory(prefix='digicons-') as directory:
    root = Path(directory)
    base, cases, challenge, proof, saved = [root / n for n in
        ('base.umd', 'cases.txt', 'challenge.umd', 'proof.ump', 'saved.umd')]
    run('./build-axioms', '--fragment', 'finitary', base)
    rng = random.Random(763)
    pairs = [(a, b) for a in range(16) for b in range(16)]
    for k in (4, 8, 16, 31, 32, 63, 64, 127, 128, 256):
        pairs += [(2**k-1, 1), (2**k-1, 2**k-1), (2**k, 2),
                  (2**k, 0), (0, 2**k), (2**k, 2**(k//2))]
        pairs += [(rng.getrandbits(k), rng.getrandbits(k)) for _ in range(2)]
    for multiply in (False, True):
        options = ['--mul'] if multiply else ['--compare']
        cases.write_text(''.join(f'{a} {b} {a*b if multiply else a+b}\n' for a, b in pairs))
        run(TOOL, 'build', base, cases, challenge, *options)
        fresh = run(TOOL, 'prove', challenge, cases, proof, *options, '--save', saved)
        assert run('./check-solution', challenge, proof).stdout == 'challenge proven\n'
        reused = run(TOOL, 'prove', saved, cases, proof, *options)
        assert run('./check-solution', saved, proof).stdout == 'challenge proven\n'
        key = 'product_builds' if multiply else 'small_builds'
        assert re.search(rf'\b{key}=0\b', reused.stderr), reused.stderr
        print(('multiplication' if multiply else 'addition/comparison') + ': fresh and saved replay checked')
print('digiCons arithmetic passed.')
