"""Replay the completed rational lemmas with the standalone checker."""
from pathlib import Path
import subprocess
import tempfile

NAMES = (
    'kuratowski-injective',
    'kuratowski-unpair',
    'kuratowski-not-natural',
    'kuratowski-not-integer',
    'rat-pair-unpair',
    'rat-pair-injective',
    'rat-pair-valid',
    'rat-pair-one',
    'rat-pair-components',
    'rat-pair-roundtrip',
    'rat-equivalent-reflexive',
    'rat-equivalent-symmetric',
    'rat-equivalent-transitive',
    'rat-least-denominator-positive',
    'to-rat-identity',
    'to-rat-outside',
    'build-rat-invalid-denominator',
)

def run(*argv):
    result = subprocess.run(argv, capture_output=True, text=True)
    assert result.returncode == 0, (argv, result.stdout, result.stderr)
    return result

with tempfile.TemporaryDirectory(prefix='rational-proofs-') as directory:
    root = Path(directory)
    base = root / 'finitary.umd'
    run('./build-axioms', '--fragment', 'finitary', str(base))
    for name in NAMES:
        challenge = root / f'{name}.umd'
        proof = root / f'{name}.ump'
        run('./definitions/build-rational-challenge', name, str(base), str(challenge))
        generated = run('./prover/prove-rationals', str(challenge), str(proof))
        checked = run('./check-solution', str(challenge), str(proof))
        assert checked.stdout.strip() == 'challenge proven', (name, checked.stdout)
        print(name, generated.stderr.splitlines()[0])
