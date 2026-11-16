#!/usr/bin/env python3
"""Check the replay API's option ownership and failed-open cleanup."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent


def run(*args):
    result = subprocess.run(list(map(str, args)), cwd=ROOT, capture_output=True,
                            text=True, timeout=60)
    assert result.returncode == 0, (args, result.stdout, result.stderr)


with tempfile.TemporaryDirectory(prefix='micromath-replay-options-') as directory:
    d = Path(directory)
    run('./build-axioms', '--fragment', 'quantifiers', d/'axioms.umd')
    run('./tptp/build-challenge', d/'axioms.umd',
        'tptp/examples/local/avatar-nonground.p', d/'challenge.umd')
    for mode in range(5):
        for raw in range(2):
            proof = d/f'{mode}-{raw}.ump'
            run('./build/tests/test-replay-options', d/'challenge.umd',
                'tptp/examples/ir/avatar-nonground.mir', proof, mode, raw)
            run('./check-solution', d/'challenge.umd', proof)
print('Replay API: all five modes checked raw/optimized; options preserved; failed opens cleaned up')
