"""Cardinality challenges add only definitions and reuse saved library nodes."""
from pathlib import Path
import struct
import subprocess
import tempfile

BUILDER = './definitions/build-cardinal-challenge'

def run(*args, data=None):
    result = subprocess.run(list(map(str, args)), input=data, capture_output=True)
    assert result.returncode == 0, (args, result.stdout, result.stderr)
    return result

def kernel(data):
    assert data[:8] == b'MiMATH\0\4'
    last, count = struct.unpack_from('<QQ', data, 8)
    return last, [struct.unpack_from('<4Q', data, 24 + 32*i) for i in range(count)]

with tempfile.TemporaryDirectory(prefix='cardinal-definitions-') as directory:
    root = Path(directory)
    base = root/'finitary.umd'
    run('./build-axioms', '--fragment', 'finitary', base)
    original = base.read_bytes()
    last, axioms = kernel(original)
    choices = [line.split()[0] for line in run(BUILDER, '--list').stdout.decode().splitlines()]
    for name in choices:
        challenge = root/(name+'.umd')
        run(BUILDER, name, base, challenge)
        data = challenge.read_bytes()
        newlast, theorems = kernel(data)
        assert theorems[:len(axioms)] == axioms
        extra = theorems[len(axioms):]
        assert len(extra) == newlast-last
        for i, (out, f, x, y) in enumerate(extra, last+1):
            assert out == i and max(f, x, y) < out
        shown = run('./print-dump', '--math', '--no-numbers', '--no-omit-true', challenge)
        assert not shown.stderr, (name, shown.stderr)
        assert b'rawUniv' not in shown.stdout
        if name == 'natural-cardinal':
            assert shown.stdout.splitlines()[-1] == b'def (challenge X) = cardinal (toNat X)'
        if name == 'natural-cardinality':
            assert shown.stdout.splitlines()[-1] == b'def (challenge X) = ((card (toNat X)) = (toNat X))'
        if name == 'choice-enumeration-graph':
            assert b'def (functionGraph X (b0. Y b0)) = image X (b0. (b0, (Y b0)))' in shown.stdout
            assert b'def (choiceEnumerationGraph X Y) = functionGraph Y (b0. choiceEnumeration X b0)' in shown.stdout
        assert run(BUILDER, name, '-', '-', data=data).stdout == data
        assert run(BUILDER, name, '-', '-', data=original).stdout == data
    # Reuse the definitions after loading a different challenge; switching the
    # challenge role back must not reconstruct its terms or add theorem slots.
    first = root/'choice-enumeration-bijection.umd'
    combined = root/'combined.umd'
    run(BUILDER, 'cardinality-valid', first, combined)
    before = kernel(combined.read_bytes())
    switched = run(BUILDER, 'choice-enumeration-bijection', combined, '-').stdout
    assert kernel(switched) == before
    assert b'Usage:' in run(BUILDER, '--help').stdout
    print(f'{len(choices)} cardinality challenges: definitions only; saved definitions reused')
