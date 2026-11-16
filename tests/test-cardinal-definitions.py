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
        parity_statements = {
            'cycle-changes-parity': 'def (challenge X Y) = ((natural X) => ((setParity (cycleChanges X Y)) = false))',
            'cycle-changes-membership': 'def (challenge X Y) = ((Y ∈ (cycleChanges X0 X1)) = ((Y ∈ (sequenceChanges X0 X1)) || ((Y = X0) && ((roundBool (graphApply X1 false)) ^^ (roundBool (graphApply X1 X0))))))',
            'sequence-changes-closed': 'def (challenge X Y) = (((natural X) && ((roundBool (graphApply Y false)) = (roundBool (graphApply Y X)))) => ((setParity (sequenceChanges X Y)) = false))',
            'sequence-changes-parity': 'def (challenge X Y) = ((natural X) => ((setParity (sequenceChanges X Y)) = ((roundBool (graphApply Y false)) ^^ (roundBool (graphApply Y X)))))',
            'sequence-changes-bounds': 'def (challenge X Y) = ((natural X) => ((finite (sequenceChanges X Y)) && (not (X ∈ (sequenceChanges X Y)))))',
            'sequence-changes-zero': 'def (challenge X) = ((sequenceChanges false X) = false)',
            'sequence-changes-step': 'def (challenge X Y) = ((natural X) => ((sequenceChanges (succ X) Y) = (ite ((roundBool (graphApply Y X)) ^^ (roundBool (graphApply Y (natSucc X)))) (((sequenceChanges X Y) ∪ (singleton X)), (sequenceChanges X Y)))))',
            'sequence-changes-membership': 'def (challenge X Y) = ((Y ∈ (sequenceChanges X0 X1)) = ((Y ∈ (toNat X0)) && ((roundBool (graphApply X1 Y)) ^^ (roundBool (graphApply X1 (natSucc Y))))))',
            'finite-parity-conditional-insert': 'def (challenge X Y) = (((finite X0) && (not (X1 ∈ X0))) => ((setParity (ite Y ((X0 ∪ (singleton X1)), X0))) = ((setParity X0) ^^ (roundBool Y))))',
            'set-parity-distinct-pair': 'def (challenge X Y) = ((not (X = Y)) => ((setParity (upair X Y)) = false))',
            'set-parity-singleton': 'def (challenge X) = ((setParity (singleton X)) = true)',
            'set-parity-empty': 'def (challenge X) = ((setParity false) = false)',
            'set-parity-rounded': 'def (challenge X) = ((roundBool (setParity X)) = (setParity X))',
            'set-parity-invariant': 'def (challenge X Y) = ((equipotent X Y) => ((setParity X) = (setParity Y)))',
            'finite-parity-disjoint-union': 'def (challenge X Y) = (((finite X) && ((finite Y) && (disjoint X Y))) => ((setParity (X ∪ Y)) = ((setParity X) ^^ (setParity Y))))',
            'symmetric-difference-membership': 'def (challenge X Y) = ((Y ∈ (X0 △ X1)) = ((Y ∈ X0) ^^ (Y ∈ X1)))',
            'finite-parity-symmetric-difference': 'def (challenge X Y) = (((finite X) && (finite Y)) => ((finite (X △ Y)) && ((setParity (X △ Y)) = ((setParity X) ^^ (setParity Y)))))',
            'finite-parity-equality': 'def (challenge X Y) = (((finite X) && (finite Y)) => (((setParity X) = (setParity Y)) = (not (setParity (X △ Y)))))',
            'finite-parity-insert': 'def (challenge X Y) = (((finite X) && (not (Y ∈ X))) => ((setParity (X ∪ (singleton Y))) = (not (setParity X))))',
        }
        if name in parity_statements:
            assert shown.stdout.decode().splitlines()[-1] == parity_statements[name]
        if name == 'finite-upair':
            assert shown.stdout.splitlines()[-1] == b'def (challenge X Y) = finite (upair X Y)'
        if name == 'finite-proper-subset-cardinality':
            assert shown.stdout.decode().splitlines()[-1] == 'def (challenge X Y) = (((finite Y) && ((X ⊆ Y) && (not (X = Y)))) => ((card X) ∈ (card Y)))'
        if name == 'natural-cardinal':
            assert shown.stdout.splitlines()[-1] == b'def (challenge X) = cardinal (toNat X)'
        if name == 'natural-cardinality':
            assert shown.stdout.splitlines()[-1] == b'def (challenge X) = ((card (toNat X)) = (toNat X))'
        if name == 'finite-union-closure':
            assert shown.stdout.splitlines()[-1] == (
                'def (challenge X (b0. Y b0)) = (((finite X) && ((roundBool (Y false)) && ((allImpl (b0. (roundBool (Y b0_0)) && (roundBool (Y b0_1))) (b0. roundBool (Y (b0_0 ∪ b0_1)))) && (allImpl (b0. b0 ∈ X) (b0. Y b0))))) => (roundBool (Y (bigunion X))))'.encode())
        if name == 'finite-image-section':
            assert shown.stdout.splitlines()[-1] == (
                b'def (challenge X (b0. Y b0)) = (((finite X0) && (X0 \xe2\x8a\x86 (image X1 (b0. Y b0)))) => '
                b'(existsAnd (b0. finite b0) (b0. (b0 \xe2\x8a\x86 X1) && ((image b0 (b1. Y b1)) = X0))))')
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
