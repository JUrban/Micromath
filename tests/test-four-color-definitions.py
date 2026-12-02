"""Definition-only four-color boundary; no coloring theorem is claimed proved."""
from pathlib import Path
import subprocess
import tempfile

builder = './definitions/four-color/build-challenge'


def run(*args, data=None):
    p = subprocess.run(list(map(str, args)), input=data, capture_output=True)
    assert p.returncode == 0, (args, p.stderr)
    assert not p.stderr, (args, p.stderr)
    return p.stdout


def axioms(path):
    return [s for s in run('./print-dump', '--named', path).splitlines()
            if s.startswith(b'axiom ')]


assert b'Usage:' in run(builder, '-h')
assert b'Usage:' in run(builder, '--help')
names = [line.split()[0] for line in run(builder, '--list').decode().splitlines()]
assert names == ['four-color']
with tempfile.TemporaryDirectory(prefix='four-color-', dir='build') as d:
    d = Path(d)
    finite, base = d/'finite.umd', d/'base.umd'
    run('./build-axioms', '--fragment', 'finitary', finite)
    run('./build-axioms', '--universes', '1', base)
    core = d/'core.umd'
    run('./build/tests/test-graph-definitions', finite, core)
    assert axioms(core) == axioms(finite)
    core_text = run('./print-dump', '--math', core).decode()
    assert 'complexes' not in core_text and 'reals' not in core_text
    assert 'fourColors' not in core_text
    assert 'def (finiteGraph X) = ((simpleGraph X) && (finite X0))' in core_text
    assert 'def (simpleGraph X) = allImpl (b0. b0 ∈ X1) (b0. graphEdgeOn b0 X0)' in core_text
    assert 'def (graphEdgeOn X Y) = existsAnd (b0. (b0_0 ∈ Y) && (b0_1 ∈ Y)) (b0. (not (b0_0 = b0_1)) && (X = (upair b0_0 b0_1)))' in core_text
    assert '((domain Y) = X0)' in core_text
    assert '((funImage Y) ⊆ (succ (succ 2)))' in core_text
    assert '(allImpl (b0. (upair b0_0 b0_1) ∈ X1) (b0. not ((graphApply Y b0_0) = (graphApply Y b0_1))))' in core_text
    assert '((domain Y1) = X0)' in core_text
    assert '((funImage Y1) ⊆ Y0)' in core_text
    assert '(allImpl (b0. (upair b0_0 b0_1) ∈ X1) (b0. not ((graphApply Y1 b0_0) = (graphApply Y1 b0_1))))' in core_text
    assert 'def (chromaticNumber X) = membershipMinimum (b0. (ordinal b0) && (exists (b1. graphColoring X (b0, b1))))' in core_text
    for name in names:
        dest, repeat = d/(name+'.umd'), d/'repeat.umd'
        run(builder, name, base, dest)
        assert axioms(dest) == axioms(base)
        run(builder, name, dest, repeat)
        assert dest.read_bytes() == repeat.read_bytes()
        assert run(builder, name, '-', '-', data=base.read_bytes()) == dest.read_bytes()
        text = run('./print-dump', '--math', dest).decode()
        # Actual plane embedding, not a combinatorial certificate assumed planar.
        assert '((injectiveFun Y0) && (((domain Y0) = X0) && ((funImage Y0) ⊆ complexes)))' in text
        assert '((function Y1) && ((domain Y1) = X1))' in text
        assert '(arcC (Y1 @ b0))' in text
        assert '(upair ((Y1 @ b0) @ 0) ((Y1 @ b0) @ 1)) = (funImage (graphRestrict Y0 b0))' in text
        # Isolated vertices cannot be swallowed by an edge; only shared endpoints
        # can be common to two different edge traces. These conditions are distinct.
        assert '((Y0 @ b0_1) ∈ (curveImage (Y1 @ b0_0))) => (b0_1 ∈ b0_0)' in text
        assert '((b0_0 ∈ X1) && (b0_1 ∈ X1)) && (not (b0_0 = b0_1))' in text
        assert '((curveImage (Y1 @ b0_0)) ∩ (curveImage (Y1 @ b0_1))) ⊆ (funImage (graphRestrict Y0 (b0_0 ∩ b0_1)))' in text
        assert text.splitlines()[-1] == 'def (challenge X) = ((finitePlanarGraphC X) => ((chromaticNumber X) ≤ⁱ 4))'
        assert 'def (cpxMaxDist X Y)' in text and 'cpxDistance' not in text
        assert 'fourColors' not in text and 'fourColoring' not in text
        for operator in ['*ⁱ', '+𐞥', '≤ʳ', '-ᶜ']:
            assert f' {operator} ' in text, operator
        assert 'def (realMax X Y)' in text
        assert 'def (ratMin X Y)' in text
        for domain in 'ⁱ𐞥ʳᶜ':
            assert f' min{domain} ' not in text and f' max{domain} ' not in text
        bad = subprocess.run([builder, name, str(finite), str(repeat)], capture_output=True)
        assert bad.returncode and b'universe' in bad.stderr
    all_dump = d/'all.umd'
    run(builder, '--all', base, all_dump)
    run(builder, 'four-color', all_dump, d/'selected.umd')
    assert axioms(all_dump) == axioms(base)
print('Four-color definitions: finitary graph core, plane embedding, exact targets, no new axioms, reuse, streams and universe guard passed')
