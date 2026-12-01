"""Finite list definitions and independently checked laws, without universes."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--report', type=Path)
a = p.parse_args()
names = ['list-head-or-empty', 'list-head-or-cons', 'list-cyclic-index', 'list-nonempty-decomposition', 'list-concat-equality', 'list-cons-equality', 'list-cons-normalized', 'list-tail-cons', 'list-tail-empty', 'list-tail-normalized', 'list-rotate-by-zero', 'list-rotate-by-step', 'list-rotate-by-head', 'list-empty', 'to-list-identity', 'to-list-valid', 'to-list-idempotent',
         'list-length-natural', 'list-length-normalized', 'list-length-empty',
         'list-singleton-valid', 'list-singleton-length', 'list-singleton-value',
         'list-concat-valid', 'list-concat-length', 'list-concat-normalized',
         'list-concat-value', 'list-concat-left-value', 'list-concat-right-value',
         'list-concat-empty-left', 'list-concat-empty-right', 'list-concat-assoc',
         'list-cons-valid', 'list-snoc-valid', 'list-cons-length', 'list-snoc-length',
         'list-cons-head', 'list-cons-tail-value', 'list-snoc-last', 'list-singleton-image', 'list-snoc-image',
         'list-cons-injective', 'list-last-or-empty', 'list-last-or-cons', 'list-last-or-snoc', 'list-last-or-member', 'list-last-or-map', 'list-path-cons', 'list-cycle-path',
         'list-simple-path-closed-range', 'list-path-value-successor',
         'list-path-closed-range', 'list-simple-path-value-predecessor',
         'list-concat-path', 'list-concat-injective', 'list-concat-right-last', 'list-concat-ordered-right',
         'list-ordered-from-head', 'list-last-or-fallback',
         'list-length-valid', 'list-snoc-old-value', 'list-snoc-characterization',
         'finite-list-enumeration', 'finite-list-image', 'list-finite',
         'list-image-finite', 'list-cardinality', 'list-image-cardinality',
         'list-concat-image', 'bounded-induction', 'list-structural-induction', 'finite-predicate-chain',
         'finite-sequence-constant', 'list-index-induction', 'list-map-empty',
         'list-map-valid', 'list-map-length', 'list-map-value', 'list-map-image',
         'list-map-singleton', 'list-map-concat', 'list-map-cons']

names.insert(names.index('list-cyclic-index')+1, 'list-nonempty-valid')
names.insert(names.index('list-cons-normalized')+1,'list-cons-concat')
names.insert(names.index('list-cons-concat')+1,'list-tail-bounded-value')
position=names.index('list-tail-bounded-value')+1
names[position:position]=['list-graph-shape','list-graph-cons','list-prefix-graph-cons','list-tail-prefix-graph','list-prefix-count-cons','list-prefix-rank-cons','list-filter-count-cons']
names += ['natural-and-fold-zero', 'natural-and-fold-successor',
          'natural-and-fold-round', 'list-and-fold-round', 'list-and-fold-empty',
          'list-and-fold-cons', 'list-and-fold-concat']
names += ['natural-or-fold-zero', 'natural-or-fold-successor', 'natural-or-fold-singleton', 'natural-or-fold-head',
          'natural-or-fold-congruence',
          'natural-or-fold-round', 'list-or-fold-round', 'natural-or-fold-recursion',
          'finite-choice-or-fold-round', 'finite-choice-or-fold-recursion-round']
names += ['list-or-fold-empty', 'list-or-fold-raw-cons',
          'list-or-fold-raw-concat', 'list-or-fold-indexed']
names += ['natural-or-fold-upper-bound']
names += ['natural-and-fold-round-map']
names += ['natural-or-fold-scale','finite-or-fold-scale']
names += ['finite-or-fold-upper-bound']
names += ['finite-or-fold-image','finite-or-fold-union']
names += ['finite-or-fold-product']
names += ['finite-or-fold-singleton']
names[names.index('natural-and-fold-round')+1:names.index('natural-and-fold-round')+1] = ['natural-and-fold-head','natural-and-fold-congruence','natural-and-fold-split']
names.insert(names.index('list-and-fold-cons')+1,'list-and-fold-raw-cons')
position=names.index('list-and-fold-raw-cons')+1
names[position:position]=['list-and-fold-normalized','list-and-fold-raw-concat']

def run(*args, data=None):
    r = subprocess.run(list(map(str, args)), cwd=root, input=data, capture_output=True)
    assert r.returncode == 0, (args, r.stderr.decode())
    assert not r.stderr, (args, r.stderr.decode())
    return r.stdout

names += ['list-tail-length-bound','list-tail-length-shorter']
names += ['list-ordered-empty', 'list-ordered-members', 'list-ordered-same',
          'list-ordered-cons', 'list-ordered-last', 'list-last-at-index',
          'list-prefix-take', 'list-prefix-transitive', 'list-prefix-range',
          'list-prefix-injective', 'list-prefix-path', 'list-prefix-ordered',
          'list-prefix-cut', 'list-snoc-prefix', 'list-snoc-injective',
          'list-path-snoc', 'list-snoc-cons']
names += ['list-nonempty-snoc-decomposition', 'list-snoc-induction',
          'list-prefix-cons', 'list-map-prefix', 'list-map-snoc',
          'list-path-snoc-split', 'list-snoc-normalized',
          'list-first-matching-split', 'list-concat-path-split',
          'list-concat-injective-split', 'list-path-membership-outside',
          'list-path-membership-inside', 'list-cons-positive-in-tail',
          'list-concat-cons-shorter', 'list-map-normalized', 'list-map-collision-factor',
          'list-injective-range-count', 'list-concat-block-lengths']
# Detect stale test inventories before generating every proof, with the actual
# difference rather than a bare set-equality assertion at the end of the run.
subprocess.run(['make', '-j2', 'definitions/build-list-challenge'], cwd=root, check=True)
available = set(l.split()[0] for l in run('./definitions/build-list-challenge', '--list').decode().splitlines())
assert available == set(names), dict(untested=sorted(available-set(names)),
                                    unregistered=sorted(set(names)-available))

if a.report:
    report = a.report / 'report.json' if a.report.is_dir() else a.report
    r = json.loads(report.read_text())
else:
    with tempfile.TemporaryDirectory(prefix='lists-proofs-', dir=root/'build') as temp:
        report = Path(temp) / 'proofs/report.json'
        subprocess.run([sys.executable, 'tools/proof-dev.py', 'lists', *names,
                        '--fragment', 'finitary', '--mode', 'verify', '--profile',
                        '--output', str(report.parent)], cwd=root, check=True)
        r = json.loads(report.read_text())
assert r['status'] == 'passed' and r['family'] == 'lists'
assert [v['challenge'] for v in r['results']] == names
for v in r['results']:
    for mode in ('continuation', 'fresh', 'reuse'):
        assert v[mode]['independently_checked']
    assert v['reuse']['exported'] == 4

with tempfile.TemporaryDirectory(prefix='lists-test-', dir=root/'build') as temp:
    base = Path(temp)/'base.umd'
    run('./build-axioms', '--fragment', 'finitary', base)
    ax = [l for l in run('./print-dump', '--named', base).splitlines() if l.startswith(b'axiom ')]
    for name in names:
        challenge, repeat = Path(temp)/'challenge.umd', Path(temp)/'repeat.umd'
        run('./definitions/build-list-challenge', name, base, challenge)
        assert [l for l in run('./print-dump', '--named', challenge).splitlines() if l.startswith(b'axiom ')] == ax
        run('./definitions/build-list-challenge', name, challenge, repeat)
        assert challenge.read_bytes() == repeat.read_bytes()
        assert run('./definitions/build-list-challenge', name, '-', '-', data=base.read_bytes()) == challenge.read_bytes()
        text = run('./print-dump', '--math', challenge).decode()
        assert 'rawUniv' not in text and 'univ' not in text
        if name == 'list-concat-assoc':
            assert 'def (isList X) = ((function X) && (natural (domain X)))' in text
            assert 'def (toList X) = ite (isList X) (X, 0)' in text
            assert 'def (listLength X) = domain (toList X)' in text
            assert '(listConcat (listConcat X0 X1) Y)' in text
            assert '(listConcat X0 (listConcat X1 Y))' in text
        if name == 'list-singleton-value':
            assert 'def (list_singleton X) = singleton (0, X)' in text
            assert 'toCpx' not in text
print(f'Lists: {len(names)} definition-only challenges and fresh/continuation/reuse proofs; finitary axioms only')
