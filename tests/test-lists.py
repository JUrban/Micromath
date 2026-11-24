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
names = ['list-nonempty-decomposition', 'list-concat-equality', 'list-cons-equality', 'list-cons-normalized', 'list-tail-cons', 'list-tail-empty', 'list-tail-normalized', 'list-empty', 'to-list-identity', 'to-list-valid', 'to-list-idempotent',
         'list-length-natural', 'list-length-normalized', 'list-length-empty',
         'list-singleton-valid', 'list-singleton-length', 'list-singleton-value',
         'list-concat-valid', 'list-concat-length', 'list-concat-normalized',
         'list-concat-value', 'list-concat-left-value', 'list-concat-right-value',
         'list-concat-empty-left', 'list-concat-empty-right', 'list-concat-assoc',
         'list-cons-valid', 'list-snoc-valid', 'list-cons-length', 'list-snoc-length',
         'list-cons-head', 'list-cons-tail-value', 'list-snoc-last', 'list-singleton-image', 'list-snoc-image',
         'list-length-valid', 'list-snoc-old-value', 'list-snoc-characterization',
         'finite-list-enumeration', 'finite-list-image', 'list-finite',
         'list-image-finite', 'list-cardinality', 'list-image-cardinality',
         'list-concat-image', 'bounded-induction', 'finite-predicate-chain',
         'finite-sequence-constant', 'list-index-induction', 'list-map-empty',
         'list-map-valid', 'list-map-length', 'list-map-value',
         'list-map-singleton', 'list-map-concat', 'list-map-cons']

def run(*args, data=None):
    r = subprocess.run(list(map(str, args)), cwd=root, input=data, capture_output=True)
    assert r.returncode == 0, (args, r.stderr.decode())
    assert not r.stderr, (args, r.stderr.decode())
    return r.stdout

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
    available = run('./definitions/build-list-challenge', '--list').decode()
    assert set(l.split()[0] for l in available.splitlines()) == set(names)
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
