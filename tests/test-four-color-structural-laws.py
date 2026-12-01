"""Ordinary proofs without admissions; generic-law specializations in isolation."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'

def run(args, **kwargs):
    p = subprocess.run(list(map(str, args)), capture_output=True, timeout=60, **kwargs)
    assert p.returncode == 0, (p.stdout[-2000:], p.stderr[-2000:])
    return p.stdout

with tempfile.TemporaryDirectory(prefix='structural-laws-', dir=BASE) as tmp:
    d = Path(tmp)
    prefix = d / 'library'
    run([BASE / 'structure-certificate', '-', prefix, '--proved-laws-only'])
    assert not prefix.with_suffix('.assumptions').read_bytes()
    r = json.loads(prefix.with_suffix('.json').read_text())
    assert r['admissions'] == 0 and r['proved_schemas'] == 166, r
    assert r['schema_preparation'] <= r['generated'] and r['exported'] > 1000, r
    rows = dict(line.split('\t') for line in prefix.with_suffix('.proved-laws.tsv').read_text().splitlines()[1:])
    assert len(rows) == r['proved_schemas']
    for name in ('structure-soundness', 'eq-zero-successor', 'eq-successor-zero', 'eq-successors',
                 'eq-true-false', 'eq-false-true', 'lt-zero-successor',
                 'lt-successor-zero', 'lt-successors', 'add-successor', 'subtract-zero',
                 'subtract-from-zero', 'subtract-successors', 'length-concat', 'at-tail', 'at-concat-right', 'at-concat', 'at-empty', 'length-cons', 'list-count-empty', 'list-count-cons', 'list-count-concat', 'list-absent-concat-left', 'list-absent-concat-right', 'list-present-head', 'list-present-at', 'encoding-eq-pairs', 'encoding-eq-cons', 'encoding-eq-concat', 'encoding-list-equality',
                 'sorted-view-count', 'sorted-view-inter-left', 'sorted-view-inter-right', '4-step', 'sorted-view-step', 'bit-scan-step', 'sorted-summary-empty',
                 'intersection-empty-left', 'intersection-empty-right', 'intersection-same',
                 'intersection-singleton-left', 'intersection-singleton-right',
                 'intersection-cons-left', 'intersection-concat-left',
                 'projected-group-count', 'projected-edge-count', 'ordered-1-empty', 'ordered-2-empty',
                 'summary-leaf-natural', 'summary-leaf-identity',
                 'summary-order-0-strict', 'summary-order-1-strict',
                 'summary-model-0-valid', 'summary-model-1-valid',
                 'bit-order-irreflexive', 'bit-order-transitive', 'name-order-irreflexive', 'summary-order-2-strict', 'summary-model-2-valid', 'at-head',
                 'bit-less-empty', 'bit-less-right-empty', 'bit-less-cons', 'summary-fold-singleton', 'summary-fold-concat', 'sorted-summary-concat', 'ordered-1-concat', 'ordered-2-concat', 'numeric-range-singleton', 'numeric-range-concat', 'numeric-range-count-zero', 'numeric-range-count-full', 'numeric-sorted-summary', 'numeric-range-from-sorted', 'summary-query-count-zero', 'summary-query-count-one', 'summary-query-inter-zero', 'summary-query-inter-right', 'numeric-range-leaf-normalized', 'numeric-range-join-normalized', 'numeric-range-join-associative',
                 'sorted-summary-singleton', 'ordered-1-singleton', 'ordered-2-singleton'):
        assert name in rows and int(rows[name]) > 0, name
    assert b'challenge proven' in run([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')])
    shutil.copyfile(prefix.with_suffix('.umd'), d / 'challenge.umd')
    with prefix.with_suffix('.ump').open('rb') as proof:
        assert b'challenge proven' in run([BASE / 'independent-check'], stdin=proof, cwd=d)
    # Defining the target in the dump, or reserving the equation slots, must not
    # make the target available without replaying the derivations.
    empty = d / 'empty.ump'
    empty.write_bytes(b'')
    p = subprocess.run([ROOT / 'check-solution', prefix.with_suffix('.umd'), empty], capture_output=True)
    assert b'challenge proven' not in p.stdout
    print(f"Structural library: {r['proved_schemas']} schemas, zero experimental admissions; "
          f"{r['generated']:,} calls / {r['exported']:,} steps / "
          f"{prefix.with_suffix('.ump').stat().st_size:,} bytes; both checkers passed")

# Specialized interpreters share two arbitrary-algebra constructor laws. They
# must not need any list-, query-, graph- or coloring-specific admission.
with tempfile.TemporaryDirectory(prefix='bulk-laws-', dir=BASE) as tmp:
    d = Path(tmp)
    prefix = d / 'library'
    run([BASE / 'structure-certificate', '-', prefix, '--bulk-laws-only'])
    assumptions = [line.split()[0] for line in prefix.with_suffix('.assumptions').read_text().splitlines()]
    assert assumptions == [], assumptions
    r = json.loads(prefix.with_suffix('.json').read_text())
    assert (r['admissions'], r['proved_schemas'], r['conditional_schemas'], r['foundation_schemas']) == (0, 11, 0, 11), r
    rows = dict(line.split('\t') for line in prefix.with_suffix('.proved-laws.tsv').read_text().splitlines()[1:])
    assert set(rows) == {'bulk-readback', 'bulk-fold-fork', 'bulk-fold-leaf', 'bulk-leaf-2', 'bulk-fork-2', 'bulk-leaf-3', 'bulk-fork-3',
                         'bulk-leaf-5', 'bulk-fork-5', 'bulk-read-leaf', 'bulk-read-fork'}
    assert b'challenge proven' in run([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')])
    shutil.copyfile(prefix.with_suffix('.umd'), d / 'challenge.umd')
    with prefix.with_suffix('.ump').open('rb') as proof:
        assert b'challenge proven' in run([BASE / 'independent-check'], stdin=proof, cwd=d)
    print(f"Bulk specializations: both constructors, readback and all specializations proved; "
          f"{r['generated']:,} calls / {r['exported']:,} steps / "
          f"{prefix.with_suffix('.ump').stat().st_size:,} bytes; both checkers passed")

# Shape-preserving projection maps specialize the ordinary list library.
# Empty, cons, concat and all six adapters need no experimental assumptions.
with tempfile.TemporaryDirectory(prefix='map-laws-', dir=BASE) as tmp:
    d = Path(tmp)
    prefix = d / 'library'
    run([BASE / 'structure-certificate', '-', prefix, '--map-laws-only'])
    assumptions = [line.split()[0] for line in prefix.with_suffix('.assumptions').read_text().splitlines()]
    assert assumptions == [], assumptions
    r = json.loads(prefix.with_suffix('.json').read_text())
    assert (r['admissions'], r['proved_schemas'], r['conditional_schemas'], r['foundation_schemas']) == (0, 9, 0, 9), r
    rows = dict(line.split('\t') for line in prefix.with_suffix('.proved-laws.tsv').read_text().splitlines()[1:])
    assert set(rows) == {'list-map-empty', 'list-map-cons', 'list-map-concat', 'group-keys-empty', 'group-keys-cons',
                         'group-keys-concat', 'edge-keys-empty', 'edge-keys-cons', 'edge-keys-concat'}
    # These are fixed-size specializations, not element-wise evaluations.
    assert all(0 < int(calls) < 200 for name, calls in rows.items() if not name.startswith('list-map-')), rows
    assert b'challenge proven' in run([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')])
    shutil.copyfile(prefix.with_suffix('.umd'), d / 'challenge.umd')
    with prefix.with_suffix('.ump').open('rb') as proof:
        assert b'challenge proven' in run([BASE / 'independent-check'], stdin=proof, cwd=d)
    print(f"List-map specializations: nine equations, zero admissions; "
          f"{r['generated']:,} calls / {r['exported']:,} steps / "
          f"{prefix.with_suffix('.ump').stat().st_size:,} bytes; both checkers passed")

# Adjacent-summary construction needs no strict-order premise. Singleton and
# empty and concatenation are ordinary proofs. Associativity is
# proved from Boolean algebra, not assumed and not needed in graph replay yet.
with tempfile.TemporaryDirectory(prefix='summary-laws-', dir=BASE) as tmp:
    d = Path(tmp)
    prefix = d / 'library'
    run([BASE / 'structure-certificate', '-', prefix, '--summary-laws-only'])
    assumptions = [line.split()[0] for line in prefix.with_suffix('.assumptions').read_text().splitlines()]
    assert assumptions == [], assumptions
    r = json.loads(prefix.with_suffix('.json').read_text())
    assert (r['admissions'], r['proved_schemas'], r['conditional_schemas'], r['foundation_schemas']) == (0, 16, 0, 16), r
    rows = dict(line.split('\t') for line in prefix.with_suffix('.proved-laws.tsv').read_text().splitlines()[1:])
    expected = {'summary-join-associative', 'summary-fold-empty', 'summary-fold-singleton', 'summary-fold-prefix', 'summary-fold-endpoints', 'summary-fold-suffix', 'summary-fold-concat'} | {
        kind + '-' + shape for kind in ('sorted-summary', 'ordered-1', 'ordered-2')
        for shape in ('empty', 'singleton', 'concat')}
    assert set(rows) == expected, rows
    assert 0 < int(rows['summary-join-associative']) < 1000, rows
    assert b'challenge proven' in run([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')])
    shutil.copyfile(prefix.with_suffix('.umd'), d / 'challenge.umd')
    with prefix.with_suffix('.ump').open('rb') as proof:
        assert b'challenge proven' in run([BASE / 'independent-check'], stdin=proof, cwd=d)
    print(f"Summary specializations: three key orders, zero admissions; "
          f"{r['generated']:,} calls / {r['exported']:,} steps / "
          f"{prefix.with_suffix('.ump').stat().st_size:,} bytes; both checkers passed")

# Query semantics require evidence for the model as well as a generic law.
# No query-specific, graph-specific or list-specific theorem is assumed.
with tempfile.TemporaryDirectory(prefix='query-laws-', dir=BASE) as tmp:
    d = Path(tmp)
    prefix = d / 'library'
    run([BASE / 'structure-certificate', '-', prefix, '--query-laws-only'])
    assumptions = [line.split()[0] for line in prefix.with_suffix('.assumptions').read_text().splitlines()]
    assert assumptions == [], assumptions
    r = json.loads(prefix.with_suffix('.json').read_text())
    assert (r['admissions'], r['proved_schemas'], r['conditional_schemas'], r['foundation_schemas']) == (0, 29, 0, 29), r
    rows = dict(line.split('\t') for line in prefix.with_suffix('.proved-laws.tsv').read_text().splitlines()[1:])
    assert set(rows) == {f'ordered-{k}-{op}' for k in range(3)
                         for op in ('count-zero', 'count-one', 'inter-zero', 'inter-right')} | {
                             f'summary-model-{k}-valid' for k in range(3)} | {
                             'summary-query-count-zero', 'summary-query-count-one', 'summary-query-inter-zero', 'summary-query-inter-right', 'numeric-sorted-summary', 'numeric-sorted-count-at', 'summary-leaf-natural', 'summary-leaf-identity',
                             'summary-order-0-strict', 'summary-order-1-strict',
                             'summary-order-2-strict', 'bit-order-irreflexive', 'bit-order-transitive', 'name-order-irreflexive'}, rows
    assert all(0 < int(rows[f'ordered-{k}-{op}']) < 400 for k in range(3)
               for op in ('count-one', 'inter-zero', 'inter-right')), rows
    assert b'challenge proven' in run([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')])
    shutil.copyfile(prefix.with_suffix('.umd'), d / 'challenge.umd')
    with prefix.with_suffix('.ump').open('rb') as proof:
        assert b'challenge proven' in run([BASE / 'independent-check'], stdin=proof, cwd=d)
    print(f'Summary queries: twenty-nine ordinary interfaces; no experimental admissions; '
          f"{r['generated']:,} calls / {r['exported']:,} steps / "
          f"{prefix.with_suffix('.ump').stat().st_size:,} bytes; both checkers passed")

# Reindexing the right operand needs only count preservation, not a second
# permutation/intersection assumption. Starting separately catches accidental
# dependence on preparation from the other structural interfaces.
with tempfile.TemporaryDirectory(prefix='reindex-laws-', dir=BASE) as tmp:
    d = Path(tmp)
    prefix = d / 'library'
    run([BASE / 'structure-certificate', '-', prefix, '--reindex-laws-only'])
    assumptions = [line.split()[0] for line in prefix.with_suffix('.assumptions').read_text().splitlines()]
    assert assumptions == [], assumptions
    r = json.loads(prefix.with_suffix('.json').read_text())
    assert (r['admissions'], r['proved_schemas'], r['conditional_schemas'], r['foundation_schemas']) == (0, 3, 0, 3), r
    rows = dict(line.split('\t') for line in prefix.with_suffix('.proved-laws.tsv').read_text().splitlines()[1:])
    assert set(rows) == {'sorted-view-count', 'sorted-view-inter-left', 'sorted-view-inter-right'}, rows
    assert b'challenge proven' in run([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')])
    shutil.copyfile(prefix.with_suffix('.umd'), d / 'challenge.umd')
    with prefix.with_suffix('.ump').open('rb') as proof:
        assert b'challenge proven' in run([BASE / 'independent-check'], stdin=proof, cwd=d)
    print(f"Reindexing: right intersection derived from count preservation alone; "
          f"{r['generated']:,} calls / {r['exported']:,} steps / "
          f"{prefix.with_suffix('.ump').stat().st_size:,} bytes; both checkers passed")
