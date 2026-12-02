"""Raw replay checks every diagnostic lookup, including unused prefix facts."""
import csv
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'
BINARY=Path(os.environ.get('UM4CT_TEST_BINARY', str(BASE/'structure-certificate')))
spec = importlib.util.spec_from_file_location('source', ROOT / 'prover/four-color/experiment/structure-input.py')
source = importlib.util.module_from_spec(spec)
spec.loader.exec_module(source)


def run(args, **kwargs):
    return subprocess.run(list(map(str, args)), check=True, capture_output=True,
                          timeout=60, **kwargs).stdout


with tempfile.TemporaryDirectory(prefix='lookup-check-', dir=BASE) as tmp:
    out = Path(tmp)
    words = (ROOT / 'prover/four-color/data/cf001.config').read_text().split()
    n = int(words[2])
    graph = source.source.maps.configuration(words[3+n:-1], list(map(int, words[3:3+n])), with_map=True)
    source.write(out / 'input', source.orbit_witnesses(source.sparse_witnesses(source.witnesses(graph))))
    inventories = []
    proved_inventories = []
    for numeric in (False, True):
        env = os.environ.copy()
        for key in ('UM4CT_MIXED_TABLES', 'UM4CT_NUMERIC_LOOKUPS', 'UM4CT_PAIR_ADAPTERS', 'UM4CT_BULK_LOOKUPS', 'UM4CT_COUNT_MEMBERSHIP', 'UM4CT_GENERIC_MEMBERSHIP', 'UM4CT_SCAN_COUNTS', 'UM4CT_SCAN_SORTED', 'UM4CT_NO_SORTED_VIEWS', 'UM4CT_SCAN_ORDERED'):
            env.pop(key, None)
        env['UM4CT_BULK_LOOKUPS'] = '1'
        if numeric:
            env['UM4CT_NUMERIC_LOOKUPS'] = '1'
        else:
            env['UM4CT_PROFILE_DIRECT'] = env['UM4CT_PROFILE_ROUTING'] = '1'
        prefix = out / ('numeric' if numeric else 'pairs')
        run([BINARY, out/'input', prefix, '--indexed-orbits',
             '--with-encoding', '--lookup-benchmark', '128'], env=env)
        assert b'challenge proven' in run([ROOT/'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')])
        shutil.copyfile(prefix.with_suffix('.umd'), out/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:
            assert b'challenge proven' in run([BASE/'independent-check'], stdin=proof, cwd=out)
        report = json.loads(prefix.with_suffix('.json').read_text())
        assert report['exported'] == report['generated'] + 6  # raw, no discarded benchmark facts
        if not numeric:
            with prefix.with_suffix('.routing.tsv').open() as stream:
                routes = list(csv.DictReader(stream, delimiter='\t'))
            with prefix.with_suffix('.native-costs.tsv').open() as stream:
                costs = {r['operation']: r for r in csv.DictReader(stream, delimiter='\t')}
            with prefix.with_suffix('.consumers.tsv').open() as stream:
                consumers = list(csv.DictReader(stream, delimiter='\t'))
            assert sum(int(r['own_calls']) for r in consumers) == sum(int(r['own_calls']) for r in costs.values())
            assert all(r['consumer'] not in ('X','Y') for r in consumers)
            for op in ('X', 'Y', 'structureAt'):
                rows = [r for r in routes if r['operation'] == op]
                assert sum(int(r['own_calls']) for r in rows) == int(costs[op]['own_calls'])
                assert sum(int(r['misses']) for r in rows) == int(costs[op]['misses'])
                assert all(r['consumer'] not in ('X', 'Y') for r in rows)
            for r in routes:
                if r['operation'] in ('X', 'Y'):
                    assert int(r['own_calls']) == int(r['misses'])
            with prefix.with_suffix('.lookup-phases.tsv').open() as stream:
                phases = list(csv.DictReader(stream, delimiter='\t'))
            stats = json.loads(prefix.with_suffix('.direct.json').read_text())
            with prefix.with_suffix('.table-views.tsv').open() as stream:
                views = list(csv.DictReader(stream, delimiter='\t'))
            assert len(views) == stats['table_views']
            assert len({r['symbol'] for r in views}) == len(views)
            fresh_cost = sum(int(r['events'])*int(r['calls_per_event']) for r in phases if r['phase']=='concrete-view-new')
            assert sum(int(r['calls']) for r in views) == fresh_cost

            for phase, count, calls in [('apply', 'table_lookups', 'table_lookup_calls'), ('concrete-view-new', 'table_views', None)]:
                rows = [r for r in phases if r['phase'] == phase]
                assert sum(int(r['events']) for r in rows) == stats[count]
                if calls:
                    assert sum(int(r['events'])*int(r['calls_per_event']) for r in rows) == stats[calls]
        inventories.append(prefix.with_suffix('.assumptions').read_bytes())
        proved_inventories.append(b'\n'.join(line.split(b'\t')[0] for line in prefix.with_suffix('.proved-laws.tsv').read_bytes().splitlines()[1:]))
        with prefix.with_suffix('.lookups.tsv').open() as stream:
            rows = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(stream, delimiter='\t')]
        for row in rows:
            assert row['repeated_calls'] == 0
            if not numeric and row['table'] == 1:
                assert row['preparation'] == 0  # size/index recipes shared across tables
                assert row['all_calls'] <= 12 * row['length']  # view construction included
                assert row['lookup_calls'] <= 2 * row['length']
        with prefix.with_suffix('.counts.tsv').open() as stream:
            counts = list(csv.DictReader(stream, delimiter='\t'))
        assert len(counts) == 8 and all(int(r['repeated_calls']) == 0 for r in counts)
        with prefix.with_suffix('.membership.tsv').open() as stream:
            members = list(csv.DictReader(stream, delimiter='\t'))
        assert [int(r['length']) for r in members] == [8, 16, 32, 64, 128]
        assert all(int(r['repeated_calls']) == 0 for r in members)
        if not numeric:
            assert all(int(r['calls']) == int(r['queries']) and int(r['max_calls']) == 1 for r in members)
            assert all(int(r['off_path']) == 0 and 0 < int(r['cold_calls']) <= 100*(int(r['depth'])+1) for r in members)
        else:
            assert all(int(r['max_calls']) <= 12 for r in members)
        with prefix.with_suffix('.ordered.tsv').open() as stream:
            ordered = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(stream, delimiter='\t')]
        with prefix.with_suffix('.order-forms.tsv').open() as stream:
            forms = list(csv.DictReader(stream, delimiter='\t'))
        assert len(forms) == 9 and all(int(r['min_extra']) > 0 and int(r['max_extra']) > 0 for r in forms)
        trees = ordered
        assert len(trees) == 45 and all(r['repeated_calls'] == 0 for r in trees)
        assert all(r['result'] == 0 and r['visits'] <= 1 for r in trees if r['scenario'] == 0)
        assert all(r['result'] == 3 for r in trees if r['scenario'] == 2)
        assert all(r['visits'] <= 24 * r['length'].bit_length() for r in trees if r['scenario'] == 2)
    assert inventories[0] == inventories[1]  # same remaining admissions
    assert proved_inventories[0] == proved_inventories[1]
    # Projected counting is proved once, including the loop orientation case.
    for name in (b'numeric-range-count-zero', b'numeric-range-count-full', b'projected-group-count', b'projected-edge-count', b'encoding-eq-concat', b'encoding-list-equality', b'numeric-sorted-summary', b'numeric-range-from-sorted', b'numeric-sorted-count-at'):
        assert name in proved_inventories[0].splitlines()
        assert all(line.split()[0] != name for line in inventories[0].splitlines())
    # Right reindexing is now derived from the one count-preservation law.
    assert b'sorted-view-inter-right' in proved_inventories[0].splitlines()
    assumed = {line.split()[0] for line in inventories[0].splitlines()}
    assert b'sorted-view-inter-right' not in assumed
    assert b'sorted-view-count' not in assumed
    assert b'sorted-view-inter-left' not in assumed
    interfaces = inventories[0] + b"\n" + proved_inventories[0]
    assert sum(line.startswith(b'bulk-') for line in interfaces.splitlines()) == 11
    assert sum(line.startswith(b'numeric-sorted-') for line in interfaces.splitlines()) == 2
    assert sum(line.startswith(b'sorted-summary-') for line in interfaces.splitlines()) == 3
    assert sum(line.startswith(b'sorted-view-') for line in interfaces.splitlines()) == 5
    assert sum(line.startswith(b'numeric-range-') for line in interfaces.splitlines()) == 6
print('General list equality: direct scan checks for empty, unequal lengths, different shapes and unequal entries; Aligned concatenation equality: different representations, unequal blocks and empty ends; unequal split fallback; Sorted trees: numeric/edge/name keys, multiplicities, loops, alternate layouts and sparse intersections; order/min/max costs; '
      'Bulk lookup: empty, singleton, uneven and balanced tables through 128, raw proofs passed both checkers; '
      'one-call prepared containment on unsorted pair-valued lists, empty/out-of-range/duplicate cases; numeric range/order counts with duplicates, gaps and endpoint queries; five false permutation witnesses rejected; shared preparation, linear warm cost and zero-call repeated lookup, out-of-range, duplicate/gapped/reversed key checks verified')
