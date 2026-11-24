"""Cross-run retention protects active inputs, pins, other trees and proof evidence."""
import fcntl
import gzip
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from proof_retention import prune, run_lease
from proof_report import failure_excerpt
from proof_compare import compare

with tempfile.TemporaryDirectory(prefix='proof-retention-') as temp:
    root = Path(temp) / 'runs'
    root.mkdir()

    def run(name, stamp, status='passed', family='topology'):
        path = root / name
        path.mkdir()
        for file in ('base.umd', 'challenge.umd', 'proof.ump', 'theory.umd'):
            (path / file).write_bytes(b'generated')
        (path / '001-proof.log').write_text('details\n' * 100 + 'last error\n')
        row = dict(exported=5, generated=7, bytes=10, independently_checked=True,
                   input_sha256='a', proof_sha256='b', profile=[dict(name='p', calls=1, inclusive=7, exclusive=7)],
                   named_costs=dict(preparation=2, target=4, outside=1,
                                    lemmas=[dict(key='p', built=1, loaded=0, reused=0, inclusive=6, own=6)]))
        report = dict(schema=2, family=family, status=status, finished_unix=stamp,
                      base={'path': str(path / 'base.umd')}, proof_options={'profile': True},
                      final_state=str(path / 'theory.umd') if status == 'passed' else None,
                      commands=[dict(log='001-proof.log')], results=[dict(challenge='x', continuation=row)])
        (path / 'report.json').write_text(json.dumps(report))
        return path, report

    old, original = run('old', 1)
    prior, _ = run('prior', 2)
    latest, _ = run('latest', 3)
    pin, _ = run('pinned', 4)
    (pin / '.keep-artifacts').touch()
    failure, _ = run('failure', 5, 'failed')
    stale, _ = run('stale', 0, 'running')
    (stale / '.active.lock').touch()  # Crashed new runner: no live lock.
    live, report = run('live', 6, 'running')
    report['initial_state'] = {'path': str(old / 'theory.umd')}
    (live / 'report.json').write_text(json.dumps(report))
    lease = run_lease(live)
    other, _ = run('other-family', 1, family='lists')
    outside = Path(temp) / 'outside.ump'
    outside.write_text('user data')
    (old / 'linked.ump').symlink_to(outside)
    (root / 'linked-dir').symlink_to(old, target_is_directory=True)
    unknown = root / 'unknown'; unknown.mkdir()
    (unknown / 'data.umd').write_text('not owned')
    (unknown / 'report.json').write_text('[]')

    dry = prune(root, diagnostics=1, dry_run=True)
    assert dry['files'] and (old / 'proof.ump').exists()
    assert (old / 'report.json').read_text() == json.dumps(original)
    result = prune(root, diagnostics=1)
    assert result['files'] and result['summaries']
    assert (old / 'theory.umd').exists()  # Active reader protects this input.
    assert not (old / 'proof.ump').exists()
    assert (prior / 'theory.umd').exists() and (latest / 'theory.umd').exists()
    assert (other / 'theory.umd').exists()  # Independent family budget.
    assert (old / 'base.umd').exists()
    assert (pin / 'proof.ump').exists() and (pin / '001-proof.log').exists()
    assert (live / 'challenge.umd').exists() and (live / '001-proof.log').exists()
    assert (failure / 'proof.ump').exists() and (failure / '001-proof.log.gz').exists()
    assert 'last error' in failure_excerpt(failure, {'commands': [{'log': '001-proof.log'}]})
    assert not (stale / 'theory.umd').exists()
    assert not (old / '001-proof.log').exists()
    assert outside.read_text() == 'user data' and (old / 'linked.ump').is_symlink()
    assert (unknown / 'data.umd').read_text() == 'not owned'
    summary = json.loads((old / 'report.json').read_text())
    assert summary['retention']['details_pruned']
    assert 'profile' not in summary['results'][0]['continuation']
    assert 'lemmas' not in summary['results'][0]['continuation']['named_costs']
    compared = compare(original, summary)['comparisons'][0]
    assert compared['comparable'] and compared['details_pruned']
    assert not compared['lemmas'] and compared['metrics']['generated']['delta'] == 0
    # Once a crashed/interrupted reader releases its lease, the old input can go.
    lease.close()
    prune(root, diagnostics=1, failures=0)
    assert not (old / 'theory.umd').exists()
    assert not (failure / 'proof.ump').exists()
    assert not (live / 'proof.ump').exists()
    assert (pin / 'proof.ump').exists()
    # Explicit file keep does not pin all of a run; token hashes are left intact.
    protected, report = run('protected', 0)
    (protected / 'tokens.json').write_text('{}')
    report_bytes = (protected / 'report.json').read_bytes()
    prune(root, diagnostics=0, keep=[protected / 'theory.umd'])
    assert (protected / 'theory.umd').exists() and not (protected / 'proof.ump').exists()
    assert (protected / 'report.json').read_bytes() == report_bytes
    again = prune(root, diagnostics=0, keep=[protected / 'theory.umd'])
    assert again['files'] == 0 and again['summaries'] == 0

print('Proof retention: bounded checkpoints/diagnostics, active readers, pins, summaries and symlink isolation passed')
