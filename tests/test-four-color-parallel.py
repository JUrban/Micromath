"""Independent wheel proofs and the shared certificate are stable across job counts."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DRIVER = ROOT / 'prover/four-color/experiment/diagram-batch.py'
MEASURES = ('generated', 'exported', 'certificate_bytes')


def run(output, jobs):
    command = [sys.executable, DRIVER, '--wheel', '--jobs', str(jobs), '--output', output]
    result = subprocess.run(command, cwd=ROOT, capture_output=True, timeout=90)
    assert result.returncode == 0, (result.stdout[-3000:], result.stderr[-3000:])
    for directory in (output, output / 'wheel-a', output / 'wheel-b'):
        for checker in ('kernel-check.log', 'independent-check.log'):
            assert 'challenge proven' in (directory / checker).read_text()
    report = json.loads((output / 'summary.json').read_text())
    assert report['jobs'] == jobs
    return report


def prepare_reflected(root, label, reuse=None):
    output = root / label
    cases = ['cf004', 'cf001']
    command = [sys.executable, DRIVER, '--shared-only', '--prefix-only', '--jobs', '2',
               '--configurations', *cases, '--reflect-configurations', *cases,
               '--input-cache', root / 'cache', '--output', output, '--seconds', '20']
    if reuse:
        command.extend(['--reuse-inputs', reuse])
    result = subprocess.run(command, cwd=ROOT, capture_output=True, timeout=90)
    assert result.returncode == 0, (result.stdout[-3000:], result.stderr[-3000:])
    rows = json.loads((output / 'prepared-inputs.json').read_text())
    assert [row['configuration'] for row in rows] == cases
    assert all(bool(row.get('cache_hit')) == bool(reuse) for row in rows)
    return [row['inputs'] for row in rows]


with tempfile.TemporaryDirectory(prefix='four-color-parallel-') as name:
    root = Path(name)
    serial = run(root / 'serial', 1)
    parallel = run(root / 'parallel', 2)
    for result in (serial, parallel):
        assert [row['configuration'] for row in result['cases']] == ['wheel-a', 'wheel-b']
        assert result['shared']['admissions'] == 0
    assert serial['separate'] == parallel['separate']
    assert [row['inputs'] for row in serial['cases']] == [row['inputs'] for row in parallel['cases']]
    for key in (*MEASURES, 'certificate_sha256', 'challenge_sha256'):
        assert serial['shared'][key] == parallel['shared'][key], key
    if (ROOT / 'build/four-color/reference/configurations.v').is_file():
        prepared = prepare_reflected(root, 'prepared')
        assert prepare_reflected(root, 'reused', root / 'prepared') == prepared
        print('Parallel reflected inputs retained catalog order and exact hashes across cache reuse.')

print('Both C checkers accepted both job profiles with identical inputs and shared certificate hashes.')
