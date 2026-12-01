"""A theorem workbench must not conflate source, historical checks and failures."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from proof_inspect import attempts
from proof_report import summarize

row = dict(exported=10, generated=25, bytes=100, independently_checked=True,
           wall_seconds=.2, cpu_seconds=.1,
           named_costs=dict(preparation=20, target=4, outside=1, lemmas=[
               dict(key='outer', own=4, inclusive=24, target=1),
               dict(key='inner', own=20, inclusive=20, target=0)]))
result = dict(challenge='example', continuation=row)
report = dict(schema=2, family='lists', status='passed', commands=[], results=[result])
assert 'Largest named' not in summarize(report)
detail = summarize(report, costs=1)
assert '20 [prerequisite] inner' in detail and '4 [target] outer' not in detail
assert '1 smaller builders omitted' in detail
assert 'not exported costs' in detail
retired = dict(row, named_costs=dict(preparation=20, target=4, outside=1))
assert 'unavailable' in summarize(dict(report, results=[dict(result, continuation=retired)]), costs=5)

with tempfile.TemporaryDirectory() as temporary:
    root = Path(temporary)
    def save(name, stamp, data):
        directory = root / name
        directory.mkdir()
        data = dict(data, finished_unix=stamp)
        (directory / 'report.json').write_text(json.dumps(data))
        return directory, data
    ok, _ = save('good', 1, report)
    # A later unrelated result must not hide the selected theorem's records.
    save('unrelated', 4, dict(report, results=[dict(result, challenge='another')]))
    # Cross-family preparation is evidence for its actual family, not its owner's.
    _, prep = save('prepared', 2, dict(report, family='four-color-finitary', results=[],
        preparations=[dict(family='lists', challenge='example', proof=row)]))
    assert len(list(attempts([(2, root/'prepared', prep)], 'lists', 'example'))) == 1
    assert not list(attempts([(2, root/'prepared', prep)], 'four-color-finitary', 'example'))
    failed, data = save('failed', 3, dict(report, status='failed', results=[],
        proof_options=dict(flags=['--no-recipes']),
        error='example failed', retry=dict(family='lists', challenge='example'),
        commands=[dict(log='failure.log')]))
    (failed/'failure.log').write_text('shape mismatch at consumer\n')
    def run(*arguments):
        return subprocess.run([sys.executable, 'tools/proof-dev.py', 'inspect', 'lists', 'example',
            '--no-source', '--root', str(root), *arguments], cwd=ROOT, capture_output=True, text=True)
    output = run()
    assert output.returncode == 0, output.stderr
    assert 'shape mismatch' in output.stdout and 'Retry (validates retained input)' in output.stdout
    assert 'Target options: --no-recipes' in output.stdout
    assert 'Checked preparation (default caches/recipes): lists:example' in output.stdout
    assert output.stdout.index('failed/report.json') < output.stdout.index('prepared/report.json')
    assert 'unrelated' not in output.stdout and 'Historical checks do not certify current sources' in output.stdout
    # A failed batch may have already checked this theorem. Do not present another
    # theorem's failure as its failure or recommend the other theorem's retry.
    data.update(results=[result], retry=dict(family='lists', challenge='another'))
    (failed/'report.json').write_text(json.dumps(data))
    output = run('--runs', '1')
    assert 'Failure concerns another stage' in output.stdout
    assert 'Retry (validates' not in output.stdout and 'shape mismatch' not in output.stdout
    assert run('--runs', '0').returncode != 0
    assert run('--costs', '-1').returncode != 0
    output = run('--report', str(ok), '--mode', 'continuation', '--lemma', 'inner')
    assert output.returncode == 0, output.stderr
    assert '20 own calls' in output.stdout and 'Largest named builders' not in output.stdout
    assert 'failed/report.json' not in output.stdout and 'prepared/report.json' not in output.stdout
    output = run('--report', str(ok/'report.json'), '--mode', 'fresh')
    assert 'No completed check recorded for this theorem in mode fresh' in output.stdout
    assert '10 exported' not in output.stdout
    assert 'Continuation totals' not in output.stdout
    output = run('--report', str(ok), '--lemma', 'absent')
    assert 'no recorded call to this key' in output.stdout
    assert run('--report', str(root/'absent.json')).returncode != 0
    assert run('--mode', 'invalid').returncode != 0
    retired_report = dict(report, results=[dict(result, continuation=retired)])
    old, _ = save('retired', 5, retired_report)
    output = run('--report', str(old), '--lemma', 'inner')
    assert 'details unavailable' in output.stdout and 'no recorded call' not in output.stdout
    # Missing managed directory is normal in a clean checkout, and remains absent.
    missing = root/'missing'
    output = run('--root', str(missing))
    assert output.returncode == 0 and 'No matching recorded attempts' in output.stdout
    assert not missing.exists()

print('Proof inspection: theorem filtering, prerequisites, failed batches, retired costs and read-only behavior passed')
