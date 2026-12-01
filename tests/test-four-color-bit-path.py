"""Native diagram descriptor readback, sharing compiled paths across assignments."""
import json
from pathlib import Path
import resource
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (1024 * 1024**2,) * 2)


def run(args, **kw):
    p = subprocess.run(list(map(str, args)), capture_output=True, timeout=60,
                       preexec_fn=limit, **kw)
    assert p.returncode == 0, (args, p.stdout[-1000:], p.stderr[-4000:])
    return p


reports = []
with tempfile.TemporaryDirectory(prefix='bit-path-', dir=BASE) as tmp:
    d = Path(tmp)
    for count in (0, 1, 2, 3, 7, 32, 200, 257, 4096):
        prefix = d / 'proof'
        r = json.loads(run([BASE / 'bit-path-test', prefix, count]).stdout)
        assert r['admissions'] == 0, r
        # Two assignments: at most three native calls per leaf per assignment.
        assert r['instances'] <= 6 * count + 4, r
        assert r['readback'] <= 16 * count + 8, r
        assert b'challenge proven' in run([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')]).stdout
        link = d / 'challenge.umd'
        link.unlink(missing_ok=True)
        link.symlink_to(prefix.with_suffix('.umd'))
        with prefix.with_suffix('.ump').open('rb') as proof:
            assert b'challenge proven' in run([BASE / 'independent-check'], cwd=d, stdin=proof).stdout
        reports.append(r)
    invalid = subprocess.run([BASE / 'bit-path-test', d / 'invalid', '7', '--wrong-path'], capture_output=True, timeout=60, preexec_fn=limit)
    assert invalid.returncode and b'diagram path matches tuple projection' in invalid.stderr, invalid.stderr
(BASE / 'bit-path-results.json').write_text(json.dumps(reports, indent=2) + '\n')
print('Bit path: 0..4096 arbitrary/repeated leaves, uneven trees, shared templates '
      'for two assignments; both checkers; wrong descriptor rejected; ordinary path proofs; no path admissions.')
