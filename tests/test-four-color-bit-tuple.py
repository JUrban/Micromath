#!/usr/bin/env python3
"""Check every bit and the packed result, without experimental admissions."""
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'


def run(args, **kw):
    p = subprocess.run(list(map(str, args)), capture_output=True, timeout=30, **kw)
    assert p.returncode == 0, (args, p.stdout[-2000:], p.stderr[-4000:])
    return p


reports = []
with tempfile.TemporaryDirectory(prefix='bit-tuple-', dir=BASE) as tmp:
    d = Path(tmp)
    for mode in ('raw', 'rounded'):
        for count in (0, 1, 2, 3, 7, 32, 200, 257, 4096):
            prefix = d / 'proof'
            p = run([BASE / 'bit-tuple-test', prefix, count, mode])
            r = json.loads(p.stdout)
            r['mode'] = mode
            assert r['branches'] == max(0, count - 1)
            # Bound all generated readback calls, not just exported ones.
            # A linear constructor/readback, including assembling the tuple.
            assert r['readback_calls'] <= 12 * count + 5, r
            assert b'challenge proven' in run([ROOT / 'check-solution',
                                              prefix.with_suffix('.umd'),
                                              prefix.with_suffix('.ump')]).stdout
            link = d / 'challenge.umd'
            link.unlink(missing_ok=True)
            link.symlink_to(prefix.with_suffix('.umd'))
            with prefix.with_suffix('.ump').open('rb') as proof:
                assert b'challenge proven' in run([BASE / 'independent-check'],
                                                 cwd=d, stdin=proof).stdout
            reports.append(r)
    # Keep only small measurements; all dumps and certificates are temporary.
    (BASE / 'bit-tuple-results.json').write_text(json.dumps(reports, indent=2) + '\n')
print('Bit tuple: raw/rounded, 0..4096 leaves, uneven trees, duplicate and arbitrary '
      'function-valued leaves, exact leaf endpoints; both checkers; linear call bound.')
