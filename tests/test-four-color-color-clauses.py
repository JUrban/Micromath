#!/usr/bin/env python3
"""Clamped semantic colors give EXACT DiagramInput edge/contract clauses."""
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
    assert p.returncode == 0, (args, p.stdout[-2000:], p.stderr[-4000:])
    return p


reports = []
with tempfile.TemporaryDirectory(prefix='color-clauses-', dir=BASE) as tmp:
    d = Path(tmp)
    for vertices, mode in [(n, []) for n in (4, 7, 32, 100)] + [(n, ['--onehot']) for n in (4, 7, 32, 100)]:
        prefix = d / 'proof'
        r = json.loads(run([BASE / 'color-clauses-test', prefix, vertices, *mode]).stdout)
        r['mode'] = 'onehot' if mode else 'edges'
        assert r['instances'] <= 28 * r['clauses'], r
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
    p = subprocess.run([BASE / 'color-clauses-test', d / 'invalid', '4', '--wrong-sign'],
                       capture_output=True, timeout=60, preexec_fn=limit)
    assert p.returncode != 0 and b'exact input clauses' in p.stderr, p.stderr
(BASE / 'color-clauses-results.json').write_text(json.dumps(reports, indent=2) + '\n')
print('Color clauses: 4/7/32/100 vertices; arbitrary, repeated, X/Y-dependent '
      'values; exact DiagramInput clauses; both checkers; wrong sign rejected; '
      'ordinary finitary axioms only.')
