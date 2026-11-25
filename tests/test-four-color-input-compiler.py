#!/usr/bin/env python3
"""Packed arbitrary assignments reach the EXACT quantified input program."""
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
with tempfile.TemporaryDirectory(prefix='input-compiler-', dir=BASE) as tmp:
    d = Path(tmp)
    for vertices, mode in [(4, []), (5, []), (7, []), (32, []), (100, []),
                           (4, ['--empty-clauses'])]:
        prefix = d / 'proof'
        result = run([BASE / 'input-compiler-test', prefix, vertices, *mode])
        r = json.loads(result.stdout)
        assert r['readback'] <= 2 * (12 * 2 * vertices + 5), r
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
    for mode, message in [('--short-bits', b'diagram compiler bit count'),
                          ('--wrong-leaf', b'compiler challenge')]:
        p = subprocess.run([BASE / 'input-compiler-test', d / 'invalid', '4', mode],
                           capture_output=True, timeout=60, preexec_fn=limit)
        assert p.returncode != 0 and message in p.stderr, (mode, p.stderr)
    (BASE / 'input-compiler-results.json').write_text(json.dumps(reports, indent=2) + '\n')
print('Input compiler: 4/5/7/32/100 vertices, rotated ring, empty interior, '
      'uneven layouts, repeated/unrounded function leaves, long clauses and '
      'two assignments per prepared program; empty clause list; wrong size and '
      'changed leaf rejected; no extra axioms; both checkers.')
