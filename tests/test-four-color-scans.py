"""Generated count schemas: ordinary finitary proofs, no scan admissions."""
from pathlib import Path
import json
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'


def run(*args, cwd=ROOT, data=None):
    p = subprocess.run(list(map(str, args)), cwd=cwd, input=data,
                       capture_output=True, timeout=30)
    assert p.returncode == 0, (args, p.stdout.decode(), p.stderr.decode())
    return p.stdout


with tempfile.TemporaryDirectory(prefix='count-scan-', dir=BASE) as temp:
    d = Path(temp)
    base = d / 'base.umd'
    run(ROOT / 'build-axioms', '--fragment', 'finitary', base)
    axioms = lambda p: [x for x in run(ROOT / 'print-dump', '--named', p).splitlines()
                       if x.startswith(b'axiom ')]
    ordinary_axioms = axioms(base)
    for width in (0, 2, 14):
        prefix = d / 'challenge'
        output = run(BASE / 'check-scans', width, base, prefix).decode()
        fields = dict(re.findall(r'(\w+)=([\d.]+)', output))
        assert int(fields['states']) == 1 + 6 * (width + 1) * (width + 2)
        assert int(fields['schemas']) == 5 * int(fields['states'])
        assert int(fields['repeated_calls']) == 0
        assert int(fields['cache_hits']) > 0
        assert set(axioms(prefix.with_suffix('.umd'))) == set(ordinary_axioms)
        # Import may copy an existing foundation theorem to a reserved slot.
        proof = prefix.with_suffix('.ump')
        assert b'challenge proven' in run(ROOT / 'check-solution', prefix.with_suffix('.umd'), proof)
        assert b'challenge proven' in run(BASE / 'independent-check', cwd=d, data=proof.read_bytes())
    wheel = d / 'wheel.witness'
    wheel.write_text('''MMFLIP1 4 3
0102 0 0 0 0 0
0121 0 0 0 0 0
0123 1 1 2 2 2
3 108 0121
6 180 0102
''')
    for admitted in (False, True):
        prefix = d / 'wheel'
        run(BASE / 'flip-certificate', wheel, prefix, '--edge-traces', '--tail-sharing',
            '--block-size', 3, *(['--admitted-counts'] if admitted else []))
        report = json.loads(prefix.with_suffix('.json').read_text())
        assert report['proved_counts'] != admitted
        inventory = prefix.with_suffix('.assumptions').read_text()
        assert ('count-empty ' in inventory) == admitted
        assert ('count-cons ' in inventory) == admitted
        assert (report['count_library_steps'] > 0) == (not admitted)
        assert b'challenge proven' in run(ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump'))
        (d / 'challenge.umd').unlink()
        (d / 'challenge.umd').symlink_to(prefix.with_suffix('.umd'))
        assert b'challenge proven' in run(BASE / 'independent-check', cwd=d, data=prefix.with_suffix('.ump').read_bytes())
print('Count scans: 0/2/14-wide exhaustive schemas, zero-call reuse, unchanged axioms, both checkers, integrated/admitted comparison passed')
