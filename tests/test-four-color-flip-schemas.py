"""Flip compiler from ordinary finitary program equations; both replay checkers."""
from pathlib import Path
import json
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'


def run(*args, cwd=ROOT, data=None):
    p = subprocess.run(list(map(str, args)), cwd=cwd, input=data,
                       capture_output=True, timeout=45)
    assert p.returncode == 0, (args, p.stdout.decode(), p.stderr.decode())
    return p.stdout


def check(prefix, directory):
    assert b'challenge proven' in run(ROOT/'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump'))
    challenge = directory/'challenge.umd'
    if challenge != prefix.with_suffix('.umd'):
        challenge.unlink(missing_ok=True)
        challenge.symlink_to(prefix.with_suffix('.umd'))
    assert b'challenge proven' in run(BASE/'independent-check', cwd=directory,
                                     data=prefix.with_suffix('.ump').read_bytes())


with tempfile.TemporaryDirectory(prefix='flip-schema-', dir=BASE) as temp:
    d = Path(temp)
    base = d/'base.umd'
    run(ROOT/'build-axioms', '--fragment', 'finitary', base)
    for bits in (0, 3, 8):
        prefix = d/'challenge'
        output = run(BASE/'check-flips', bits, base, prefix).decode()
        fields = dict(re.findall(r'(\w+)=([\d.]+)', output))
        assert int(fields['states']) >= 6 + 18*((1 << bits)-1)
        assert int(fields['schemas']) == 5*int(fields['states'])
        assert int(fields['repeated_calls']) == 0
        check(prefix, d)
        print(f'mask_bits={bits} {output.strip()} bytes={prefix.with_suffix(".ump").stat().st_size}')
    wheel = d/'wheel.witness'
    wheel.write_text('''MMFLIP1 4 3
0102 0 0 0 0 0
0121 0 0 0 0 0
0123 1 1 2 2 2
3 108 0121
6 180 0102
''')
    for admitted in (False, True):
        prefix = d/'wheel'
        run(BASE/'flip-certificate', wheel, prefix, '--edge-traces', '--tail-sharing',
            '--block-size', 3, *(['--admitted-flips'] if admitted else []))
        report = json.loads(prefix.with_suffix('.json').read_text())
        assert report['compiled_flips'] != admitted
        inventory = prefix.with_suffix('.assumptions').read_text()
        assert ('flip-empty ' in inventory) == admitted
        assert ('flip-cons ' in inventory) == admitted
        assert 'program-run-cons ' not in inventory
        assert 'program-run-identity ' not in inventory
        assert 'program-run-empty ' not in inventory
        assert report['flip_repeat_steps'] == 0
        assert (report['flip_schema_steps'] > 0) != admitted
        check(prefix, d)
print('Flip schemas: all four letters, six palettes, inactive/self transitions, identity and fourteen-port masks; both checkers passed. Standalone schemas have no extra assumptions; compiled experiments prove both generic interfaces.')
