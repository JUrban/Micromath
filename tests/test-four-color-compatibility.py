"""Compatibility schemas: ordinary finitary proofs and integrated diagram replay."""
from pathlib import Path
import gzip
import json
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'


def run(*args, cwd=ROOT, data=None):
    p = subprocess.run(list(map(str, args)), cwd=cwd, input=data,
                       capture_output=True, timeout=45)
    assert p.returncode == 0, (args, p.stdout.decode(), p.stderr.decode())
    return p.stdout


with tempfile.TemporaryDirectory(prefix='compatibility-', dir=BASE) as temp:
    d = Path(temp)
    base = d/'base.umd'
    run(ROOT/'build-axioms', '--fragment', 'finitary', base)
    axioms = lambda path: {line for line in run(ROOT/'print-dump', '--named', path).splitlines()
                           if line.startswith(b'axiom ')}
    ordinary_axioms = axioms(base)
    for length in (0, 1, 2):
        prefix = d/'challenge'
        output = run(BASE/'check-compatibility', length, base, prefix).decode()
        fields = dict(re.findall(r'(\w+)=([\d.]+)', output))
        assert int(fields['states']) >= 1+4*sum(16**i for i in range(length+1))
        assert int(fields['schemas']) == 6*int(fields['states'])
        assert int(fields['repeated_calls']) == 0
        assert axioms(prefix.with_suffix('.umd')) == ordinary_axioms
        assert b'challenge proven' in run(ROOT/'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump'))
        assert b'challenge proven' in run(BASE/'independent-check', cwd=d, data=prefix.with_suffix('.ump').read_bytes())
        print(f'mask_length={length} {output.strip()} bytes={prefix.with_suffix(".ump").stat().st_size}')
    for admitted in (False, True):
        output = d/('admitted' if admitted else 'defined')
        run(sys.executable, ROOT/'prover/four-color/experiment/diagram-replay.py', '--wheel',
            '--output', output, *(['--admitted-compatibility'] if admitted else []))
        report = json.loads((output/'summary.json').read_text())
        assert report['kernel_check']['exit'] == report['independent_check']['exit'] == 0
        parts = ('count_library_steps', 'count_schema_steps', 'flip_library_steps',
                 'flip_table_steps', 'flip_schema_steps', 'flip_repeat_steps',
                 'compatibility_steps', 'native_steps', 'cover_steps', 'seed_steps', 'count_steps', 'flip_steps',
                 'transport_steps', 'join_steps', 'close_steps', 'final_steps')
        assert sum(report[k] for k in parts) == report['generated']
        info = report['diagram']
        assert report['compatibility_steps'] == info['compatibility_schema_steps'] + info['compatibility_repeat_steps']
        assert info['proved_compatibility'] != admitted
        assert info['compatibility_repeat_steps'] == 0
        assert bool(info['compatibility_schema_steps']) != admitted
        inventory = gzip.decompress((output/'assumptions.txt.gz').read_bytes()).decode()
        assert ('compatibility-empty ' in inventory) == admitted
        assert ('compatibility-cons ' in inventory) == admitted
print('Compatibility: exhaustive short mask sequences, long shared suffixes, all letters/colors, empty and normalization equations, zero-call reuse, unchanged axioms, both checkers and integrated comparison passed')
