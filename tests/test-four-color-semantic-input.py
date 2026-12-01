"""Semantic coloring and palette order imply EXACT actual SAT input clauses."""
import importlib.util
import json
from pathlib import Path
import resource
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'
spec = importlib.util.spec_from_file_location('source', ROOT / 'prover/four-color/experiment/structure-input.py')
source = importlib.util.module_from_spec(spec)
spec.loader.exec_module(source)


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (1536 * 1024**2,) * 2)


def run(args, **kw):
    p = subprocess.run(list(map(str, args)), capture_output=True, timeout=90,
                       preexec_fn=limit, **kw)
    assert p.returncode == 0, (args, p.stdout[-1000:], p.stderr[-6000:])
    return p


reports = []
inventory = {}
catalog = {name: (program, indices) for name, program, indices in
           source.source.module('bulk-input').read_catalog(BASE / 'reference/configurations.v')}
with tempfile.TemporaryDirectory(prefix='semantic-input-', dir=BASE) as tmp:
    d = Path(tmp)
    def checked(prefix):
        assert b'challenge proven' in run([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')]).stdout
        link = d / 'challenge.umd'
        link.unlink(missing_ok=True)
        link.symlink_to(prefix.with_suffix('.umd'))
        with prefix.with_suffix('.ump').open('rb') as proof:
            assert b'challenge proven' in run([BASE / 'independent-check'], cwd=d, stdin=proof).stdout

    for name, mode in (('cf001', []), ('cf004', []), ('cf219', []), ('cf004', ['--both-data']),
                       ('cf001', ['--candidate']), ('cf004', ['--candidate']), ('cf219', ['--candidate']),
                       ('cf004', ['--candidate-both-data'])):
        program, indices = catalog[name]
        graph = source.source.maps.configuration(program, indices, with_map=True)
        input_path = d / 'structure'
        source.write(input_path, source.witnesses(graph))
        prefix = d / 'proof'
        r = json.loads(run([BASE / 'semantic-input-test', input_path, prefix, *mode]).stdout)
        declared = prefix.with_suffix('.assumptions').read_text()
        candidate = bool(mode and mode[0].startswith('--candidate'))
        if candidate not in inventory:
            inventory[candidate] = declared
        assert declared == inventory[candidate], 'prefix must be graph independent'
        assert r['admissions'] == 0, r
        assert r['clauses'] == 10 * r['vertices'] + 4 * (len(graph['edges']) + len(graph['contract'])), r
        checked(prefix)
        r['name'] = name + ('-' + mode[0][2:] if mode else '')
        reports.append(r)
    invalid = subprocess.run([BASE / 'semantic-input-test', input_path, d / 'invalid', '--wrong-prefix'], capture_output=True, timeout=90, preexec_fn=limit)
    assert invalid.returncode and b'exact semantic input clause' in invalid.stderr, invalid.stderr[-4000:]
    samples=d/'m6-samples'
    run([BASE/'semantic-input-test',input_path,samples,'--m6-samples'])
    checked(samples)
(BASE / 'semantic-input-results.json').write_text(json.dumps(reports, indent=2) + '\n')
print('Semantic input compiler: cf001/cf004/cf219; exact SAT clauses and semantic '
      'candidate witnesses; arbitrary X/Y color data; both checkers; changed prefix '
      'rejected; zero fixed structural/encoding assumptions in both modes; '
      'zero-containing and zero-free palettes on a repeated order; empty final contract.')
