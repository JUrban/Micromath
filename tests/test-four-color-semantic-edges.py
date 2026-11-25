"""Actual encoding/adjacency checks supply every edge/contraction SAT row."""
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
    assert p.returncode == 0, (args, p.stdout[-1000:], p.stderr[-4000:])
    return p


reports = []
inventory = None
catalog = {name: (program, indices) for name, program, indices in
           source.source.module('bulk-input').read_catalog(BASE / 'reference/configurations.v')}
with tempfile.TemporaryDirectory(prefix='semantic-edges-', dir=BASE) as tmp:
    d = Path(tmp)
    for name, mode in (('cf001', []), ('cf004', []), ('cf004', ['--reverse-edges']), ('cf219', [])):
        program, indices = catalog[name]
        graph = source.source.maps.configuration(program, indices, with_map=True)
        input_path = d / 'structure'
        source.write(input_path, source.witnesses(graph))
        prefix = d / 'proof'
        r = json.loads(run([BASE / 'semantic-edges-test', input_path, prefix, *mode]).stdout)
        declared = prefix.with_suffix('.assumptions').read_text()
        if inventory is None:
            inventory = declared
        assert declared == inventory, 'mathematical prefix must be graph independent'
        assert r['admissions'] == 3, r  # two existing soundness laws + one fixed transport
        assert r['edges'] == len(graph['edges']), (name, r)
        assert r['clauses'] == 4 * (len(graph['edges']) + len(graph['contract'])), (name, r)
        assert b'challenge proven' in run([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')]).stdout
        link = d / 'challenge.umd'
        link.unlink(missing_ok=True)
        link.symlink_to(prefix.with_suffix('.umd'))
        with prefix.with_suffix('.ump').open('rb') as proof:
            assert b'challenge proven' in run([BASE / 'independent-check'], cwd=d, stdin=proof).stdout
        r['name'] = name + ('-reversed' if mode else '')
        reports.append(r)
    invalid = subprocess.run([BASE / 'semantic-edges-test', input_path, d / 'invalid', '--not-an-edge'], capture_output=True, timeout=90, preexec_fn=limit)
    assert invalid.returncode and b'semantic edge query rejected' in invalid.stderr, invalid.stderr[-4000:]
(BASE / 'semantic-edges-results.json').write_text(json.dumps(reports, indent=2) + '\n')
print('Semantic edge compiler: cf001/cf004/cf219; all edge/contraction rows from '
      'actual encoded graphs; both checkers; nonedge rejected; three fixed mathematical assumptions.')
