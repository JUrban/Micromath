#!/usr/bin/env python3
"""A SAT refutation at choice proves absence of ANY compiled bad input.

Compare with the old opaque-input endpoint, without changing its LRAT. Both
certificates are independently checked. Temporary dumps/proofs are deleted.
"""
import importlib.util
import json
import os
from pathlib import Path
import resource
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'
spec = importlib.util.spec_from_file_location('diagram', ROOT / 'prover/four-color/experiment/diagram-replay.py')
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (1536 * 1024**2,) * 2)


def run(args, expected=0, **kw):
    p = subprocess.run(list(map(str, args)), capture_output=True, timeout=60,
                       preexec_fn=limit, **kw)
    assert p.returncode == expected, (args, p.stdout[-2000:], p.stderr[-4000:])
    return p


with tempfile.TemporaryDirectory(prefix='diagram-selection-', dir=BASE) as temporary:
    d = Path(temporary)
    witness = d / 'input.witness'
    witness.write_text(m.WHEEL)
    graph = {'vertices': 6, 'ring': [2, 3, 4, 5],
             'edges': [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5],
                       [2, 3], [3, 4], [4, 5], [2, 5]], 'contract': [[0, 2]]}
    bundle, cnf = m.inputs(graph, witness, d, native=True)
    lrat = d / 'input.lrat'
    run([ROOT / 'sat/cadical/build/cadical', '--quiet', '--lrat', '--no-binary', cnf, lrat], 20)
    reports = []
    for selected in (0, 1):
        prefix = d / f'proof-{selected}'
        run([BASE / 'flip-certificate', witness, prefix, '--edge-traces', '--tail-sharing',
             '--block-size', 4, '--cache', 256, '--count-cache', 256,
             '--diagram', bundle, '--lrat', lrat],
            env=dict(os.environ, MICROMATH_DIAGRAM_SELECTED=str(selected)))
        assert b'challenge proven' in run([ROOT / 'check-solution', prefix.with_suffix('.umd'),
                                          prefix.with_suffix('.ump')]).stdout
        link = d / 'challenge.umd'
        link.unlink(missing_ok=True)
        link.symlink_to(prefix.with_suffix('.umd'))
        with prefix.with_suffix('.ump').open('rb') as proof:
            assert b'challenge proven' in run([BASE / 'independent-check'], stdin=proof, cwd=d).stdout
        result = json.loads(prefix.with_suffix('.json').read_text())
        result['diagram'] = json.loads(Path(str(prefix) + '.diagram.json').read_text())
        result['bytes'] = prefix.with_suffix('.ump').stat().st_size
        assert result['diagram']['selected_input'] == bool(selected)
        reports.append(result)
    old, new = reports
    assert old['global_admission_fingerprint'] == new['global_admission_fingerprint']
    assert old['global_admission_audit'] == new['global_admission_audit'] == 0
    for key in ('sat_replay_calls', 'sat_input_calls', 'native_eval_calls'):
        assert old['diagram'][key] == new['diagram'][key], (key,
            {k:(old['diagram'][k],new['diagram'][k]) for k in old['diagram']
             if (k.startswith('native_') or k=='observation_compile_calls') and old['diagram'][k]!=new['diagram'][k]})
    assert new['diagram']['selection_prepare_calls'] > 0
    assert new['diagram']['selection_evaluate_calls'] > 0
    assert new['diagram']['selection_close_calls'] > 0
    # The old opaque-color theorem does not prove the selected existential
    # challenge. The checker must not accept a change of intended semantics.
    invalid = subprocess.run([ROOT / 'check-solution', d / 'proof-1.umd', d / 'proof-0.ump'],
                             capture_output=True, timeout=60, preexec_fn=limit)
    assert invalid.returncode != 0 and b'challenge proven' not in invalid.stdout
    print(json.dumps({'opaque': {k: old[k] for k in ('generated', 'exported', 'bytes')},
                      'selected': {k: new[k] for k in ('generated', 'exported', 'bytes')},
                      'selection': {k: v for k, v in new['diagram'].items()
                                    if k.startswith('selection_')}}, indent=2))
print('Selected diagram input: both checkers, identical fixed admissions and SAT work; opaque proof rejected for quantified challenge.')
