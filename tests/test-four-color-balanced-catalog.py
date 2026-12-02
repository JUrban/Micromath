#!/usr/bin/env python3
"""Compare balanced catalog transport with the original literal consumer."""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT/'build/four-color'
spec = importlib.util.spec_from_file_location('catalog', ROOT/'tests/test-four-color-catalog-extraction.py')
catalog = importlib.util.module_from_spec(spec)
spec.loader.exec_module(catalog)
probe = catalog.probe


def main():
    env = dict(os.environ)
    for name in (*catalog.archive.FLAGS, *('INTERVAL_FACTS QUIZ_KEYS PREDICATE_GUARDS '
            'RUN_BOXES ROOT_FACTS BLOCK_PRUNING MODEL_GEOMETRY REFLEXIVE_BOXES '
            'PARAMETRIC_COUNTS ROOT_CREDIT SPARSE_SUBSETS SIGNED_COUNTS '
            'GUARDED_SCALAR FACE_RADIUS ALIGNMENT_READERS FUSED_PRUNING').split()):
        env['UM4CT_'+name] = '1'
    env['UM4CT_KERNEL_CALL_BUDGET'] = '6000000'
    first = catalog.read('scalar-degree7-branch-credit.txt')
    second = catalog.read('scalar-degree7-table-second.txt')
    reports = {}
    with tempfile.TemporaryDirectory(prefix='balanced-catalog-', dir=BASE) as tmp:
        d = Path(tmp)
        def check(name, cases, prime=None):
            probe.gb.write(d/'input', cases)
            extra = []
            if prime is not None:
                probe.gb.write(d/'prime', [prime])
                extra = ['--reuse-bound', d/'prime']
            prefix = d/name
            probe.run([BASE/'guarded-bound-certificate', '--semantic', '--indexed-sources', *extra, d/'input', prefix], env=env)
            dump, proof = prefix.with_suffix('.umd'), prefix.with_suffix('.ump')
            assert b'challenge proven' in probe.run([ROOT/'check-solution', dump, proof]).stdout
            shutil.copyfile(dump, d/'challenge.umd')
            with proof.open('rb') as stream:
                assert b'challenge proven' in probe.run([BASE/'independent-check'], stdin=stream, cwd=d).stdout
            result = json.loads(prefix.with_suffix('.json').read_text())
            result.update(json.loads(prefix.with_suffix('.resources.json').read_text()))
            result['bytes'] = proof.stat().st_size
            result['components'] = {k: [int(events), int(calls)] for k, events, calls in
                (line.split('\t') for line in prefix.with_suffix('.components.tsv').read_text().splitlines())}
            reports[name] = result
            proof.unlink()
            dump.unlink()
            (BASE/'balanced-catalog-regression.json').write_text(json.dumps(reports, indent=2)+'\n')
            return result
        for mode in ('control', 'balanced'):
            if mode == 'balanced': env['UM4CT_BALANCED_CATALOG'] = '1'
            else: env['UM4CT_BALANCED_CATALOG'] = '0'
            check(mode+'-single', [first])
            check(mode+'-two', [first, second])
        for n in ('single', 'two'):
            for metric in ('generated', 'exported', 'bytes'):
                assert reports['balanced-'+n][metric] < reports['control-'+n][metric]
            assert reports['balanced-'+n]['components']['catalog-balance-preparation'][0] == 1
        env.pop('UM4CT_BALANCED_CATALOG')
        default = check('default', [first])
        for metric in ('generated', 'exported', 'bytes'):
            assert default[metric] == reports['balanced-single'][metric]
        check('new-evaluator', [second], first)
        env['UM4CT_VERIFY_CATALOG'] = '1'
        check('reference-fold', [first])
        del env['UM4CT_VERIFY_CATALOG']
        fields = probe.gb.qm.fields(first[0])
        fields[4] += 1
        probe.gb.write(d/'bad', [(probe.gb.p.tup(*fields), first[1])])
        rejected = subprocess.run([BASE/'guarded-bound-certificate', '--semantic', '--indexed-sources', d/'bad', d/'rejected'],
                                  env=env, capture_output=True, timeout=20, preexec_fn=probe.limits)
        assert rejected.returncode and b'cannot close upper-bound leaf' in rejected.stderr
    print(BASE/'balanced-catalog-regression.json')


if __name__ == '__main__':
    main()
