#!/usr/bin/env python3
"""Replace three Euler counting passes, preserving the original graph conclusion."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT/'build/four-color'
spec = importlib.util.spec_from_file_location('orbit_test', ROOT/'tests/test-four-color-orbit-counts.py')
orbit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(orbit)
catalog, probe, source = orbit.catalog, orbit.probe, orbit.source
checked_run = orbit.checked_run


def main():
    env = dict(os.environ)
    for name in (*catalog.archive.FLAGS, *('INTERVAL_FACTS QUIZ_KEYS PREDICATE_GUARDS '
            'RUN_BOXES ROOT_FACTS BLOCK_PRUNING MODEL_GEOMETRY REFLEXIVE_BOXES '
            'PARAMETRIC_COUNTS ROOT_CREDIT SPARSE_SUBSETS SIGNED_COUNTS '
            'GUARDED_SCALAR FACE_RADIUS ALIGNMENT_READERS FUSED_PRUNING '
            'PROFILE_DIRECT PROFILE_ROUTING').split()):
        env['MM4CT_'+name] = '1'
    env['MM4CT_KERNEL_CALL_BUDGET'] = '6000000'
    first = catalog.read('scalar-degree7-branch-credit.txt')
    second = catalog.read('scalar-degree7-table-second.txt')
    reports = {}
    with tempfile.TemporaryDirectory(prefix='cardinal-euler-', dir=BASE) as tmp:
        d = Path(tmp)

        def check(name, command):
            prefix = d/name
            checked_run([*command, d/'input', prefix], env=env)
            dump, proof = prefix.with_suffix('.umd'), prefix.with_suffix('.ump')
            assert b'challenge proven' in checked_run([ROOT/'check-solution', dump, proof]).stdout
            shutil.copyfile(dump, d/'challenge.umd')
            with proof.open('rb') as stream:
                assert b'challenge proven' in checked_run([BASE/'independent-check'], stdin=stream, cwd=d).stdout
            result = json.loads(prefix.with_suffix('.json').read_text())
            result['bytes'] = proof.stat().st_size
            result.update(json.loads(prefix.with_suffix('.resources.json').read_text()))
            costs = [line.split('\t') for line in prefix.with_suffix('.native-costs.tsv').read_text().splitlines()[1:]]
            names = {'structureNodeHeadRow', 'structureFaceHeadRow', 'structureEdgeHeadRow'}
            result['euler_count_rows'] = sum(int(row[1]) for row in costs if row[0] in names)
            src = prefix.with_suffix('.sources.json')
            if src.exists():
                result['sources'] = json.loads(src.read_text())
            reports[name] = result
            proof.unlink()
            dump.unlink()
            return result

        command = [BASE/'guarded-bound-certificate', '--semantic', '--indexed-sources']
        for name, cases in (('single', [first]), ('two', [first, second])):
            probe.gb.write(d/'input', cases)
            env['MM4CT_CARDINAL_EULER'] = '0'
            before = check('count-'+name, command)
            env['MM4CT_CARDINAL_EULER'] = '1'
            after = check('cardinal-'+name, command)
            before_calls=before['generated']-before['schema_preparation']
            after_calls=after['generated']-after['schema_preparation']
            assert after_calls < before_calls, (name,before_calls,after_calls)
            assert before['euler_count_rows'] > 0 and after['euler_count_rows'] == 0
            assert after['admissions'] == before['admissions']
            assert after['proved_schemas'] == before['proved_schemas'] + 1
        del env['MM4CT_CARDINAL_EULER']
        probe.gb.write(d/'input', [first])
        default = check('default-single', command)
        for key in ('generated', 'exported', 'bytes'):
            assert default[key] == reports['cardinal-single'][key]
        env['MM4CT_CARDINAL_EULER'] = '1'
        probe.gb.write(d/'prime', [first])
        probe.gb.write(d/'input', [second])
        check('new-evaluator', [*command, '--reuse-bound', d/'prime'])

        # Standalone consumers use the same implication to the original check.
        for name in ('cf001', 'cf110', 'cf328'):
            words = (ROOT/'prover/four-color/data'/f'{name}.config').read_text().split()
            n = int(words[2])
            graph = source.source.maps.configuration(words[3+n:-1], list(map(int, words[3:3+n])), with_map=True)
            fields = source.orbit_witnesses(source.witnesses(graph))
            source.write(d/'input', fields)
            prefix = d/name
            checked_run([BASE/'structure-certificate', d/'input', prefix, '--indexed-orbits'], env=env)
            dump, proof = prefix.with_suffix('.umd'), prefix.with_suffix('.ump')
            assert b'challenge proven' in checked_run([ROOT/'check-solution', dump, proof]).stdout
            shutil.copyfile(dump, d/'challenge.umd')
            with proof.open('rb') as stream:
                assert b'challenge proven' in checked_run([BASE/'independent-check'], stdin=stream, cwd=d).stdout
            reports[name] = json.loads(prefix.with_suffix('.json').read_text())
            reports[name]['bytes'] = proof.stat().st_size
            proof.unlink()
            dump.unlink()
        # All the hypotheses used by the mathematical count reduction remain
        # checked. Try invalid representatives, repeated boundary and positions.
        bad_reps = copy.deepcopy(fields)
        bad_reps[14].append(bad_reps[14][0])
        bad_ring = copy.deepcopy(fields)
        bad_ring[3][1] = bad_ring[3][0]
        bad_positions = copy.deepcopy(fields)
        bad_positions[21][0] = len(fields[0]) + 1
        for bad in (bad_reps, bad_ring, bad_positions):
            source.write(d/'bad', bad)
            for enabled in ('0', '1'):
                env['MM4CT_CARDINAL_EULER'] = enabled
                rejected = subprocess.run([BASE/'structure-certificate', d/'bad', d/'rejected',
                    '--indexed-orbits'], env=env, capture_output=True, timeout=orbit.SECONDS, preexec_fn=orbit.limits)
                assert rejected.returncode and b'certificate rejected' in rejected.stderr
    path = BASE/'cardinal-euler-regression.json'
    path.write_text(json.dumps(dict(scope=__doc__, reports=reports,
        rejected=['extra representative', 'repeated ring dart', 'invalid face position']), indent=2)+'\n')
    print(path)


if __name__ == '__main__':
    main()
