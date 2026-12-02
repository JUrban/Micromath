#!/usr/bin/env python3
"""Bounded catalog extraction comparison; no full degree/catalog replay.

The fixed constructor schemas are experimental mathematical interfaces.
Instance extraction is proved, and each positive proof runs through both
checkers. Optional diagnostics also evaluate the original indexed folds.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    'archive', ROOT/'prover/four-color/experiment/semantic-archive-probe.py')
archive = importlib.util.module_from_spec(spec)
spec.loader.exec_module(archive)
probe = archive.sat


def read(name):
    with (ROOT/'tests/fixtures/four-color'/name).open() as stream:
        r = probe.analysis.ArchiveReader(stream)
        r.expect('UM4CT-GUARDED-BOUND-1')
        r.expect('1')
        return r.value()


def main():
    env = dict(os.environ)
    for key in ('UM4CT_INDEXED_CATALOG', 'UM4CT_VERIFY_CATALOG'):
        env.pop(key, None)
    for name in (*archive.FLAGS, *('INTERVAL_FACTS QUIZ_KEYS PREDICATE_GUARDS '
            'RUN_BOXES ROOT_FACTS BLOCK_PRUNING MODEL_GEOMETRY REFLEXIVE_BOXES '
            'PARAMETRIC_COUNTS ROOT_CREDIT SPARSE_SUBSETS SIGNED_COUNTS '
            'GUARDED_SCALAR FACE_RADIUS ALIGNMENT_READERS FUSED_PRUNING').split()):
        env['UM4CT_'+name] = '1'
    env['UM4CT_KERNEL_CALL_BUDGET'] = '6000000'
    case = read('scalar-degree7-branch-credit.txt')
    other = read('scalar-degree7-table-second.txt')
    assert case[0] != other[0]
    reports = {}
    with tempfile.TemporaryDirectory(prefix='catalog-extraction-',
                                     dir=ROOT/'build/four-color') as tmp:
        d = Path(tmp)

        def check(name, cases, prime=None):
            source = d/'input'
            probe.gb.write(source, cases)
            extra = []
            if prime is not None:
                first = d/'prime'
                probe.gb.write(first, [prime])
                extra = ['--reuse-bound', first]
            prefix = d/name
            probe.run([ROOT/'build/four-color/guarded-bound-certificate',
                       '--semantic', '--indexed-sources', *extra, source,
                       prefix], env=env)
            dump, proof = prefix.with_suffix('.umd'), prefix.with_suffix('.ump')
            assert b'challenge proven' in probe.run(
                [ROOT/'check-solution', dump, proof]).stdout
            shutil.copyfile(dump, d/'challenge.umd')
            with proof.open('rb') as stream:
                assert b'challenge proven' in probe.run(
                    [ROOT/'build/four-color/independent-check'], stdin=stream,
                    cwd=d).stdout
            result = json.loads(prefix.with_suffix('.json').read_text())
            result.update(json.loads(prefix.with_suffix('.resources.json').read_text()))
            result['bytes'] = proof.stat().st_size
            result['proof_sha256'] = hashlib.sha256(proof.read_bytes()).hexdigest()
            result['components'] = {
                k: [int(events), int(calls)] for k, events, calls in
                (line.split('\t') for line in
                 prefix.with_suffix('.components.tsv').read_text().splitlines())}
            if prime is not None:
                result['recording'] = json.loads(prefix.with_suffix('.reuse.json').read_text())
            reports[name] = result
            proof.unlink()
            dump.unlink()
            return result

        env['UM4CT_INDEXED_CATALOG'] = '1'
        before = check('indexed-single', [case])
        pair_before = check('indexed-two', [case, other])
        del env['UM4CT_INDEXED_CATALOG']
        after = check('constructor-single', [case])
        pair_after = check('constructor-two', [case, other])
        for a, b in ((before, after), (pair_before, pair_after)):
            for key in ('generated', 'exported', 'bytes'):
                assert b[key] < a[key], (key, a[key], b[key])
        assert after['components']['catalog-sym'][0] == 1
        assert pair_after['components']['catalog-sym'][0] == 1
        reused = check('new-evaluator', [other], prime=case)
        assert 'catalog-sym' not in reused['components']
        env['UM4CT_VERIFY_CATALOG'] = '1'
        verified = check('indexed-reference', [case])
        assert verified['components']['catalog-reference-checks'][0] == 1
        del env['UM4CT_VERIFY_CATALOG']
        # Keep the search witnesses, but demand a false stronger inequality.
        fields = probe.gb.qm.fields(case[0])
        fields[4] += 1
        bad = d/'bad'
        probe.gb.write(bad, [(probe.gb.p.tup(*fields), case[1])])
        rejected = subprocess.run(
            [str(ROOT/'build/four-color/guarded-bound-certificate'),
             '--semantic', '--indexed-sources', str(bad), str(d/'rejected')],
            env=env, capture_output=True, timeout=20, preexec_fn=probe.limits)
        assert rejected.returncode and b'cannot close upper-bound leaf' in rejected.stderr
    print(json.dumps(dict(scope=__doc__, reports=reports,
                         rejected=['one extra negative charge']), indent=2))


if __name__ == '__main__':
    main()
