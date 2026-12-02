#!/usr/bin/env python3
"""Bounded signed-count checks on a real degree-seven branching obligation.

No catalog replay; each subprocess has the ordinary 20s/1GiB/32MiB limits.
The fixed mathematical interfaces remain experimental admissions. Every
instance-specific fact must be generated and accepted by both checkers.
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
    for key in ('UM4CT_FULL_SIGNED_SOURCES', 'UM4CT_REPLAY_REDUNDANT_SPLITS'):
        env.pop(key, None)
    for name in (*archive.FLAGS, 'INTERVAL_FACTS', 'QUIZ_KEYS',
                 'PREDICATE_GUARDS', 'RUN_BOXES', 'ROOT_FACTS',
                 'BLOCK_PRUNING', 'MODEL_GEOMETRY', 'REFLEXIVE_BOXES',
                 'PARAMETRIC_COUNTS', 'ROOT_CREDIT', 'SPARSE_SUBSETS',
                 'SIGNED_COUNTS', 'GUARDED_SCALAR'):
        env['UM4CT_'+name] = '1'
    env['UM4CT_KERNEL_CALL_BUDGET'] = '6000000'
    case = read('scalar-degree7-branch-credit.txt')
    reports = {}
    with tempfile.TemporaryDirectory(prefix='signed-counts-',
                                     dir=ROOT/'build/four-color') as tmp:
        d = Path(tmp)

        def check(name, case, prime=False):
            source = d/'input'
            probe.gb.write(source, [case])
            prefix = d/name
            extra = ['--reuse-bound', source] if prime else []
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
            result['dump_sha256'] = hashlib.sha256(dump.read_bytes()).hexdigest()
            result['components'] = {
                k: [int(events), int(calls)] for k, events, calls in
                (line.split('\t') for line in
                 prefix.with_suffix('.components.tsv').read_text().splitlines())}
            if prime:
                result['recording'] = json.loads(prefix.with_suffix('.reuse.json').read_text())
            reports[name] = result
            proof.unlink()
            dump.unlink()
            return result

        env['UM4CT_FULL_SIGNED_SOURCES'] = '1'
        env['UM4CT_REPLAY_REDUNDANT_SPLITS'] = '1'
        before = check('all-sources-all-splits', case)
        del env['UM4CT_FULL_SIGNED_SOURCES']
        del env['UM4CT_REPLAY_REDUNDANT_SPLITS']
        after = check('selected-sources-direct-hints', case)
        assert before['dump_sha256'] == after['dump_sha256']
        for key in ('generated', 'exported', 'bytes'):
            assert after[key] < before[key], (key, before[key], after[key])
        c = after['components']
        assert c['predicate-source-zero-branch'][0] > 0
        assert c['source-subtable-selected'][0] < c['source-subtable-original'][0]
        assert c['guard-scalar-hint-skip-negative'][0] > 0
        reused = check('new-evaluator', case, prime=True)
        assert reused['components']['parametric-table-reuse'][0] > 0
        # The empty residual path is independently useful; it must not
        # introduce a synthetic mixed-count bit for the empty target list.
        empty = check('empty-targets-root-credit', read('scalar-degree7-bound1.txt'))
        assert 'guard-scalar-preparation' not in empty['components']
        assert empty['components']['semantic-charge-arithmetic'][0] == 1
        # An excluded root has no feasible degree vector, so even an
        # arbitrarily negative charge bound follows. Do not reject it while
        # trying to encode a negative natural-number scalar allowance.
        excluded = probe.gb.reflection_case()
        fields = probe.gb.qm.fields(excluded[0])
        fields[4] = 100
        impossible = check('excluded-root-negative-allowance',
                           (probe.gb.p.tup(*fields), excluded[1]))
        assert impossible['components']['scalar-impossible-root'][0] == 1
        assert 'guard-scalar-preparation' not in impossible['components']
        # The exclusion itself is indispensable, not a host-side shortcut.
        bad = d/'missing-exclusion'
        probe.gb.write(bad, [(probe.gb.p.tup(*fields), [])])
        rejected = subprocess.run(
            [str(ROOT/'build/four-color/guarded-bound-certificate'),
             '--semantic', '--indexed-sources', str(bad), str(d/'missing')],
            env=env, capture_output=True, timeout=20, preexec_fn=probe.limits)
        assert rejected.returncode and b'negative allowance unsupported' in rejected.stderr, rejected.stderr[-2000:]
        # Retaining the old hints cannot certify an invalid stronger bound.
        fields = probe.gb.qm.fields(case[0])
        fields[4] += 1
        bad = d/'bad'
        probe.gb.write(bad, [(probe.gb.p.tup(*fields), case[1])])
        rejected = subprocess.run(
            [str(ROOT/'build/four-color/guarded-bound-certificate'),
             '--semantic', '--indexed-sources', str(bad), str(d/'rejected')],
            env=env, capture_output=True, timeout=20, preexec_fn=probe.limits)
        assert rejected.returncode and b'cannot close upper-bound leaf' in rejected.stderr, rejected.stderr[-2000:]
    print(json.dumps(dict(scope=__doc__, reports=reports,
                         rejected=['missing exclusion', 'one extra negative charge']), indent=2))


if __name__ == '__main__':
    main()
