#!/usr/bin/env python3
"""Bounded real-root comparison of source-containment templates.

The six degree-seven statements have distinct roots, share some source boxes,
and all occur in the final challenge. No catalog or expensive degree replay.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import tempfile

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    'archive', ROOT/'prover/four-color/experiment/semantic-archive-probe.py')
archive = importlib.util.module_from_spec(spec)
spec.loader.exec_module(archive)
probe = archive.sat


def main():
    source = ROOT/'tests/fixtures/four-color/scalar-degree7-source-roots.txt'
    with source.open() as stream:
        reader = probe.analysis.ArchiveReader(stream)
        reader.expect('UM4CT-GUARDED-BOUND-1')
        cases = [reader.value() for _ in range(int(reader.token()))]
    assert len(cases) == 6
    assert len({repr(probe.gb.qm.fields(c[0])[1]) for c in cases}) == 6
    env = dict(os.environ, **{'UM4CT_'+name: '1' for name in archive.FLAGS})
    for name in ('INTERVAL_FACTS', 'QUIZ_KEYS', 'PREDICATE_GUARDS', 'RUN_BOXES',
                 'ROOT_FACTS', 'BLOCK_PRUNING', 'MODEL_GEOMETRY',
                 'REFLEXIVE_BOXES', 'PARAMETRIC_COUNTS', 'ROOT_CREDIT',
                 'GUARDED_SCALAR', 'PROFILE_SOURCE_CREDIT'):
        env['UM4CT_'+name] = '1'
    env['UM4CT_KERNEL_CALL_BUDGET'] = '6000000'
    reports = {}
    with tempfile.TemporaryDirectory(prefix='source-containment-',
                                     dir=ROOT/'build/four-color') as tmp:
        d = Path(tmp)

        def check(name, input_file, prime=None):
            prefix = d/name
            extra = ['--reuse-bound', prime] if prime else []
            probe.run([ROOT/'build/four-color/guarded-bound-certificate',
                       '--semantic', '--indexed-sources', *extra, input_file,
                       prefix], env=env)
            dump = prefix.with_suffix('.umd')
            proof = prefix.with_suffix('.ump')
            assert b'challenge proven' in probe.run(
                [ROOT/'check-solution', dump, proof]).stdout
            shutil.copyfile(dump, d/'challenge.umd')
            with proof.open('rb') as stream:
                assert b'challenge proven' in probe.run(
                    [ROOT/'build/four-color/independent-check'], stdin=stream,
                    cwd=d).stdout
            result = json.loads(prefix.with_suffix('.json').read_text())
            resources = prefix.with_suffix('.resources.json')
            if resources.exists():
                result.update(json.loads(resources.read_text()))
            result['bytes'] = proof.stat().st_size
            result['dump_sha256'] = hashlib.sha256(dump.read_bytes()).hexdigest()
            result['components'] = {
                key: [int(events), int(calls)]
                for key, events, calls in
                (line.split('\t') for line in
                 prefix.with_suffix('.components.tsv').read_text().splitlines())}
            if prime:
                result['recording'] = json.loads(
                    prefix.with_suffix('.reuse.json').read_text())
            reports[name] = result
            # Reports suffice; do not retain every checked certificate, even
            # within this temporary directory.
            proof.unlink()
            dump.unlink()
            return result

        env.pop('UM4CT_SPARSE_SUBSETS', None)
        before = check('control', source)
        env['UM4CT_SPARSE_SUBSETS'] = '1'
        after = check('sparse', source)
        assert before['dump_sha256'] == after['dump_sha256']
        for key in ('generated', 'exported', 'bytes'):
            assert after[key] < before[key], (key, before[key], after[key])
        assert after['components']['sparse-subset-compilation'][0] == 4
        assert after['components']['sparse-subset-template-reuse'][0] == 10
        prime, rest = d/'prime', d/'rest'
        probe.gb.write(prime, cases[:1])
        probe.gb.write(rest, cases[1:])
        reused = check('new-evaluator', rest, prime)
        assert reused['components']['sparse-subset-template-reuse'][0] >= 8
    print(json.dumps(dict(scope='six distinct archived roots, all conclusions '
                         'checked by both checkers; no new assumptions',
                         reports=reports), indent=2))


if __name__ == '__main__':
    main()
