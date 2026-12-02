#!/usr/bin/env python3
"""Semantic source-part attribution must leave the checked proof unchanged."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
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
            'GUARDED_SCALAR FACE_RADIUS ALIGNMENT_READERS FUSED_PRUNING '
            'PROFILE_DIRECT PROFILE_ROUTING').split()):
        env['UM4CT_'+name] = '1'
    env['UM4CT_KERNEL_CALL_BUDGET'] = '6000000'
    cases = [catalog.read(n) for n in ('scalar-degree7-branch-credit.txt',
                                     'scalar-degree7-table-second.txt')]
    report = {}
    with tempfile.TemporaryDirectory(prefix='source-parts-', dir=BASE) as tmp:
        d = Path(tmp)
        probe.gb.write(d/'input', cases)
        for label in ('control', 'parts'):
            env.pop('UM4CT_PROFILE_SOURCE_PARTS', None)
            if label == 'parts': env['UM4CT_PROFILE_SOURCE_PARTS'] = '1'
            prefix = d/label
            probe.run([BASE/'guarded-bound-certificate', '--semantic', '--indexed-sources', d/'input', prefix], env=env)
            dump, proof = prefix.with_suffix('.umd'), prefix.with_suffix('.ump')
            assert b'challenge proven' in probe.run([ROOT/'check-solution', dump, proof]).stdout
            shutil.copyfile(dump, d/'challenge.umd')
            with proof.open('rb') as stream:
                assert b'challenge proven' in probe.run([BASE/'independent-check'], stdin=stream, cwd=d).stdout
            row = json.loads(prefix.with_suffix('.json').read_text())
            row.update(json.loads(prefix.with_suffix('.resources.json').read_text()))
            row['bytes'] = proof.stat().st_size
            row['proof_sha256'] = hashlib.sha256(proof.read_bytes()).hexdigest()
            row['dump_sha256'] = hashlib.sha256(dump.read_bytes()).hexdigest()
            row['sources'] = json.loads(prefix.with_suffix('.sources.json').read_text())
            row['consumers'] = {k: [int(n), int(c)] for k,n,c in
                (line.split('\t') for line in prefix.with_suffix('.consumers.tsv').read_text().splitlines()[1:])}
            report[label] = row
            proof.unlink(); dump.unlink()
        for key in ('generated','exported','bytes','proof_sha256','dump_sha256'):
            assert report['control'][key] == report['parts'][key], key
    path = BASE/'source-parts-regression.json'
    path.write_text(json.dumps(report, indent=2)+'\n')
    print(path)
    print(json.dumps({k:v for k,v in report['parts']['consumers'].items() if k.startswith('dart-')}, indent=2))


if __name__ == '__main__':
    main()
