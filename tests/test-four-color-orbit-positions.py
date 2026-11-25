#!/usr/bin/env python3
"""Compare graph-independent cyclic-position recipes on complete proofs."""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import tempfile
import copy
import subprocess

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('catalog',ROOT/'tests/test-four-color-catalog-extraction.py')
catalog=importlib.util.module_from_spec(spec);spec.loader.exec_module(catalog)
probe=catalog.probe
spec=importlib.util.spec_from_file_location('source',ROOT/'prover/four-color/experiment/structure-input.py')
source=importlib.util.module_from_spec(spec);spec.loader.exec_module(source)


def main():
    env=dict(os.environ)
    for name in (*catalog.archive.FLAGS,*('INTERVAL_FACTS QUIZ_KEYS PREDICATE_GUARDS '
            'RUN_BOXES ROOT_FACTS BLOCK_PRUNING MODEL_GEOMETRY REFLEXIVE_BOXES '
            'PARAMETRIC_COUNTS ROOT_CREDIT SPARSE_SUBSETS SIGNED_COUNTS '
            'GUARDED_SCALAR FACE_RADIUS ALIGNMENT_READERS FUSED_PRUNING '
            'PROFILE_DIRECT PROFILE_ROUTING PROFILE_SOURCE_PARTS').split()):
        env['MM4CT_'+name]='1'
    env['MM4CT_KERNEL_CALL_BUDGET']='6000000'
    cases=[catalog.read(n) for n in ('scalar-degree7-branch-credit.txt','scalar-degree7-table-second.txt')]
    report={}
    with tempfile.TemporaryDirectory(prefix='orbit-positions-',dir=BASE) as tmp:
        d=Path(tmp)
        def checked(prefix, command):
            probe.run([*command,d/'input',prefix],env=env)
            dump,proof=prefix.with_suffix('.umd'),prefix.with_suffix('.ump')
            assert b'challenge proven' in probe.run([ROOT/'check-solution',dump,proof]).stdout
            shutil.copyfile(dump,d/'challenge.umd')
            with proof.open('rb') as stream:
                assert b'challenge proven' in probe.run([BASE/'independent-check'],stdin=stream,cwd=d).stdout
            row=json.loads(prefix.with_suffix('.json').read_text())
            row.update(json.loads(prefix.with_suffix('.resources.json').read_text()))
            row['bytes']=proof.stat().st_size
            proof.unlink();dump.unlink()
            return row
        for mode in ('control','positions'):
            env['MM4CT_ORBIT_POSITIONS']='1' if mode=='positions' else '0'
            for count in (1,2):
                probe.gb.write(d/'input',cases[:count]);prefix=d/(mode+str(count))
                row=checked(prefix,[BASE/'guarded-bound-certificate','--semantic','--indexed-sources'])
                row['sources']=json.loads(prefix.with_suffix('.sources.json').read_text())
                row['consumers']={k:[int(n),int(c)] for k,n,c in
                    (line.split('\t') for line in prefix.with_suffix('.consumers.tsv').read_text().splitlines()[1:])}
                if mode=='positions':
                    assert 'structureOrbitPositionRow' in row['consumers'], 'candidate binary did not execute position rows'
                report[mode+str(count)]=row
                (BASE/'orbit-positions-regression.json').write_text(json.dumps(report,indent=2)+'\n')
        env.pop('MM4CT_ORBIT_POSITIONS')
        probe.gb.write(d/'input',[cases[0]])
        report['default']=checked(d/'default',[BASE/'guarded-bound-certificate','--semantic','--indexed-sources'])
        for metric in ('generated','exported','bytes'):
            assert report['default'][metric]==report['positions1'][metric]
        probe.gb.write(d/'prime',[cases[0]]);probe.gb.write(d/'input',[cases[1]])
        report['new-evaluator']=checked(d/'reuse',[BASE/'guarded-bound-certificate','--semantic','--indexed-sources','--reuse-bound',d/'prime'])
        # Mutate node/face position certificates, including a wrapped successor.
        # These are read as witnesses by the standalone indexed checker.
        for name in ('cf001','cf110','cf328'):
            words=(ROOT/'prover/four-color/data'/f'{name}.config').read_text().split()
            n=int(words[2])
            g=source.source.maps.configuration(words[3+n:-1],list(map(int,words[3:3+n])),with_map=True)
            fields=source.orbit_witnesses(source.witnesses(g))
            source.write(d/'input',fields)
            # This wrapper places --indexed-orbits after its input/output.
            prefix=d/name
            probe.run([BASE/'structure-certificate',d/'input',prefix,'--indexed-orbits'],env=env)
            dump,proof=prefix.with_suffix('.umd'),prefix.with_suffix('.ump')
            assert b'challenge proven' in probe.run([ROOT/'check-solution',dump,proof]).stdout
            shutil.copyfile(dump,d/'challenge.umd')
            with proof.open('rb') as stream:
                assert b'challenge proven' in probe.run([BASE/'independent-check'],stdin=stream,cwd=d).stdout
            proof.unlink();dump.unlink()
            for column in (20,21):
                for wrong in (len(fields[0])+1,0):
                    bad=copy.deepcopy(fields)
                    dart=next(i for i,pos in enumerate(bad[column]) if pos!=0)
                    bad[column][dart]=wrong
                    source.write(d/'bad',bad)
                    failed=subprocess.run([BASE/'structure-certificate',d/'bad',d/'rejected','--indexed-orbits'],
                        env=env,capture_output=True,timeout=20,preexec_fn=probe.limits)
                    assert failed.returncode and b'certificate rejected' in failed.stderr
        report['validation']={'standalone':['cf001','cf110','cf328'],'bad_position_cases':12}
        for count in (1,2):
            for metric in ('generated','exported'):
                assert report['positions'+str(count)][metric]<report['control'+str(count)][metric]
        assert report['positions2']['bytes']<report['control2']['bytes']
        (BASE/'orbit-positions-regression.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:{f:v[f] for f in ('generated','exported','bytes') if f in v} for k,v in report.items()},indent=2))


if __name__=='__main__':main()
