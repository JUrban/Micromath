#!/usr/bin/env python3
"""Bounded regression of unchanged archived endpoints, not abstract cubes.

Both fixtures are source-free bounds from the first degree-10 hubcap of the
reference presentation: indices 5/6, 23/19 old search nodes, 57 targets each.
The scalar compiler must close them without visiting that search DAG. Both
independent checkers run; all dumps/proofs are deleted. The reuse run also
tests schema and catalog lifetimes after destruction of the first compiler.
"""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('probe',ROOT/'prover/four-color/experiment/bound-sat-probe.py')
probe=importlib.util.module_from_spec(spec);spec.loader.exec_module(probe)
FLAGS=('LAZY_BOXES','RESIDUAL_COUNTS','SYMBOLIC_STATES','SPARSE_MATCHES',
       'SHARED_EMPTY_CONSTRAINTS','SKIP_CONSTRAINT_RUNS','EXCLUDED_TARGETS','SCALAR_BOUNDS')

def main():
    fixtures=ROOT/'tests/fixtures/four-color'
    env=dict(os.environ,**{'UM4CT_'+name:'1' for name in FLAGS})
    env['UM4CT_KERNEL_CALL_BUDGET']='6000000'
    reports=[]
    with tempfile.TemporaryDirectory(prefix='scalar-bound-',dir=ROOT/'build/four-color') as tmp:
        d=Path(tmp)
        for index,reuse in ((5,False),(6,False),(6,True)):
            prefix=d/'result';extra=['--reuse-bound',fixtures/'scalar-bound5.txt'] if reuse else []
            probe.run([ROOT/'build/four-color/guarded-bound-certificate','--semantic','--indexed-sources',
                       *extra,fixtures/f'scalar-bound{index}.txt',prefix],env=env)
            dump=prefix.with_suffix('.umd');proof=prefix.with_suffix('.ump')
            assert b'challenge proven' in probe.run([ROOT/'check-solution',dump,proof]).stdout
            shutil.copyfile(dump,d/'challenge.umd')
            with proof.open('rb') as stream:
                assert b'challenge proven' in probe.run([ROOT/'build/four-color/independent-check'],stdin=stream,cwd=d).stdout
            r=json.loads(prefix.with_suffix('.json').read_text())
            rows=[line.split('\t') for line in prefix.with_suffix('.components.tsv').read_text().splitlines()]
            r['components']={name:[int(events),int(calls)] for name,events,calls in rows}
            assert 'scalar-counting' in r['components'] and 'scalar-quantified-closure' in r['components']
            assert 'semantic-charge-split' not in r['components'] and 'semantic-charge-coordinate' not in r['components']
            if reuse:
                assert r['components']['scalar-preparation'][1]<100,'fixed Boolean schemas rebuilt'
                r['recording']=json.loads(prefix.with_suffix('.reuse.json').read_text())
            r.update(index=index,reuse=reuse,bytes=proof.stat().st_size)
            reports.append(r)
        # Keep the original target table/root, but demand a zero allowance.
        # The old search witnesses cannot smuggle the original bound through
        # the scalar route: it must reject, rather than reuse their conclusion.
        with (fixtures/'scalar-bound5.txt').open() as stream:
            reader=probe.analysis.ArchiveReader(stream)
            reader.expect('UM4CT-GUARDED-BOUND-1');reader.expect('1')
            data,matches=reader.value()
        fields=probe.gb.qm.fields(data);fields[3]=0
        bad=d/'bad-input';probe.gb.write(bad,[(probe.gb.p.tup(*fields),matches)])
        rejected=subprocess.run([str(ROOT/'build/four-color/guarded-bound-certificate'),'--semantic',
            '--indexed-sources',str(bad),str(d/'bad')],env=env,capture_output=True,timeout=20,preexec_fn=probe.limits)
        assert rejected.returncode and b'no supported exclusion cover' in rejected.stderr,rejected.stderr[-2000:]
    print(json.dumps(dict(scope=__doc__,reports=reports),indent=2))

if __name__=='__main__':main()
