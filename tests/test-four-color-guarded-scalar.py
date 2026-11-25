#!/usr/bin/env python3
"""Small checked consumers of the guarded count compiler; no large archive.

Keep the original charge problem and sources. The compact case only weakens
quiz witness boxes, then proves their matches again. No concrete fact is admitted.
"""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('archive',ROOT/'prover/four-color/experiment/semantic-archive-probe.py')
archive=importlib.util.module_from_spec(spec);spec.loader.exec_module(archive)
probe=archive.sat

def read(index):
    return read_file(f'scalar-bound{index}.txt')

def read_file(name):
    with (ROOT/'tests/fixtures/four-color'/name).open() as stream:
        reader=probe.analysis.ArchiveReader(stream)
        reader.expect('MM4CT-GUARDED-BOUND-1');reader.expect('1')
        return reader.value()

def main():
    env=dict(os.environ,**{'MM4CT_'+name:'1' for name in archive.FLAGS})
    env['MM4CT_GUARDED_SCALAR']='1'
    env['MM4CT_KERNEL_CALL_BUDGET']='6000000'
    reports=[]
    dense=read(4);compact=archive.compact(dense)
    assert dense[0]==compact[0] and dense[1]!=compact[1]
    with tempfile.TemporaryDirectory(prefix='guarded-scalar-',dir=ROOT/'build/four-color') as tmp:
        d=Path(tmp)
        def check(name,case,prime=None):
            source=d/'input';probe.gb.write(source,[case]);extra=[]
            if prime is not None:
                prime_source=d/'prime';probe.gb.write(prime_source,[prime]);extra=['--reuse-bound',prime_source]
            prefix=d/'result'
            probe.run([ROOT/'build/four-color/guarded-bound-certificate','--semantic','--indexed-sources',*extra,source,prefix],env=env)
            dump=prefix.with_suffix('.umd');proof=prefix.with_suffix('.ump')
            assert b'challenge proven' in probe.run([ROOT/'check-solution',dump,proof]).stdout
            shutil.copyfile(dump,d/'challenge.umd')
            with proof.open('rb') as stream:
                assert b'challenge proven' in probe.run([ROOT/'build/four-color/independent-check'],stdin=stream,cwd=d).stdout
            r=json.loads(prefix.with_suffix('.json').read_text())
            rows=[line.split('\t') for line in prefix.with_suffix('.components.tsv').read_text().splitlines()]
            r['components']={key:[int(events),int(calls)] for key,events,calls in rows}
            if prime is not None:r['recording']=json.loads(prefix.with_suffix('.reuse.json').read_text())
            r.update(name=name,bytes=proof.stat().st_size);reports.append(r)
            return r
        r=check('original-bound4',dense)
        assert 0<r['components']['guard-scalar-merge'][0]<31
        assert r['exported']<1606076, 'larger than the old dense-bound certificate'
        r=check('compact-bound4',compact)
        # Geometry used to be prepared eagerly, outside tally. Parametric
        # counts prepare it only on demand. Compare the same runtime scope;
        # the whole-certificate ceiling above still includes all preparation.
        tally=r['components']['guard-scalar-tally'][1]
        if env.get('MM4CT_PARAMETRIC_COUNTS'):
            tally-=r['components'].get('parametric-group-geometry',[0,0])[1]
        assert tally<22000
        if env.get('MM4CT_PREDICATE_GUARDS'):
            assert sum(v[0] for k,v in r['components'].items() if k.startswith('predicate-zero-'))<60
            assert r['components']['predicate-target-split'][1]<600
        else:assert r['components']['guard-scalar-zero-witness'][0]<60
        assert r['components']['guard-scalar-group-deficit-preparation'][0]<=5
        applications,calls=r['components']['guard-scalar-sum-application']
        assert 3*applications<=calls<10*applications
        assert r['components']['guard-scalar-sum-preparation'][0]<applications
        r=check('root-group-bound5',read(5))
        assert 'guard-scalar-split' not in r['components']
        if env.get('MM4CT_ROOT_CREDIT'):
            signed=read_file('scalar-degree7-bound1.txt')
            r=check('root-source-credit-negative-allowance',signed)
            assert r['components']['semantic-lower-contained'][0]==2
            assert r['components']['semantic-charge-arithmetic'][0]==1
            assert 'guard-scalar-preparation' not in r['components']
            fields=probe.gb.qm.fields(signed[0]);fields[4]+=1
            bad=d/'excess-credit';probe.gb.write(bad,[(probe.gb.p.tup(*fields),signed[1])])
            rejected=subprocess.run([str(ROOT/'build/four-color/guarded-bound-certificate'),
                '--semantic','--indexed-sources',str(bad),str(d/'excess-credit-proof')],
                env=env,capture_output=True,timeout=20,preexec_fn=probe.limits)
            assert rejected.returncode and b'negative allowance unsupported' in rejected.stderr,rejected.stderr[-2000:]
        env['MM4CT_VERIFY_RANGES']='1'
        r=check('range-readback-edge-cases',read(5))
        assert r['components']['range-readback-regression'][0]==1
        del env['MM4CT_VERIFY_RANGES']
        if env.get('MM4CT_INTERVAL_FACTS') or env.get('MM4CT_QUIZ_KEYS'):
            if env.get('MM4CT_INTERVAL_FACTS'):env['MM4CT_VERIFY_INTERVAL_FACTS']='1'
            if env.get('MM4CT_QUIZ_KEYS'):env['MM4CT_VERIFY_QUIZ_KEYS']='1'
            if env.get('MM4CT_PREDICATE_GUARDS'):env['MM4CT_VERIFY_PREDICATE_GUARDS']='1'
            if env.get('MM4CT_RUN_BOXES'):env['MM4CT_VERIFY_RUN_BOXES']='1'
            if env.get('MM4CT_BLOCK_PRUNING'):env['MM4CT_VERIFY_TABLE_BANDS']='1'
            r=check('folded-query-edge-cases',read(5))
            if env.pop('MM4CT_VERIFY_INTERVAL_FACTS',None):
                assert r['components']['interval-fact-regression'][0]==1
                assert r['components']['interval-fact-combined'][0]>0
            if env.pop('MM4CT_VERIFY_QUIZ_KEYS',None):
                assert r['components']['quiz-key-regression'][0]==1
            if env.pop('MM4CT_VERIFY_PREDICATE_GUARDS',None):
                assert r['components']['predicate-implication-regression'][0]==1
            if env.pop('MM4CT_VERIFY_RUN_BOXES',None):
                assert r['components']['run-box-regression'][0]==1
            if env.pop('MM4CT_VERIFY_TABLE_BANDS',None):
                assert r['components']['table-band-regression'][0]==1
        fields=probe.gb.qm.fields(read(5)[0]);box=probe.gb.lb.box(fields[1])
        fields[2]=[];fields[3]=fields[4]=0
        fields[5]=[probe.gb.p.tup(box,[],0,0,0,0)]
        r=check('empty-target-table',(probe.gb.p.tup(*fields),[]))
        assert 'guard-scalar-preparation' not in r['components']
        r=check('compact-bound4-reuse',compact,compact)
        assert r['components']['guard-scalar-preparation'][1]<100, 'Boolean preparation repeated'
        # This distinct root reaches an impossible-state terminal, unlike
        # bound 4's successful count leaves. It caught an equality orientation
        # error in the predicate backend's False = guard conversion.
        if env.get('MM4CT_PREDICATE_GUARDS'):
            # The direct hint walk normally skips this redundant split.
            # Retain a dedicated test of the impossible-guard conversion.
            previous=env.get('MM4CT_REPLAY_REDUNDANT_SPLITS')
            env['MM4CT_REPLAY_REDUNDANT_SPLITS']='1'
            r=check('impossible-terminal-bound0',read(0))
            assert r['components']['guard-scalar-impossible'][0]>0
            if previous is None:del env['MM4CT_REPLAY_REDUNDANT_SPLITS']
            else:env['MM4CT_REPLAY_REDUNDANT_SPLITS']=previous
        # Force a genuine coordinate split before the original bound DAG.
        # Both covered children reuse that DAG under narrower semantic guards.
        data,matches=compact;fields=probe.gb.qm.fields(data);nodes=list(fields[5])
        box=probe.gb.lb.box(fields[1])
        coordinate=next(i for i,(lo,hi) in enumerate(box) if not hi or hi>lo+1)
        nodes.append(probe.gb.p.tup(box,[],4,(coordinate,box[coordinate][0]),len(nodes)-1,len(nodes)-1))
        fields[5]=nodes
        check('coordinate-cover', (probe.gb.p.tup(*fields),matches))
        if env.get('MM4CT_QUIZ_KEYS'):
            # Source validity must still be checked: detaching the quiz roots
            # is not excused by its precomputed parent/face key lists.
            data,matches=compact;matches=list(matches)
            match=probe.gb.qm.fields(matches[0]);quiz=probe.gb.qm.fields(match[0])
            quiz[3]=quiz[2];match[0]=probe.gb.p.tup(*quiz);matches[0]=probe.gb.p.tup(*match)
            bad=d/'bad-quiz';probe.gb.write(bad,[(data,matches)])
            result=subprocess.run([str(ROOT/'build/four-color/guarded-bound-certificate'),'--semantic',
                '--indexed-sources',str(bad),str(d/'rejected-quiz')],env=env,capture_output=True,
                timeout=20,preexec_fn=probe.limits)
            assert result.returncode and b'semantic-map-root: missing proved native component' in result.stderr,result.stderr[-2000:]
        # A valid old witness does not justify a smaller requested bound.
        fields=probe.gb.qm.fields(read(5)[0]);fields[3]=0
        bad=d/'bad';probe.gb.write(bad,[(probe.gb.p.tup(*fields),read(5)[1])])
        result=subprocess.run([str(ROOT/'build/four-color/guarded-bound-certificate'),'--semantic',
            '--indexed-sources',str(bad),str(d/'rejected')],env=env,capture_output=True,
            timeout=20,preexec_fn=probe.limits)
        assert result.returncode and b'cannot close upper-bound leaf' in result.stderr,result.stderr[-2000:]
    print(json.dumps(dict(scope=__doc__,reports=reports),indent=2))

if __name__=='__main__':main()
