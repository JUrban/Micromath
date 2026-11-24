"""Comparison semantics: compatible inputs, cautious mismatches and old reports."""
import copy
import runpy
from pathlib import Path

root=Path(__file__).resolve().parents[1]
compare=runpy.run_path(str(root/'tools/proof_compare.py'))['compare']
def report():
    return dict(schema=2,status='passed',family='topology',proof_options={'profile':True},
        compile_configuration={'base':'optimized'},binaries={'prover':'old'},results=[
            dict(challenge='example',fresh=dict(input_sha256='same',independently_checked=True,
                generated=100,exported=80,bytes=600,wall_seconds=2,cpu_seconds=1,
                profile=[dict(name='phase',calls=1,inclusive=100,exclusive=90),
                         dict(name='outside',calls=0,inclusive=10,exclusive=10)],
                named_costs=dict(preparation=80,target=10,outside=10,lemmas=[
                    dict(key='prerequisite',built=1,loaded=0,reused=1,inclusive=80,own=80)])))])
a=report();b=copy.deepcopy(a)
r=compare(a,b)['comparisons'][0]
assert r['comparable'] and not r['profile'] and not r['lemmas']
b['results'][0]['fresh']['generated']=70
b['results'][0]['fresh']['profile'][0]['exclusive']=60
b['results'][0]['fresh']['named_costs']['lemmas'][0]['own']=50
r=compare(a,b)['comparisons'][0]
assert r['metrics']['generated']['delta']==-30 and r['metrics']['generated']['percent']==-30
assert r['profile'][0]['exclusive']['delta']==-30
assert r['lemmas'][0]['own']['delta']==-30
b['results'][0]['fresh']['input_sha256']='different'
assert not compare(a,b)['comparisons'][0]['comparable']
b=report();b['compile_configuration']={'base':'debug'}
r=compare(a,b)['comparisons'][0]
assert r['comparable'] and r['timing_warnings']
b=report();b['proof_options']['profile']=False
assert not compare(a,b)['comparisons'][0]['comparable']
b=report();b['status']='failed'
assert not compare(a,b)['comparisons'][0]['comparable']
b=report();b['results'][0]['challenge']='other'
r=compare(a,b)
assert not r['comparisons'] and len(r['only_before'])==len(r['only_after'])==1
b=report();b['schema']=1;del b['proof_options'];del b['compile_configuration']
x=b['results'][0]['fresh'];del x['wall_seconds'];del x['cpu_seconds'];x['log']='proof.log'
b['commands']=[dict(log='proof.log',wall_seconds=3,cpu_seconds=2)]
r=compare(a,b)['comparisons'][0]
assert not r['comparable'] and r['metrics']['wall_seconds']['delta']==1
assert r['timing_warnings']
a['results'][0]['fresh']['exported']=0
assert compare(a,b)['comparisons'][0]['metrics']['exported']['percent'] is None
print('Proof comparisons: costs, named lemmas, phases, mismatches, missing runs and old reports passed')
