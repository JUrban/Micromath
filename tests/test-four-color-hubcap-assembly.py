"""Composition must prove its components and check their exact alignment."""
import sys
LEGACY="--legacy" in sys.argv
BACKEND=["--legacy"] if LEGACY else ["--direct"]
import copy
import importlib.util
import json
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('assembly',ROOT/'prover/four-color/experiment/hubcap-assembly-input.py');a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
f=a.f;tup=a.g.p.tup

def limit():
    resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE,(1024**3,)*2)
def run(args,**kw):
    r=subprocess.run(list(map(str,args)),capture_output=True,timeout=30,preexec_fn=limit,**kw)
    assert r.returncode==0,(r.stdout[-1000:],r.stderr[-1500:]);return r.stdout

def bound(c,i,field,value):
    bs=c[1][1];local,matches=bs[i];data=f(local);data[field]=value;bs[i]=(tup(*data),matches)

sample=a.sample_case();bad=[]
def corrupt(label,fn):
    c=copy.deepcopy(sample);fn(c);bad.append((label,c))
corrupt('missing bound',lambda c:c[1][1].pop())
corrupt('extra bound',lambda c:c[1][1].append(c[1][1][0]))
corrupt('wrong row',lambda c:c[1][1].__setitem__(1,c[1][1][0]))
corrupt('wrong part',lambda c:c[1][0][0][1].__setitem__(1,(5,0)))
corrupt('wrong local hub',lambda c:bound(c,0,0,6))
corrupt('wrong local part',lambda c:bound(c,0,1,a.g.lb.first_part()))
corrupt('wrong sites',lambda c:bound(c,0,2,[1,0]))
corrupt('wrong positive bound',lambda c:bound(c,0,3,1))
corrupt('wrong negative bound',lambda c:bound(c,0,4,1))
corrupt('missing local DAG',lambda c:bound(c,0,5,[]))
corrupt('missing match/exclusion',lambda c:c[1][1][0][1].clear())
corrupt('lost cover weight',lambda c:c[0][1].__setitem__(0,([0,1],(1,(0,0)))))
corrupt('bad weight',lambda c:c[0][1].__setitem__(0,([0,1],(3,(0,0)))))
corrupt('lost hubcap row',lambda c:c[0][1].pop())
# Alignment may be correct while the weighted budget is false. The local
# bounds are valid on the forbidden part even for these large magnitudes.
def overbudget(c):
    for i,(sites,_) in enumerate(c[0][1]):
        c[0][1][i]=(sites,(2,(100,0)));bound(c,i,3,100)
corrupt('aligned but excessive budget',overbudget)

with tempfile.TemporaryDirectory(prefix='hubcap-assembly-test-',dir=BASE) as tmp:
    d=Path(tmp);prefix=d/'case';inventory=None
    for raw in (False,True):
        c=copy.deepcopy(sample)
        if raw:
            # Matching permutations of both tables are legitimate; reusing a
            # whole duplicate input must not rebuild its component theorems.
            c[0][1].reverse();c[1][1].reverse()
        a.write(d/'input',[c,c] if raw else [c])
        run([BASE/'hubcap-assembly-certificate']+BACKEND+(['--raw'] if raw else [])+[d/'input',prefix])
        # Includes two proved recurrence equations for the exclusion fold.
        r=json.loads(prefix.with_suffix('.json').read_text());assert r['schema_count']==(174 if LEGACY else 188)
        inv=prefix.with_suffix('.assumptions').read_bytes()
        assert b'local-bound-induction' in inv and b'hubcap-weighted-aggregation' not in inv
        assert b'checker-soundness' not in inv and b'consumer-transport' not in inv
        if inventory is None:inventory=inv
        assert inv==inventory
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d)
        costs={n:(int(k),int(v)) for n,k,v in (row.split('\t') for row in prefix.with_suffix('.components.tsv').read_text().splitlines())}
        assert costs['local-bound-induction'][0]==4 and costs['local-bound-map-transport'][0]==4
        assert costs['hubcap-weighted-aggregation'][0]==1
    for label,c in bad:
        a.write(d/'input',[c]);r=subprocess.run([BASE/'hubcap-assembly-certificate']+BACKEND+['--raw',d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limit)
        assert r.returncode and b'rejected' in r.stderr,(label,r.stderr[-1500:])
print(f'Hubcap assembly: both checkers, exact component reuse, {174 if LEGACY else 188} schema templates; {len(bad)} malformed/misaligned/budget witnesses rejected')
