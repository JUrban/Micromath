"""Scoped label discharge and checked Similar transformations."""
import sys
LEGACY="--legacy" in sys.argv
BACKEND=["--legacy"] if LEGACY else ["--direct"]
import copy
import importlib.util
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
BINARY=Path(os.environ.get('UM4CT_PRESENTATION_BINARY',BASE/'presentation-certificate')).resolve()
spec=importlib.util.spec_from_file_location('scope',ROOT/'prover/four-color/experiment/presentation-scope-input.py');p=importlib.util.module_from_spec(spec);spec.loader.exec_module(p)
f=p.f;tup=p.tup

def limits():
    resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE,(1024**3,)*2)
def run(args,**kw):
    r=subprocess.run(list(map(str,args)),capture_output=True,timeout=30,preexec_fn=limits,**kw)
    assert r.returncode==0,(r.stdout[-1000:],r.stderr[-2000:]);return r.stdout
reuse=p.reuse_case();mirror=p.mirror_case();closed=p.closed_case();closedmirror=p.closed_case(True);bad=[]
long_fields=f(copy.deepcopy(reuse))
long_fields[2].extend([long_fields[2][-1]]*100)
long_fold=tup(*long_fields)
def corrupt(label,fn,base=reuse):
    c=f(copy.deepcopy(base));ns=[f(n) for n in c[2]];fn(c,ns);c[2]=[tup(*n) for n in ns];bad.append((label,tup(*c)))
corrupt('missing sibling label',lambda c,ns:ns[1].__setitem__(6,[]))
corrupt('self assumed label',lambda c,ns:ns[1].__setitem__(6,[1]))
corrupt('future label',lambda c,ns:ns[1].__setitem__(6,[2]))
corrupt('label before first proof',lambda c,ns:ns[0].__setitem__(6,[0]))
corrupt('escaping root label',lambda c,ns:ns[-1].__setitem__(6,[0]))
corrupt('extra sibling label',lambda c,ns:ns[1].__setitem__(6,[0,0]))
corrupt('unknown scope offset',lambda c,ns:ns[1].__setitem__(2,tup(1,*f(ns[1][2])[1:])))
corrupt('root base mismatch',lambda c,ns:c[5].__setitem__(0,(5,6)))
corrupt('wrong first base',lambda c,ns:ns[0][5].__setitem__(1,(0,8)))
corrupt('wrong second base',lambda c,ns:ns[1].__setitem__(5,ns[0][5]))
corrupt('wrong base complement',lambda c,ns:ns[-1].__setitem__(2,tup(1,6,0,ns[0][5])))
corrupt('wrong split orientation',lambda c,ns:ns[-1].__setitem__(2,tup(1,6,1,f(ns[-1][2])[3])))
corrupt('invalid split orientation',lambda c,ns:ns[-1].__setitem__(2,tup(1,6,2,f(ns[-1][2])[3])))
corrupt('wrong actual split',lambda c,ns:ns[-1].__setitem__(2,tup(1,7,0,f(ns[-1][2])[3])))
corrupt('recursive branch',lambda c,ns:ns[-1].__setitem__(3,2))
corrupt('wrong rotation',lambda c,ns:ns[1].__setitem__(2,tup(0,f(ns[1][2])[1],4)))
corrupt('too large rotation',lambda c,ns:ns[1].__setitem__(2,tup(0,f(ns[1][2])[1],8)))
corrupt('wrong rotated box',lambda c,ns:f(ns[1][2])[1].__setitem__(0,(6,7)))
corrupt('identity cannot replace rotation',lambda c,ns:(ns[1].__setitem__(1,3),ns[1].__setitem__(2,0)))
corrupt('unrecognized node',lambda c,ns:ns[1].__setitem__(1,9))
corrupt('mirror source mismatch',lambda c,ns:f(ns[1][2])[3][0][1].__setitem__(1,(5,6)),mirror)
corrupt('mirror source wrong length',lambda c,ns:f(ns[1][2])[3].pop(),mirror)
corrupt('invalid mirror constructor',lambda c,ns:f(ns[1][2])[3].__setitem__(0,(3,f(ns[1][2])[3][0][1])),mirror)
corrupt('mirror is not plain rotation',lambda c,ns:ns[1].__setitem__(1,4),mirror)
corrupt('mirror is not reversal',lambda c,ns:ns[1].__setitem__(2,tup(0,list(reversed(ns[1][0])),2,f(ns[1][2])[3])),mirror)
corrupt('open forced base cannot be reused globally',lambda c,ns:ns[1].__setitem__(1,6))
corrupt('closed reference self cycle',lambda c,ns:ns[-1].__setitem__(2,tup(3,*f(ns[-1][2])[1:])),closed)
corrupt('closed reference future',lambda c,ns:ns[-1].__setitem__(2,tup(4,*f(ns[-1][2])[1:])),closed)
corrupt('closed reference still has assumptions',lambda c,ns:ns[2].__setitem__(6,[0]),closed)
corrupt('closed reference base differs',lambda c,ns:ns[2].__setitem__(5,[(0,0)]*35),closed)
corrupt('closed mirror source mismatch',lambda c,ns:f(ns[-1][2])[3][0][1].__setitem__(1,(8,0)),closedmirror)
corrupt('bad row after two cache checkpoints',lambda c,ns:ns[64].__setitem__(1,9),long_fold)
# In this fixture the label's broad base, rather than its concrete part, is
# essential. The checks below are regression sanity, never proof evidence.
r=f(reuse);a,b=map(f,r[2][:2]);rot=f(b[2])[1]
assert all(p.p.g.p.subset(x,y) for x,y in zip(rot,a[5]))
assert not all(p.p.g.p.subset(x,y) for x,y in zip(rot,a[0]))

with tempfile.TemporaryDirectory(prefix='presentation-scope-test-',dir=BASE) as tmp:
    d=Path(tmp);prefix=d/'certificate';inventory=None;results=[]
    cases=[('low-first',p.scoped(p.p.sample_case()),False),
           ('high-first',p.scoped(p.p.sample_case(),high_first=True),False),
           ('match',p.scoped(p.p.match_case()),False),('reuse',reuse,False),
           ('reuse-raw',reuse,True),('mirror',mirror,False),
           ('closed',closed,False),('closed-mirror',closedmirror,False),
           ('long-fold',long_fold,False)]
    for name,c,raw in cases:
        p.write(d/'input',[c,c]);run([BINARY]+BACKEND+['--scoped']+(['--raw'] if raw else [])+[d/'input',prefix])
        r=json.loads(prefix.with_suffix('.json').read_text());assert r['schema_count']==(190 if LEGACY else (239 if os.environ.get('UM4CT_PRESENTATION_TABLE') else 240)+(34 if os.environ.get('UM4CT_SEMANTIC_BOUNDS') else 0)), r['schema_count']
        expected_schemas=r['schema_count']
        inv=prefix.with_suffix('.assumptions').read_bytes()
        if inventory is None:inventory=inv
        assert inv==inventory
        if not LEGACY and not os.environ.get('UM4CT_PRESENTATION_TABLE'):
            assert b'scoped-presentation-induction' not in inv
            assert b'presentation semantic step' not in inv
            assert b'presentation-step-native\t' in prefix.with_suffix('.proved-laws.tsv').read_bytes()
            assert b'presentation semantic root' not in inv
            assert b'checker-soundness' not in inv
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d)
        results.append({'case':name,'generated':r['generated'],'exported':r['exported'],'bytes':prefix.with_suffix('.ump').stat().st_size,'seconds':r['seconds']})
    for label,c in bad:
        p.write(d/'input',[c]);r=subprocess.run([BINARY]+BACKEND+['--scoped','--raw',d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limits)
        assert r.returncode and b'rejected' in r.stderr,(label,r.stderr[-2000:])
    # Reuse across a batch must not leak one case's proved labels/base into a
    # different case. Fail after valid premises have already warmed the cache.
    for label in ('root base mismatch','open forced base cannot be reused globally'):
        c=next(c for name,c in bad if name==label)
        p.write(d/'input',[reuse,mirror,c]);r=subprocess.run([BINARY]+BACKEND+['--scoped','--raw',d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limits)
        assert r.returncode and b'rejected' in r.stderr,('batch',label,r.stderr[-2000:])
print(json.dumps(results,indent=2))
print(f'Scoped presentation: both split orders, direct matches, broad-base labels, rotation/mirror, both checkers; {len(bad)} bad scopes/transforms and two warmed-cache corrupt batches rejected; {expected_schemas} schema templates')
