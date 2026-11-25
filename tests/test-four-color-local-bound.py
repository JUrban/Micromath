"""Closed local count bounds: complete branches, safe DAG indices, no redp."""
import copy
import importlib.util
import json
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile
import sys
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
direct='--legacy' not in sys.argv
options=['--direct'] if direct else ['--legacy']
tool=[BASE/'local-bound-certificate']+options
spec=importlib.util.spec_from_file_location('lb',ROOT/'prover/four-color/experiment/local-bound-input.py');s=importlib.util.module_from_spec(spec);spec.loader.exec_module(s)
def fields(x):
    out=[]
    while isinstance(x,tuple):out.append(x[0]);x=x[1]
    assert x==0
    return out
def change(x,i,v):
    a=fields(x);a[i]=v;return s.p.tup(*a)
def limit():
    resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE,(1024**3,)*2)
def run(args,**kw):
    r=subprocess.run(list(map(str,args)),capture_output=True,timeout=30,preexec_fn=limit,**kw)
    assert r.returncode==0,(r.stdout[-1500:],r.stderr[-1500:]);return r.stdout
rules,names=s.d.load_catalog(ROOT/'definitions/four-color/discharge-catalog.c');full=s.d.symmetrize([rules[n] for n in names]);part=s.first_part()
cases=[]
for sites,bound in [([3],-2),([4],0),([6],21),([3,4],-2),([3,3],-4)]:
    c,stats=s.search(part,sites,bound,full);cases.append(c)
assert len(fields(cases[2])[5])==7
# Two unreachable but VALID contradiction nodes test both incompatibility
# witnesses; production search does not emit such unused nodes.
x=fields(cases[0]);targets=s.aligned(s.d.target(full,7),7,x[2]);empty=s.box(part);empty[0]=(10,6)
extra=[s.p.tup(empty,[],1,0,0,0),s.p.tup(targets[0],[0],1,0,0,0)]
for node in x[5]:
    a=fields(node)
    if a[2]==2:a[4]+=2;a[5]+=2
    extra.append(s.p.tup(*a))
cases.append(change(cases[0],5,extra))
# The optimized chooser preserves the exact bound (including duplicate sites).
# Replay each DAG: a host-side successful search is not sufficient evidence.
for sites,bound in [([6],21),([3,3],-4)]:
    c,stats=s.search(part,sites,bound,full,pivot_strategy='terminal');cases.append(c)
    assert fields(c)[:5]==fields(s.search(part,sites,bound,full)[0])[:5]
# Stronger first-hubcap premises need more than this search can establish.
try:s.search(part,[1],5,full)
except s.OpenBranch:pass
else:raise AssertionError('unproved bound accepted by search')
try:s.search(part,[6],21,full,node_limit=1)
except s.OpenBranch:pass
else:raise AssertionError('budget exhaustion became a proof')
with tempfile.TemporaryDirectory(prefix='local-bound-test-',dir=BASE) as tmp:
    d=Path(tmp);prefix=d/'certificate';inventory=None
    for batch in [cases,[cases[0],cases[0]]]:
        s.write(d/'input',batch);run(tool+[d/'input',prefix])
        r=json.loads(prefix.with_suffix('.json').read_text());assert r['schema_count']==104+(11 if direct else 0),r
        inv=prefix.with_suffix('.assumptions').read_bytes()
        if inventory is None:inventory=inv
        assert inv==inventory
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d)
    # Pointwise conclusions are evaluated WITHOUT the DAG soundness schema.
    observations=[[a+offset if not hi else min(a+offset,hi-1) for a,hi in s.box(part)] for offset in (0,5,6)]
    samples=[(c,obs) for c in cases[:5] for obs in observations]
    s.write(d/'input',samples);run(tool+['--sample',d/'input',prefix])
    assert json.loads(prefix.with_suffix('.json').read_text())['schema_count']==103+(11 if direct else 0)
    assert b'checker-soundness' not in prefix.with_suffix('.assumptions').read_bytes()
    assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
    shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
    with prefix.with_suffix('.ump').open('rb') as proof:assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d)
    s.write(d/'input',[(change(cases[0],4,100),observations[0])])
    r=subprocess.run(tool+['--sample',d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limit)
    assert r.returncode and b'local-bound certificate rejected' in r.stderr
    bad=[('empty DAG',change(cases[0],5,[])),('wrong hub',change(cases[0],0,6)),('empty sites',change(cases[0],2,[])),('bad site',change(cases[0],2,[7])),('three sites',change(cases[0],2,[3,3,3])),('too strong bound',change(cases[0],4,3))]
    def mutate(label,base,fn):
        c=fields(copy.deepcopy(base));rows=[fields(n) for n in c[5]];fn(rows);c[5]=[s.p.tup(*r) for r in rows];bad.append((label,s.p.tup(*c)))
    mutate('cycle',cases[2],lambda r:r[-1].__setitem__(4,len(r)-1))
    mutate('forward reference',cases[2],lambda r:r[-1].__setitem__(5,len(r)))
    mutate('one branch used twice',cases[2],lambda r:r[-1].__setitem__(5,r[-1][4]))
    mutate('bad pivot',cases[2],lambda r:r[-1].__setitem__(3,1000))
    mutate('unjustified reducibility leaf',cases[0],lambda r:r[-1].__setitem__(2,3))
    mutate('false incompatibility',cases[0],lambda r:r[-1].__setitem__(2,1))
    mutate('nonempty root exclusions',cases[0],lambda r:r[-1].__setitem__(1,[0]))
    mutate('invalid exclusion',cases[5],lambda r:r[0].__setitem__(1,[1000]))
    mutate('wrong root box',cases[0],lambda r:r[-1][0].__setitem__(0,(6,7)))
    mutate('positive child not intersected',cases[2],lambda r:r[r[-1][4]].__setitem__(0,list(r[-1][0])))
    mutate('negative child loses exclusion',cases[2],lambda r:r[r[-1][5]].__setitem__(1,list(r[-1][1])))
    for label,c in bad:
        s.write(d/'input',[c]);r=subprocess.run(tool+[d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limit)
        assert r.returncode and b'local-bound certificate rejected' in r.stderr,(label,r.stderr[-1500:])
print(('Direct: ' if direct else '')+f'Local bounds: {len(cases)} DAGs and {len(samples)} semantic samples, both checkers; {len(bad)} corrupt DAGs rejected; open/budget-limited searches fail explicitly')
