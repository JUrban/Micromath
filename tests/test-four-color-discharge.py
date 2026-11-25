"""Finite discharge computations; no geometric soundness assumed by the exporter."""
import copy
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('discharge_input',ROOT/'prover/four-color/experiment/discharge-input.py')
s=importlib.util.module_from_spec(spec);spec.loader.exec_module(s)
# Offline fixtures from the checked-in literal definition data. The replay
# driver separately compares the source discharge.v against these definitions.
def catalog():
    rules,names=s.load_catalog(ROOT/'definitions/four-color/discharge-catalog.c')
    return rules,[rules[n] for n in names]
def run(args,**kw):
    r=subprocess.run(list(map(str,args)),capture_output=True,timeout=30,**kw)
    assert r.returncode==0,(r.stdout[-1500:],r.stderr[-1500:]);return r.stdout
rules,base=catalog();full=s.symmetrize(base)
assert len(rules)==37 and len(base)==38 and base[0]==base[1] and len(full)==71
cases=[s.case(6,rules=base,expected=base),s.case(2,expected=full)]
for part in rules.values():
    cases.extend([s.case(0,part,expected=s.mirror(part)),s.case(1,part,expected=s.converse(part)),s.case(0,s.mirror(part),expected=part)])
for n in (0,4,5,6,7,8,9,10,12,100):
    cases.extend([s.case(3,expected=s.source(full,n),hub=n),s.case(4,expected=s.target(full,n),hub=n)])
# Nonuniform mirror: reverse sectors, take the next hat, reverse ACTIVE fans.
a=s.sector(1,s.FREE,(5,6),(6,7));b=s.sector(2,s.FREE,(6,7),(5,6),(7,8));c=s.sector(3,s.FREE,(7,8),(5,6),(6,7),(8,0))
manual=[s.sector(3,s.FREE,(5,6),(8,0),(6,7),(5,6)),s.sector(2,s.FREE,(7,8),(7,8),(5,6)),s.sector(1,s.FREE,(6,7),(6,7))]
mirror_input=[a,b,c]
assert s.mirror(mirror_input)==manual
cases.append(s.case(0,mirror_input,expected=manual))
# Converse constructor branches, including failures that DISCARD a suffix.
for n in range(10):
    part=[s.sector() for _ in range(n)];cases.append(s.case(1,part,expected=s.converse(part)))
    if n==5:assert s.converse(part)==(s.FREE,[s.sector(),s.sector(),s.sector(0,(5,6)),s.sector(),s.sector()])
for i in range(8):
    for t in range(4):
        part=[s.sector() for _ in range(8)]
        part[i]=s.sector(t,(7,8),(5,6),*([(6,7)]*t))
        cases.append(s.case(1,part,expected=s.converse(part)))
for i in (1,3):
    for lo in (5,6,7,8):
        part=[s.sector() for _ in range(7)];part[i]=s.sector(0,(lo,lo+1),(6,7))
        part[4]=s.sector(0,(5,6),(7,8))
        cases.append(s.case(1,part,expected=s.converse(part)))
# Comparisons preserve the reference's conservative straddling and constructors.
sectors=[s.sector(t,(6,7),(5,8),*([(5,6)]*t)) for t in range(4)]
for a in sectors:
    for b in sectors:cases.append(s.case(8,[a],[b],s.compare([a],[b])))
plain=[s.sector(0,(6,7))];explicit=[s.sector(1)]
assert s.compare(plain,explicit)==1 and s.compare(explicit,plain)==2
for a,b in [(plain,explicit),(explicit,plain),([],plain),(plain,[])]:cases.append(s.case(8,a,b,s.compare(a,b)))
for part in list(rules.values())[:8]+[[],[s.sector()]*7]:
    cases.append(s.case(5,part,full,s.classify(part,full)))
    box=[]
    for t,fs in part:box+=fs[:2]+fs[2:2+t]+[(0,0)]*(3-t)
    cases.append(s.case(7,part,expected=box))
with tempfile.TemporaryDirectory(prefix='discharge-test-',dir=BASE) as tmp:
    d=Path(tmp);prefix=d/'certificate';inventory=None
    for batch in [cases,[cases[2],cases[2]]]:
        s.write(d/'input',batch);run([BASE/'discharge-certificate',d/'input',prefix])
        report=json.loads(prefix.with_suffix('.json').read_text());assert report['schema_count']==67,report
        inv=prefix.with_suffix('.assumptions').read_bytes();assert b'checker-soundness' not in inv
        if inventory is None:inventory=inv
        assert inv==inventory
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d)
    bad=[]
    bad.append(('lost duplicate',s.case(6,rules=base[1:],expected=base[1:])))
    changed=copy.deepcopy(base);changed[0][0][1][0]=(5,6)
    bad.append(('changed catalog rule',s.case(6,rules=changed,expected=changed)))
    bad.append(('missing mirror',s.case(2,expected=full[1:])))
    reordered=list(full);reordered[0],reordered[-1]=reordered[-1],reordered[0]
    bad.append(('reordered multiset',s.case(2,expected=reordered)))
    bad.append(('mirror is not reversal',s.case(0,mirror_input,expected=list(reversed(mirror_input)))))
    corrupt=copy.deepcopy(manual);corrupt[0][1][2],corrupt[0][1][3]=corrupt[0][1][3],corrupt[0][1][2]
    bad.append(('wrong fan order',s.case(0,mirror_input,expected=corrupt)))
    wrongtag=copy.deepcopy(explicit);wrongtag[0]=(2,wrongtag[0][1])
    bad.append(('tag disagrees with spoke',s.case(0,wrongtag,expected=s.mirror(wrongtag))))
    hidden=copy.deepcopy(plain);hidden[0][1][4]=(5,6)
    bad.append(('noncanonical inactive fan',s.case(0,hidden,expected=s.mirror(hidden))))
    p=[s.sector()]*5;u,q=s.converse(p)
    bad.append(('lost hub range',s.case(1,p,expected=((5,6),q))))
    bad.append(('wrong converse output',s.case(1,p,expected=(u,q[:-1]))))
    bad.append(('wrong source arity',s.case(3,expected=s.source(full,6),hub=5)))
    bad.append(('dropped target multiplicity',s.case(4,expected=s.target(full,7)[1:],hub=7)))
    forced,remain=s.classify(plain,full)
    bad.append(('invented forced rule',s.case(5,plain,full,(forced+1,remain))))
    bad.append(('discarded unresolved rules',s.case(5,plain,full,(forced,[]))))
    bad.append(('unsafe subset comparison',s.case(8,plain,explicit,2)))
    for label,data in bad:
        s.write(d/'input',[data]);r=subprocess.run([BASE/'discharge-certificate',d/'input',prefix],capture_output=True,timeout=30)
        assert r.returncode and b'discharge certificate rejected' in r.stderr,(label,r.stderr[-2000:])
print(f'Discharge: {len(cases)} computations, both checkers, 67 fixed evaluation schemas, no semantic admission; {len(bad)} mutations rejected')
