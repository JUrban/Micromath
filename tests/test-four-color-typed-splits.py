"""Typed constructor refinement, exact fallback, and scoped proof composition."""
import copy
import importlib.util
import json
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('typed',ROOT/'prover/four-color/experiment/typed-presentation-input.py');t=importlib.util.module_from_spec(spec);spec.loader.exec_module(t)
LEGACY='--legacy' in sys.argv;BACKEND=['--legacy'] if LEGACY else ['--direct']
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,)*2);resource.setrlimit(resource.RLIMIT_FSIZE,(1024**3,)*2)
def run(args,**kw):
    r=subprocess.run(list(map(str,args)),capture_output=True,timeout=30,preexec_fn=limits,**kw)
    assert r.returncode==0,(r.stdout[-1000:],r.stderr[-1800:]);return r.stdout
def verify(prefix,d):
    assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
    shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
    with prefix.with_suffix('.ump').open('rb') as f:assert b'challenge proven' in run([BASE/'independent-check'],stdin=f,cwd=d)
def write(path,cases):path.write_text('MM4CT-TYPED-SPLIT-1 '+str(len(cases))+'\n'+'\n'.join(t.g.p.encode(c) for c in cases)+'\n')
cases=[]
# Each explicit fan count, every supported location, both orders and all cuts.
# Expected constructor/interval update below is independent of the proposer.
for tag in range(4):
    for loc in range(5):
        for cut in range(5,9):
            for high in range(2):
                part=[t.d.sector(tag),t.d.sector(0,(5,6),(6,8))]
                allowed=(loc==0 and tag==0) or loc==1 or (2<=loc<tag+2)
                expected=copy.deepcopy(part)
                if allowed:expected[0][1][loc]=(cut+1,0) if high else (5,cut+1)
                cases.append(t.tup(part,t.tup(0,loc,cut,high),expected,int(allowed)))
# Plain exact spokes reveal all appropriate fan positions (including non-first).
for degree in (6,7,8):
    for loc in range(2,degree-3):
        for high in (0,1):
            part=[t.d.sector(0,(degree,degree+1))];expected=[t.d.sector(degree-5)]
            expected[0][1][loc]=(7,0) if high else (5,7)
            cases.append(t.tup(part,t.tup(0,loc,6,high),expected,1))
# Strict endpoint checks; unavailable fans/spokes; no hidden constant typing.
for j,loc,cut,high in [(1,2,5,0),(0,5,5,0),(0,2,5,0),(0,1,4,0),(0,1,9,0),(0,1,5,2),(0,0,5,0)]:
    part=[t.d.sector(0,(5,6))];cases.append(t.tup(part,t.tup(j,loc,cut,high),part,0))
part=[t.d.sector(0,(6,8),(6,8))]
for cut in (5,7):cases.append(t.tup(part,t.tup(0,1,cut,0),part,0))
cases.append(t.tup([],t.tup(0,2,5,0),[],0))
cases.append(t.tup([t.d.sector(4)],t.tup(0,2,5,0),[],0))

def scoped(fallback=False,high=0):
    source=t.p.sample_case();hub,part,_,caps,matches=t.f(source)
    part=copy.deepcopy(part);part[3]=(0,[(8,9),*part[3][1][1:]])
    base=copy.deepcopy(part)
    if fallback:base[3]=t.d.sector()
    j,loc,cut=3,4,5
    first=t.split(part,j,loc,cut,high);second=t.split(part,j,loc,cut,1-high)
    fb=first if fallback else t.split(base,j,loc,cut,high)
    nodes=[t.tup(t.g.lb.box(first),0,0,0,0,t.g.lb.box(fb),[]),
           t.tup(t.g.lb.box(second),0,0,0,0,t.g.lb.box(base),[0]),
           t.tup(t.g.lb.box(part),8,t.tup(j,loc,cut,high,part,base),0,1,t.g.lb.box(base),[])]
    return t.tup(hub,part,nodes,caps,matches,t.g.lb.box(base))

def range_leaf(which):
    if which==50:
        part=[t.d.sector(0,(5,6)) for _ in range(7)]
        part[3]=t.d.sector(0,(9,0));part[5]=t.d.sector(0,(5,7),(5,6));part[6]=t.d.sector(0,(7,0))
    else:
        part=[t.d.sector(0,(6,8),(6,0)) for _ in range(7)]
        part[0]=t.d.sector(0,(5,6),(5,6));part[4]=t.d.sector(0,(6,8),(5,7))
        part[6]=t.d.sector(1,(6,7),(5,6),(5,7))
    return dict(line=which,kind='match',part=part,base=[t.d.sector() for _ in range(7)])

entries=[t.g.fixture(name) for name in ['cf002','cf004','cf025','cf028']]
quizzes=t.g.QuizCatalog(entries);ranges=t.RangeMatchSearch(quizzes)
for line,expected in [(50,(5,0)),(4539,(6,2))]:
    root=range_leaf(line);plan=ranges.plan(root['part'])
    assert t.range_plan_size(plan)==3 and plan[1:3]==expected
    probes=ranges.probes;assert ranges.plan(root['part']) is plan and ranges.probes==probes
# Batch grouping changes only order; equal-source consumers share a batch.
survey=t.g.qm.module('reducible-survey')
leaves=[range_leaf(line) for line in (50,4539,50,4539)]
for i,n in enumerate(leaves):n['line']+=10000*i
batches=survey.source_groups(leaves,ranges,2)
assert sorted(n['line'] for batch in batches for n in batch)==sorted(n['line'] for n in leaves)
assert all(len({n['line']%10000 for n in batch})==1 for batch in batches)
# Failure cannot create a terminal fact, including on a search budget boundary.
for search,part in [(t.RangeMatchSearch(quizzes,node_limit=1),range_leaf(50)['part']),
                    (t.RangeMatchSearch(quizzes),[t.d.sector() for _ in range(7)])]:
    try:search.plan(part)
    except t.g.lb.OpenBranch:pass
    else:raise AssertionError('open/budget-limited range search succeeded')

with tempfile.TemporaryDirectory(prefix='typed-split-test-',dir=BASE) as tmp:
    d=Path(tmp);prefix=d/'certificate';inv=None
    reference=d/'reference.v'
    text="""Lemma exclude7 : excluded_arity 7.
Presentation red.
Pcase L: s[1] <= 6.
 Pcase: s[1] <= 5.
  Reducible.
 Pcase F: f1[1] <= 5.
  Reducible.
 Similar to F[0].
Similar to L[0].
Qed.
"""
    reference.write_text(text);parsed=list(t.walk(t.read_reference(reference)))
    fan=next(n for n in parsed if n['kind']=='split' and n['spec'][1]==2)
    assert fan['fallback'] and fan['left']['part'][0][0]==1
    assert fan['left']['base']==fan['left']['part']
    # A first-child label is unavailable before its proof and outside siblings.
    for badtext in [text.replace('  Reducible.','  Similar to F[0].',1),
                    text.replace('Similar to L[0].','Similar to F[0].'),
                    text.replace('Pcase F: f1[1]','Pcase F: f2[1]')]:
        reference.write_text(badtext)
        try:t.read_reference(reference)
        except ValueError:pass
        else:raise AssertionError('bad reference scope/constructor accepted')
    for batch in [cases,cases[:1]*2]:
        write(d/'input',batch);run([BASE/'presentation-certificate']+BACKEND+['--split-test',d/'input',prefix]);verify(prefix,d)
        current=prefix.with_suffix('.assumptions').read_bytes()
        assert b'checker-soundness' not in current
        if inv is None:inv=current
        assert current==inv
    for fallback in (False,True):
        for high in (0,1):
            c=scoped(fallback,high);t.s.write(d/'input',[c,c])
            run([BASE/'presentation-certificate']+BACKEND+['--scoped',d/'input',prefix]);verify(prefix,d)
            r=json.loads(prefix.with_suffix('.json').read_text());assert r['schema_count']==(190 if LEGACY else 240),r['schema_count']
    # Real range-cover leaves, including shared source checks and exact fallback.
    range_cases=[]
    for line in (50,4539):
        for reference_base in (False,True):
            for flat in (False,True):
                c,stats=t.build_case(range_leaf(line),quizzes,ranges=ranges,reference_base=reference_base,flat_ranges=flat)
                assert len(t.f(c)[2])==3 and stats[0]['proof_nodes']==3
                kind=t.f(t.f(c)[2][-1])[1]
                assert kind==(1 if flat and not (reference_base and line==4539) else 8)
                range_cases.append(c)
    t.s.write(d/'input',range_cases)
    run([BASE/'presentation-certificate']+BACKEND+['--scoped','--raw',d/'input',prefix]);verify(prefix,d)
    # The generated range branches must cover the original interval, and both
    # terminal matches are checked rather than inferred from the producer.
    for label,edit in [
        ('missing complementary degree',lambda c,n:n[-1].__setitem__(4,0)),
        ('false terminal match',lambda c,n:n[0].__setitem__(2,1)),
        ('lost internal sibling label',lambda c,n:n[1].__setitem__(6,[]))]:
        c=t.f(copy.deepcopy(range_cases[1]));n=[t.f(x) for x in c[2]];edit(c,n);c[2]=[t.tup(*x) for x in n]
        t.s.write(d/'input',[t.tup(*c)])
        rejected=subprocess.run([BASE/'presentation-certificate']+BACKEND+['--scoped','--raw',d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limits)
        assert rejected.returncode and b'rejected' in rejected.stderr,(label,rejected.stderr[-1800:])
    bad=[]
    def corrupt(label,fn,fallback=False):
        c=t.f(copy.deepcopy(scoped(fallback)));nodes=[t.f(n) for n in c[2]];pivot=t.f(nodes[-1][2]);fn(c,nodes,pivot);nodes[-1][2]=t.tup(*pivot);c[2]=[t.tup(*n) for n in nodes];bad.append((label,t.tup(*c)))
    corrupt('wrong constructor',lambda c,n,p:p[4].__setitem__(3,t.d.sector(2)))
    corrupt('nonexact spoke cannot expose fan',lambda c,n,p:p[4].__setitem__(3,t.d.sector(0,(8,0))))
    corrupt('wrong source part',lambda c,n,p:p[4][0][1].__setitem__(0,(6,7)))
    corrupt('wrong base witness',lambda c,n,p:p[5][0][1].__setitem__(0,(6,7)))
    corrupt('wrong position',lambda c,n,p:p.__setitem__(0,2))
    corrupt('wrong fan',lambda c,n,p:p.__setitem__(1,3))
    corrupt('wrong cut',lambda c,n,p:p.__setitem__(2,6))
    corrupt('wrong order',lambda c,n,p:p.__setitem__(3,1))
    corrupt('nonboolean order',lambda c,n,p:p.__setitem__(3,2))
    corrupt('lost newly active fan lower bound',lambda c,n,p:n[0][0].__setitem__(17,(0,0)))
    corrupt('lost explicit fan range',lambda c,n,p:n[0][0].__setitem__(19,(5,0)))
    corrupt('wrong second child',lambda c,n,p:n[-1].__setitem__(4,0))
    corrupt('wrong fallback base',lambda c,n,p:n[0].__setitem__(5,c[5]),True)
    corrupt('fallback label missing',lambda c,n,p:n[1].__setitem__(6,[]),True)
    for label,c in bad:
        t.s.write(d/'input',[c]);r=subprocess.run([BASE/'presentation-certificate']+BACKEND+['--scoped','--raw',d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limits)
        assert r.returncode and b'rejected' in r.stderr,(label,r.stderr[-1800:])
print(f'Typed splits: {len(cases)} ground cases, both checkers, both branch orders/base modes; {len(bad)+3} false refinements/range covers rejected; generated range plans, cache and budget checked')
