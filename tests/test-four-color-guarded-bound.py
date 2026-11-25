"""Complete guarded DAGs: exclusions are visible premises, never redp facts."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile
import sys
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
direct='--legacy' not in sys.argv
options=['--direct'] if direct else ['--legacy']
tool=[BASE/'guarded-bound-certificate']+options
spec=importlib.util.spec_from_file_location('g',ROOT/'prover/four-color/experiment/guarded-bound-input.py');g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
f=g.qm.fields;tup=g.p.tup
def replace(t,i,v):a=f(t);a[i]=v;return tup(*a)
def limit():
    resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE,(1024**3,)*2)
def run(args,**kw):
    r=subprocess.run(list(map(str,args)),capture_output=True,timeout=30,preexec_fn=limit,**kw)
    assert r.returncode==0,(r.stdout[-1000:],r.stderr[-1500:]);return r.stdout
case,info=g.first_case();local,matches=case
assert info['nodes']==5 and info['matches']==1
assert [f(n)[2] for n in f(local)[5]]==[3,0,2,0,2]
rules,names=g.lb.d.load_catalog(ROOT/'definitions/four-color/discharge-catalog.c');full=g.lb.d.symmetrize([rules[n] for n in names])
# Host caches store proposals, not evidence, including failed matches. Eviction
# and disabling the cache must preserve the witness selected for a given box.
entries=[g.fixture('cf001')];catalog=g.QuizCatalog(entries,cache_size=1)
boxes=[f(matches[0])[2],g.lb.box(g.lb.first_part())]
expected=[g.propose_match(entries,b,7) for b in boxes]
assert expected[0] is not None and expected[1] is None
for b,witness in zip(boxes,expected):
    assert catalog.match(b,7)==witness
    assert catalog.match(b,7)==witness
    assert len(catalog.cache)==1
assert catalog.hits==2 and catalog.probes==2
assert catalog.match(boxes[0],7)==expected[0] and catalog.probes==3
uncached=g.QuizCatalog(entries,cache_size=0)
for b,witness in zip(boxes,expected):assert uncached.match(b,7)==witness
assert not uncached.cache
selected={f(n)[3] for n in f(local)[5] if f(n)[2]==3}
assert selected==set(range(len(matches))) and info['pivot_probes']>0
baseline,baseline_info=g.search(g.lb.first_part(),[1],5,full,entries,pivot_strategy='first')
plain,_=g.lb.search(g.lb.first_part(),[3],-2,full)
with tempfile.TemporaryDirectory(prefix='guarded-bound-test-',dir=BASE) as tmp:
    d=Path(tmp);prefix=d/'case'
    def verify(cases,mode=None,admissions=155):
        g.write(d/'input',cases)
        run(tool+([mode] if mode else [])+[d/'input',prefix])
        # The standalone family uses the same list/box/index recipes as the
        # presentation consumer, including three list-normalization laws.
        # Includes the fixed checked-source/quiz native equation.
        assert json.loads(prefix.with_suffix('.json').read_text())['schema_count']==admissions+(50 if direct else 4)
        inv=prefix.with_suffix('.assumptions').read_bytes()
        assert (b'consumer-transport' in inv)==(mode is None)
        assert (b'checker-soundness' in inv)==(mode!='--sample')
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d)
        return inv
    inventory=verify([case]);assert inventory==verify([(plain,[])])
    if direct:
        # The normalized/absence path and the original prefix recurrence use
        # the same mathematical prefix, and both must prove the same cases.
        os.environ['MM4CT_PREFIX_INDEX_COUNTS']='1'
        assert inventory==verify([case])
        del os.environ['MM4CT_PREFIX_INDEX_COUNTS']
        # Also exercise unequal/empty boxes against the original indexed
        # recurrence, then check the complete consumer in both kernels.
        os.environ['MM4CT_VERIFY_LIST_RECIPES']='1'
        assert inventory==verify([case])
        assert json.loads(prefix.with_suffix('.direct.json').read_text())['verified_list_recipes']>16
        del os.environ['MM4CT_VERIFY_LIST_RECIPES']
    assert inventory==verify([baseline])
    verify([case],'--vector',154)
    ranged,_=g.range_case();assert inventory==verify([ranged])
    reflected=g.reflection_case();assert inventory==verify([reflected])
    # Keeping only the catalog label and swapping back the source is not valid.
    wrong=copy.deepcopy(reflected);m=f(wrong[1][0]);q=f(m[0])
    q[0]=f(g.fixture('cf111')[1])[0];m[0]=tup(*q);wrong[1][0]=tup(*m)
    g.write(d/'input',[wrong])
    p=subprocess.run(tool+[d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limit)
    assert p.returncode and b'guarded-bound certificate rejected' in p.stderr,'reflected source silently identified with original'
    # A stricter leaf can reuse a weaker checked match; containment orientation
    # is important. Duplicated references share the same verified match object.
    narrower=copy.deepcopy(case);ns=f(narrower[0])[5];row=f(ns[0]);m=f(narrower[1][0]);m[2][1]=(0,0)
    narrower[1][0]=tup(*m);verify([narrower])
    # Explicit counterexample to the UNCONDITIONAL count theorem: 6 incoming,
    # zero outgoing, despite the requested bound 5. It fits the forbidden box.
    observation=[a for a,b in f(matches[0])[2]]
    targets=g.lb.aligned(g.lb.d.target(full,7),7,[1]);sources=g.lb.aligned(g.lb.d.source(full,7),7,[1])
    fits=lambda b,v:all(lo<=x and (not hi or x<hi) for (lo,hi),x in zip(b,v))
    assert sum(fits(b,observation) for b in targets)-sum(fits(b,observation) for b in sources)==6
    others=[]
    for j in (6,11):
        v=observation.copy();v[j]=6
        assert not fits(f(matches[0])[2],v);others.append(v)
    verify([(case,v) for v in [observation]+others],'--sample',153)
    g.write(d/'input',[((local,[]),observation)])
    p=subprocess.run(tool+['--sample',d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limit)
    assert p.returncode and b'guarded-bound certificate rejected' in p.stderr,'lost forbidden premise accepted'
    bad=[]
    def edit(label,fn):
        c=copy.deepcopy(case);ns=[f(n) for n in f(c[0])[5]];ms=c[1]
        fn(ns,ms);bad.append((label,(replace(c[0],5,[tup(*n) for n in ns]),ms)))
    edit('missing match',lambda ns,ms:ms.clear())
    edit('unknown match index',lambda ns,ms:ns[0].__setitem__(3,1))
    edit('wrong match hub',lambda ns,ms:ms.__setitem__(0,replace(ms[0],1,6)))
    edit('match does not cover leaf',lambda ns,ms:f(ms[0])[2].__setitem__(1,(6,7)))
    edit('range is not exact',lambda ns,ms:f(ms[0])[2].__setitem__(6,(5,0)))
    edit('false location',lambda ns,ms:f(ms[0])[3].__setitem__(f(f(ms[0])[0])[2],(0,1)))
    edit('unproved arithmetic leaf',lambda ns,ms:ns[0].__setitem__(2,0))
    edit('unproved contradiction',lambda ns,ms:ns[0].__setitem__(2,1))
    edit('future child',lambda ns,ms:ns[-1].__setitem__(4,len(ns)))
    edit('cycle',lambda ns,ms:ns[-1].__setitem__(4,len(ns)-1))
    edit('one branch twice',lambda ns,ms:ns[-1].__setitem__(5,ns[-1][4]))
    edit('missing negative exclusion',lambda ns,ms:ns[ns[-1][5]].__setitem__(1,[]))
    edit('root exclusions',lambda ns,ms:ns[-1].__setitem__(1,[0]))
    edit('invalid leaf exclusion',lambda ns,ms:ns[0].__setitem__(1,[1000]))
    edit('wrong root box',lambda ns,ms:ns[-1][0].__setitem__(0,(6,7)))
    edit('unhandled leaf kind',lambda ns,ms:ns[0].__setitem__(2,5))
    def range_edit(label,fn):
        c=copy.deepcopy(ranged);ns=[f(n) for n in f(c[0])[5]];fn(ns)
        bad.append((label,(replace(c[0],5,[tup(*n) for n in ns]),c[1])))
    range_edit('range split has gap',lambda ns:ns[-1].__setitem__(3,(1,6)))
    range_edit('range child reused',lambda ns:ns[-1].__setitem__(5,0))
    range_edit('range cut outside box',lambda ns:ns[-1].__setitem__(3,(35,5)))
    range_edit('range exclusions changed',lambda ns:ns[0].__setitem__(1,[0]))
    for label,c in bad:
        g.write(d/'input',[c]);r=subprocess.run(tool+[d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limit)
        assert r.returncode and b'guarded-bound certificate rejected' in r.stderr,(label,r.stderr[-1500:])
    # The original verifier must continue to reject matched leaves outright.
    g.lb.write(d/'input',[local]);r=subprocess.run([BASE/'local-bound-certificate',d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limit)
    assert r.returncode and b'local-bound certificate rejected' in r.stderr
print(('Direct: ' if direct else '')+f'Guarded bounds: map/vector certificates, reflected source, containment reuse, three semantic samples, both checkers; {len(bad)} corrupt witnesses, wrong reflection source and loss of exclusion premise rejected')
