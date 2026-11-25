"""Checked exact-arity matches, including skew questions and cyclic sectors."""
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
tool=[BASE/'quiz-match-certificate']+options
spec=importlib.util.spec_from_file_location('m',ROOT/'prover/four-color/experiment/quiz-match-input.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
f=m.fields
def limit():
    resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE,(1024**3,)*2)
def run(args,**kw):
    r=subprocess.run(list(map(str,args)),capture_output=True,timeout=30,preexec_fn=limit,**kw)
    assert r.returncode==0,(r.stdout[-1000:],r.stderr[-1500:]);return r.stdout
cases=[m.first_case()]
for name in ('cf003','cf006','cf472','cf473'):
    words=(ROOT/f'prover/four-color/data/{name}.config').read_text().split();k=int(words[2]);c,_=m.q.prepare(words[3+k:-1],list(map(int,words[3:3+k])));cases.append(m.self_case(c))
# Reflection is checked as an actual new map, not inferred from a catalog name.
# Verify preservation of the undirected face graph and contraction data, and
# involutivity of the producer; each resulting quiz is independently replayed.
for name in ('cf111','cf472','cf473'):
    words=(ROOT/f'prover/four-color/data/{name}.config').read_text().split();k=int(words[2]);program=words[3+k:-1];indices=list(map(int,words[3:3+k]))
    graph=m.q.s.source.maps.configuration(program,indices,with_map=True)
    reflected=m.q.reflect_graph(graph)
    assert m.q.reflect_graph(reflected)==graph
    assert graph['edges']==reflected['edges'] and graph['contract']==reflected['contract']
    old=m.q.s.source.maps.cycles(graph['dart_map']['face'])[0]
    new=m.q.s.source.maps.cycles(reflected['dart_map']['face'])[0]
    assert old==new
    c,_=m.q.prepare(program,indices,mirror=True);cases.append(m.self_case(c))
# Cyclic reindexing must update BOTH the box and every location.
c=f(copy.deepcopy(cases[0]));c[2]=c[2][-5:]+c[2][:-5];c[3]=[(a,(b+1)%c[1]) for a,b in c[3]];cases.append(m.q.tup(*c))

def geometric_audit(c):
    """Compare symbolic navigation with actual permutations, independently of
    the proposer's transition table. No result here is imported into a proof."""
    qc,hub,box,locs=f(c);structure,rows,lr,rr=f(qc);fs=f(structure);e,n,face=fs[:3];fo=fs[7];rows=[f(r) for r in rows]
    def it(fn,k,x):
        for _ in range(k):x=fn(x)
        return x
    E=lambda x:e[x];N=lambda x:n[x];F=lambda x:face[x]
    L=lambda x:N(E(N(x)));R=lambda x:N(E(x))
    def loc(z,anchor):
        k,i=z;x=it(F,i,anchor)
        if 15<=k<=19:return it(F,k-13,N(x))
        if k==1:return x
        if k==2:return N(x)
        if k==3:return N(N(x))
        if k==4:return N(E(N(N(x))))
        if k==5:return E(N(N(x)))
        if k==6:return F(N(N(x)))
        if 7<=k<=10:return F(E(it(lambda a:E(N(a)),k-5,N(x))))
        if 11<=k<=14:return E(it(F,k-9,N(x)))
        return None
    def fits(anchor):
        ds=[loc(z,anchor) for z in locs]
        if ds[lr] is None or ds[rr]!=E(ds[lr]):return False
        for j,(tag,a,l,r,_,_) in enumerate(rows):
            if not tag:continue
            x=ds[j]
            if x is None:return False
            test=E(N(L(x))) if tag==5 else R(x) if tag==6 else x
            if len(fo[test])!=a:return False
            if tag in (2,4,5) and rows[l][0] and ds[l]!=(L(L(x)) if tag==5 else L(x)):return False
            if tag in (3,4,6) and rows[r][0] and ds[r]!=(R(R(x)) if tag==6 else R(x)):return False
        return True
    assert any(len(fo[x])==hub and fits(x) for x in range(len(e))),'no actual map realization of the symbolic self match'
for c in cases[1:-1]:geometric_audit(c)
# The new regression is an ambient partial-neighborhood match, not a self match.
inner_index=len(cases);cases.append(m.inner_root_case())
cases.append(m.rotated_root_case())
# Indexing is only a producer optimization: preserve the exact first witness.
g=m.module('guarded-bound-input')
entries=[(str(i),f(c)[0]) for i,c in enumerate(cases)]
indexed=g.QuizCatalog(entries)
for c in cases:
    _,hub,box,_=f(c)
    for b in (box,[(0,0)]*len(box),[(a,0) for a,_ in box]):
        assert g.propose_match(indexed,b,hub)==g.propose_match(entries,b,hub)

# Validate the new root identities independently on actual permutations. Only
# use complete cubic spoke orbits, as required by the geometric interface.
root_positions=set();root_degrees=set()
for name in ('cf002','cf003','cf006','cf110','cf111','cf328','cf472','cf473'):
    words=(ROOT/f'prover/four-color/data/{name}.config').read_text().split();k=int(words[2])
    qc,_=m.q.prepare(words[3+k:-1],list(map(int,words[3:3+k])))
    edge,node,face=f(f(qc)[0])[:3]
    def iterate(fn,n,x):
        for _ in range(n):x=fn[x]
        return x
    for x in range(len(edge)):
        start=node[x];orbit=[start];y=face[start]
        while y!=start:orbit.append(y);y=face[y]
        d=len(orbit)
        if not 5<=d<=8 or any(iterate(node,3,z)!=z for z in orbit):continue
        for j in range(2,d-1):
            y=iterate(face,j,start);kind=d-j+4
            mate=node[edge[node[node[x]]]] if j==d-2 else edge[iterate(face,j,start)]
            if kind==6:r=face[node[node[x]]]
            else:
                z=start
                for _ in range(kind-5):z=edge[node[z]]
                r=face[edge[z]]
            assert edge[y]==mate and node[edge[y]]==r
            root_positions.add(j+13);root_degrees.add(d)
assert root_positions==set(range(15,20)) and root_degrees=={5,6,7,8}


with tempfile.TemporaryDirectory(prefix='quiz-match-test-',dir=BASE) as tmp:
    d=Path(tmp);prefix=d/'case';inventory=None
    for c in cases:
        m.write(d/'input',[c]);run(tool+[d/'input',prefix])
        actual=json.loads(prefix.with_suffix('.json').read_text())['schema_count']
        # Native source reuse also has the fixed SC_CHECK -> quiz adapter.
        assert actual==(80 if direct else 65), ('fixed quiz schema inventory',actual)
        inv=prefix.with_suffix('.assumptions').read_bytes();assert b'checker-soundness' not in inv
        if inventory is None:inventory=inv
        assert inventory==inv
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d)
    bad=[]
    def corrupt(label,fn,base=0):
        c=f(copy.deepcopy(cases[base]));fn(c);bad.append((label,m.q.tup(*c)))
    corrupt('unknown degree is not exact 5',lambda c:c[2].__setitem__(6,(5,0)))
    corrupt('wrong degree',lambda c:c[2].__setitem__(6,(6,7)))
    corrupt('short box',lambda c:c[2].pop())
    corrupt('wrong hub',lambda c:c.__setitem__(1,6))
    corrupt('missing location',lambda c:c[3].pop())
    root=f(cases[0])[0];lr=f(root)[2]
    corrupt('invalid root location',lambda c:c[3].__setitem__(lr,(0,1)))
    corrupt('invalid location kind',lambda c:c[3].__setitem__(lr,(20,1)))
    corrupt('sector outside hub',lambda c:c[3].__setitem__(lr,(5,7)))
    corrupt('lost rotation',lambda c:c.__setitem__(2,c[2][-5:]+c[2][:-5]))
    def child(c):
        rows=f(c[0])[1];j=next(i for i,r in enumerate(rows) if f(r)[0]==1);k,i=c[3][j];c[3][j]=(k,(i+1)%c[1])
    corrupt('wrong child location',child)
    # A reflected traversal may not be asserted against the original source.
    original,_=m.q.prepare(program,indices)
    def wrong_orientation(c):
        qc=f(c[0]);qc[0]=f(original)[0];c[0]=m.q.tup(*qc)
    corrupt('reflected traversal with original source',wrong_orientation,7)
    qc,hub,box,locs=f(cases[inner_index]);lr,rr=f(qc)[2:]
    inner=lr if locs[lr][0]>=15 else rr;other=rr if inner==lr else lr
    corrupt('wrong inner root mate',lambda c:c[3].__setitem__(other,(4,c[3][other][1])),inner_index)
    corrupt('inner root beyond spoke',lambda c:c[3].__setitem__(inner,(19,c[3][inner][1])),inner_index)
    corrupt('inner root needs exact spoke',lambda c:c[2].__setitem__(5*((c[3][inner][1]-1)%hub),(5,0)),inner_index)
    corrupt('inner root wrong sector',lambda c:c[3].__setitem__(inner,(c[3][inner][0],(c[3][inner][1]+1)%hub)),inner_index)
    for label,c in bad:
        m.write(d/'input',[c]);r=subprocess.run(tool+[d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limit)
        assert r.returncode and b'quiz-match certificate rejected' in r.stderr,(label,r.stderr[-1500:])
print(('Direct: ' if direct else '')+f'Quiz matches: {len(cases)} cases, both checkers, direct map audits for LL/RR; {len(bad)} mutations rejected; fixed input-independent schemas')
