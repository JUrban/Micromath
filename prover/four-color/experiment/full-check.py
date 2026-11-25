#!/usr/bin/env python3
"""Reconstruct every full-diagram theory input and independently check the
incremental RUP proofs of its learned families. No state enumeration is used.
The generic graph/Kempe argument is still a mathematical, not kernel, interface.
"""
import itertools
import json
from pathlib import Path
import subprocess
import sys
import time
sys.path.insert(0,str(Path(__file__).parent))
import importlib.util
spec=importlib.util.spec_from_file_location('survey',Path(__file__).with_name('symbolic-survey.py'))
survey=importlib.util.module_from_spec(spec);spec.loader.exec_module(survey)
ROOT=survey.ROOT;BASE=survey.BASE

class CNF:
    def __init__(self):self.n=0;self.cs=[]
    def var(self):self.n+=1;return self.n
    def add(self,c):self.cs.append(c)
    def bits(self,n):return [[self.var(),self.var()] for _ in range(n)]
    def parity(self,vs,p):
        for m in range(1<<len(vs)):
            if m.bit_count()%2!=p:self.add([-v if m>>i&1 else v for i,v in enumerate(vs)])
    def eq(self,bits):
        out=[]
        for b in bits:
            row=[]
            for c in range(4):
                e=self.var();row.append(e);ls=[v if c>>k&1 else -v for k,v in enumerate(b)]
                for l in ls:self.add([-e,l])
                self.add([e]+[-l for l in ls])
            out.append(row)
        return out
    def neq(self,a,b):
        for c in range(4):self.add([(-1 if c>>k&1 else 1)*v for k in range(2) for v in (a[k],b[k])])
    def ring(self,b,anchor=True):
        for i in range(len(b)):self.neq(b[i],b[(i+1)%len(b)])
        if anchor:
            for v in b[0]:self.add([-v])
    def symmetry(self,e):
        for i in range(len(e)):
            for c in range(1,4):self.add([-e[i][c]]+[e[j][c-1] for j in range(i)])

def outside(e,box):return [e[i][c] for i,m in enumerate(box) for c in range(4) if not(m>>c&1)]
def matching(r,fixed):
    f=CNF();b=f.bits(r);eq=f.eq(b);f.ring(b);inactive=[]
    for i in range(r):
        a=r-1-i;bb=(r-2-i)%r;d=[]
        for k in range(2):d.append(f.var());f.parity([d[-1],b[a][k],b[bb][k]],0)
        e=f.var();inactive.append(e);ls=[v if fixed>>k&1 else -v for k,v in enumerate(d)]
        for l in ls:f.add([-e,l])
        f.add([e]+[-l for l in ls])
    chords=[]
    for a in range(r):
        for b in range(a+1,r):
            e=f.var();chords.append((a,b,e));f.add([-e,-inactive[a]]);f.add([-e,-inactive[b]])
    for a in range(r):
        cl=[inactive[a]]+[e for u,v,e in chords if a in (u,v)];f.add(cl)
        for x,y in itertools.combinations(cl[1:],2):f.add([-x,-y])
    for (a,b,e),(c,d,h) in itertools.combinations(chords,2):
        if a<c<b<d or c<a<d<b:f.add([-e,-h])
    return f,eq,inactive,chords

def orbit(box):
    for p in itertools.permutations(range(4)):
        result=tuple(sum(1<<p[c] for c in range(4) if m>>c&1) for m in box)
        if result[0]&1:yield (1,)+result[1:]

def coverage_instance(r,delta,families,arguments):
    """Reconstruct a bounded SAT obligation from explicit switch arguments."""
    f,eq,inactive,chords=matching(r,delta)
    base_variables=f.n;selectors=[]
    for i,argument in enumerate(arguments):
        assert argument['delta']==delta
        box=argument['source_masks'];assert len(box)==r and box[0]==1
        assert all(1<=m<=15 for m in box)
        epoch=base_variables+2*i+1;selector=epoch+1;f.n=selector;selectors.append(selector)
        for witness in argument['switches']:
            ident=witness['target_family'];positions=witness['switched_trace_positions']
            assert 0<=ident<argument['family'] and len(set(positions))==len(positions)
            assert all(0<=v<r for v in positions)
            mask=sum(1<<v for v in positions);offset=0;pulled=[]
            for j in range(r):
                if j:offset^=delta if mask>>(r-1-j)&1 else 0
                pulled.append(sum(1<<c for c in range(4) if families[ident][j]>>(c^offset)&1))
            f.add([-epoch]+outside(eq,pulled)+[inactive[j] for j in positions]+
                  [e for a,b,e in chords if ((mask>>a)^(mask>>b))&1])
        for lit in [epoch]+[-v for v in outside(eq,box)]:f.add([-selector,lit])
    assert selectors;f.add(selectors)
    return f

def check_rup_stream(commands,trace):
    it=iter(open(commands));db={};original={};pending=None;derived=queries=0
    def take(op,c):
        row=next(it).split();assert row[0]==op and row[-1]=='0'
        assert set(map(int,row[1:-1]))==set(c),(op,row,c)
    for line in open(trace):
        w=line.split();op=w[0];xs=list(map(int,w[1:]));assert xs[-1]==0
        if op=='o':
            ident,restored=xs[:2];cl=xs[2:-1]
            if restored:assert set(original[ident])==set(cl)
            else:take('a',cl);original[ident]=cl
            db[ident]=cl
        elif op=='r':
            ident=xs[0];stop=xs.index(0,1);cl=xs[1:stop];hints=xs[stop+1:-1]
            assert all(h>0 for h in hints),'RAT not supported'
            values={};conflict=False
            for lit in cl:
                v=abs(lit);value=lit<0
                if v in values and values[v]!=value:conflict=True
                values[v]=value
            for h in hints:
                assert h in db,(ident,h)
                if conflict:continue
                c=db[h]
                if any(abs(l) in values and values[abs(l)]==(l>0) for l in c):continue
                unset={l for l in c if abs(l) not in values}
                if not unset:conflict=True
                else:
                    assert len(unset)==1,(ident,h,unset)
                    l=unset.pop();values[abs(l)]=l>0
            assert conflict,('not RUP',ident,cl,hints)
            db[ident]=cl;derived+=1
        elif op=='q':
            assert pending is None;pending=xs[:-1];take('q',pending)
        elif op=='u':
            assert pending is not None and len(xs)>1
            assert any(set(db[h])<=set(-l for l in pending) for h in xs[:-1])
            pending=None;queries+=1
        else:raise AssertionError(op)
    assert pending is None and next(it,None) is None
    return {'rup_additions':derived,'queries':queries,'trace_bytes':Path(trace).stat().st_size}

def prove_selected_queries(prefix,selectors):
    """Prove each selector false, then their disjunction false; ordinary LRAT.

    All input clauses are fixed before any query. Assumption conclusions are
    globally derived RUP clauses, not extra input assumptions in the export.
    """
    cnf=Path(str(prefix)+'.coverage.cnf');_,clauses=survey.check.read_cnf(cnf)
    commands=Path(str(prefix)+'.guided');trace=Path(str(prefix)+'.guided.rup')
    with commands.open('w') as out:
        for cl in clauses:out.write('a '+' '.join(map(str,cl))+' 0\n')
        for selector in selectors:out.write(f'q {selector} 0\n')
        out.write('q 0\n')
    survey.run([BASE/'incremental-rup',commands,trace])
    checked=check_rup_stream(commands,trace)
    mapping={};original=0;derived=len(clauses)
    with Path(str(prefix)+'.lrat').open('w') as out,trace.open() as source:
        for line in source:
            words=line.split();op=words[0];xs=list(map(int,words[1:]))
            if op=='o':
                ident,restored=xs[:2]
                if not restored:original+=1;mapping[ident]=original
                else:assert ident in mapping
            elif op=='r':
                ident=xs[0];stop=xs.index(0,1);cl=xs[1:stop];hints=xs[stop+1:-1]
                derived+=1
                out.write(' '.join(map(str,[derived,*cl,0,*[mapping[h] for h in hints],0]))+'\n')
                mapping[ident]=derived
    assert original==len(clauses)
    result=survey.check.check_lrat(cnf,Path(str(prefix)+'.lrat'))
    result['guided_queries']=checked['queries']
    commands.unlink();trace.unlink()
    return result

def audit(graph,seed,prefix,contract=(0,1),coverage=False,batch_checked=None):
    start=time.perf_counter();n,ring,edges=survey.check.read_graph(graph);r=len(ring)
    seeds=survey.check.check_cubes(graph,Path(str(seed)+'.cubes'),Path(str(seed)+'.coverage.cnf'))
    families=[];origins=[]
    for line in Path(str(prefix)+'.families').read_text().splitlines():
        ident,origin,*box=map(int,line.split());assert ident==len(families) and len(box)==r and all(1<=x<=15 for x in box)
        families.append(tuple(box));origins.append(origin)
    # Each added family must be a palette image of a seed or a derived region.
    roots={}
    for delta in (1,2,3):
        for line in open(str(prefix)+f'.q{delta}.events'):
            row=line.split()
            if row[0]=='family':
                ident=int(row[1]);assert ident not in roots;roots[ident]=(delta,tuple(map(int,row[2:])))
    # The first boundary vertex is the normalization anchor, not a restriction
    # introduced by a repair. Count support on the remaining r-1 vertices.
    from collections import Counter
    support=Counter(sum(mask!=15 for mask in box[1:]) for _,box in roots.values())
    singleton_sources=sum(all(mask.bit_count()==1 for mask in box) for _,box in roots.values())
    expected=[];seen=set()
    def add(box,origin):
        for b in orbit(box):
            if b not in seen:
                k=len(expected);assert families[k]==b and origins[k]==origin,(k,b,families[k]);seen.add(b);expected.append(b)
    for b in seeds:add(b,-1)
    while len(expected)<len(families):
        delta,b=roots.pop(len(expected));add(b,delta)
    assert not roots
    reports=[];arguments=[]
    for delta in (1,2,3):
        f,eq,inactive,chords=matching(r,delta)
        nv,base=survey.check.read_cnf(Path(str(prefix)+f'.q{delta}.base.cnf'));assert nv==f.n and base==f.cs
        commands=Path(str(prefix)+f'.q{delta}.audit');trace=Path(str(commands)+'.rup')
        known=switches=0;scoped=False;epoch=0;fresh=f.n
        coverage_clauses={};coverage_queries=[];argument=[]
        with commands.open('w') as o:
            def emit(op,cl):o.write(op+' '+' '.join(map(str,cl))+' 0\n')
            for cl in f.cs:emit('a',cl)
            for line in open(str(prefix)+f'.q{delta}.events'):
                row=line.split();kind=row[0];v=list(map(int,row[1:]))
                if kind=='scoped':
                    assert known==0 and not scoped and epoch==0;scoped=True
                elif kind=='begin':
                    assert scoped and not epoch;fresh+=1;epoch=fresh;argument=[];coverage_clauses[epoch]=[]
                elif kind=='end':
                    assert scoped and epoch;emit('a',[-epoch]);epoch=0
                elif kind=='known':
                    assert tuple(v)==families[known] and epoch==0;known+=1
                    if not scoped:emit('a',outside(eq,v))
                elif kind=='switch':
                    ident,mask=v;assert 0<=ident<known and 0<=mask<1<<r
                    off=[0]*r
                    for i in range(1,r):off[i]=off[i-1]^(delta if mask>>(r-1-i)&1 else 0)
                    pulled=[sum(1<<c for c in range(4) if families[ident][i]>>(c^off[i])&1) for i in range(r)]
                    cl=outside(eq,pulled)+[inactive[i] for i in range(r) if mask>>i&1]+[e for a,b,e in chords if ((mask>>a)^(mask>>b))&1]
                    assert not scoped or epoch
                    emitted=([-epoch] if scoped else [])+cl
                    emit('a',emitted);coverage_clauses.setdefault(epoch,[]).append(emitted);switches+=1
                    argument.append({'target_family':ident,'switched_trace_positions':[i for i in range(r) if mask>>i&1]})
                elif kind=='family':
                    ident,*box=v;assert ident==known and len(box)==r and box[0]==1
                    assert not scoped or epoch
                    query=([epoch] if scoped else [])+[-v for v in outside(eq,box)]
                    emit('q',query);coverage_queries.append(query)
                    arguments.append({'family':ident,'delta':delta,'source_masks':box,
                                      'switches':argument.copy()})
                else:raise AssertionError(kind)
        assert epoch==0
        result=json.loads(survey.run([BASE/'incremental-rup',commands,trace]))
        checked=check_rup_stream(commands,trace);assert checked['queries']==result['queries'] and checked['rup_additions']==result['rup_additions']
        checked['switch_conflicts']=switches;checked['delta']=delta;reports.append(checked)
        commands.unlink();trace.unlink()
        if coverage and coverage_queries:
            # Each selector asks for a counterexample to ONE recorded argument.
            # Other epochs can be false. Do NOT include the incremental -epoch
            # retirement clauses: they would make this check vacuous.
            checked['batch_LRAT']=[]
            for batch,start in enumerate(range(0,len(coverage_queries),16)):
                clauses=list(f.cs);selectors=[];variables=f.n
                for i,query in enumerate(coverage_queries[start:start+16]):
                    # Remap epochs and selectors densely; each local argument
                    # keeps only its own switch clauses and source assumptions.
                    old_epoch=query[0];epoch_var=f.n+2*i+1;selector=epoch_var+1
                    variables=selector;selectors.append(selector)
                    def remap(lit):
                        return (epoch_var if lit>0 else -epoch_var) if abs(lit)==old_epoch else lit
                    clauses.extend([[remap(lit) for lit in cl] for cl in coverage_clauses[old_epoch]])
                    clauses.extend([[-selector,remap(lit)] for lit in query])
                clauses.append(selectors)
                coverage_prefix=Path(str(prefix)+f'.q{delta}-checks-{batch}')
                Path(str(coverage_prefix)+'.coverage.cnf').write_text(
                    f'p cnf {variables} {len(clauses)}\n'+
                    '\n'.join(' '.join(map(str,cl))+' 0' for cl in clauses)+'\n')
                row=prove_selected_queries(coverage_prefix,selectors);row['batch']=batch
                row['cnf_bytes']=Path(str(coverage_prefix)+'.coverage.cnf').stat().st_size
                row['arguments']=len(coverage_queries[start:start+16])
                checked['batch_LRAT'].append(row)
                if batch_checked:batch_checked(coverage_prefix,delta,row)
                # Keep one coverage batch on disk, not one file per argument.
                for extension in ('.coverage.cnf','.lrat'):
                    Path(str(coverage_prefix)+extension).unlink()
    # Check that the final query really colors the contracted full diagram.
    f=CNF();ca,cb=contract
    meta=Path(str(prefix)+'.meta');metadata={};fixed_red=False
    if meta.exists():
        metadata=json.loads(meta.read_text());assert metadata['contract']==list(contract)
        fixed_red=metadata['fixed_red']
    all_eq=None
    if metadata.get('onehot'):
        assert not fixed_red
        all_eq=[]
        for v in range(n):
            row=[f.var() for _ in range(4)];all_eq.append(row);f.add(row)
            for c,d in itertools.combinations(row,2):f.add([-c,-d])
        for a,b in edges:
            for c in range(4):
                if {a,b}=={ca,cb}:
                    f.add([-all_eq[a][c],all_eq[b][c]]);f.add([all_eq[a][c],-all_eq[b][c]])
                else:f.add([-all_eq[a][c],-all_eq[b][c]])
        eq=[all_eq[v] for v in ring]
        order=list(dict.fromkeys([ca,cb]+ring+list(range(n))))
        f.symmetry([all_eq[v] for v in order])
    else:
        allbits=f.bits(n)
        for a,b in edges:
            if {a,b}!={ca,cb}:f.neq(allbits[a],allbits[b])
        for k in range(2):f.parity([allbits[ca][k],allbits[cb][k]],0)
        if fixed_red:
            for x in allbits[ca]:f.add([-x])
        bits=[allbits[v] for v in ring];f.ring(bits,not fixed_red)
        if metadata.get('all_color_indicators'):
            all_eq=f.eq(allbits);eq=[all_eq[v] for v in ring]
        else:eq=f.eq(bits)
        if fixed_red:
            for i in range(r):
                for c in range(2,4):f.add([-eq[i][c]]+[eq[j][c-1] for j in range(i)])
        else:f.symmetry(eq)
    if meta.exists() and metadata.get('lazy_families'):
        used=[]
        for line in Path(str(prefix)+'.used-families').read_text().splitlines():
            ident,shift=map(int,line.split());assert 0<=ident<len(families) and 0<=shift<4
            used.append((ident,shift))
        assert len(used)==len(set(used))
    else:used=[(i,s) for i in range(len(families)) for s in range(4 if fixed_red else 1)]
    for ident,shift in used:
        translated=[sum(1<<(c^shift) for c in range(4) if mask>>c&1) for mask in families[ident]]
        f.add(outside(eq,translated))
    sep_path=Path(str(prefix)+'.separations');separation_count=0
    if sep_path.exists():
        assert all_eq is not None
        palette=False
        for line in sep_path.read_text().splitlines():
            if line=='palette':
                assert metadata.get('onehot') and not fixed_red;palette=True;continue
            if palette:root,source,color,*cut=map(int,line.split())
            else:root,color,*cut=map(int,line.split());source=0
            assert palette or fixed_red
            assert cut.pop()==-1
            assert root in contract and source in range(4) and color in range(4) and color!=source and len(cut)==len(set(cut)) and all(0<=v<n for v in cut)
            assert root not in cut
            reached={root};todo=[root]
            for v in todo:
                for a,b in edges:
                    if {a,b}=={ca,cb}:continue
                    if v not in (a,b):continue
                    w=b if v==a else a
                    if w not in cut and w not in reached:reached.add(w);todo.append(w)
            assert (cb if root==ca else ca) not in reached and not (set(ring)&reached),'cut fails to block exterior connections'
            f.add(([-all_eq[root][source]] if palette else [])+[all_eq[v][c] for v in cut for c in (source,color)]);separation_count+=1
    nv,cs=survey.check.read_cnf(Path(str(prefix)+'.coverage.cnf'))
    assert nv==f.n and Counter(map(tuple,cs))==Counter(map(tuple,f.cs))
    # Preserve actual arguments rather than a survivor table. Palette aliases
    # are checked above; switch targets always precede the source family.
    certificate={'format':'FC-WITNESS-ARGUMENTS-1','vertices':n,'ring':ring,
                 'edges':edges,'contract':contract,
                 'seed_witnesses':Path(str(seed)+'.cubes').read_text(),
                 'families':[{'masks':b,'origin':o} for b,o in zip(families,origins)],
                 'arguments':arguments,
                 'separator_witnesses':sep_path.read_text() if sep_path.exists() else '',
                 'used_family_clauses':used,
                 'scope':'Host-audited witnesses and SAT coverage; generic graph/Kempe semantics remain to be proved in Micromath.'}
    Path(str(prefix)+'.witnesses.json').write_text(json.dumps(certificate,separators=(',',':'))+'\n')
    return {'families':len(families),'separations':separation_count,'matching_proofs':reports,
            'repair_restricted_vertices':dict(sorted(support.items())),
            'repair_singleton_sources':singleton_sources,'seconds':time.perf_counter()-start}

if __name__=='__main__':
    print(json.dumps(audit(Path(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3])),indent=2))
