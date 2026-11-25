#!/usr/bin/env python3
"""Independent checks for symbolic four-color SAT experiments (not kernel proofs).
Checks projected coloring families / switch witnesses and regenerates their CNF.
The RUP LRAT checker establishes the resulting propositional consequence.
"""
from pathlib import Path

def read_graph(path):
    xs=Path(path).read_text().split();assert xs[:2]==['FC-GRAPH','1']
    n,r,m=map(int,xs[2:5]);data=list(map(int,xs[5:]));assert len(data)==r+2*m
    return n,data[:r],list(zip(data[r::2],data[r+1::2]))

def read_cnf(path):
    clauses=[];nv=nc=None
    for line in Path(path).read_text().splitlines():
        if line.startswith('c') or not line.strip():continue
        if line.startswith('p'):
            _,fmt,nv,nc=line.split();assert fmt=='cnf';nv,nc=int(nv),int(nc);continue
        a=list(map(int,line.split()));assert a[-1]==0 and all(a[:-1]);clauses.append(a[:-1])
    assert len(clauses)==nc and all(abs(x)<=nv for c in clauses for x in c)
    return nv,clauses

def check_lrat(cnf,path):
    _,initial=read_cnf(cnf);db={i+1:c for i,c in enumerate(initial)};last=len(initial);additions=0;final=None
    for line in open(path):
        words=line.split();assert words
        if words[1]=='d':
            assert words[-1]=='0'
            for k in map(int,words[2:-1]):db.pop(k,None)
            continue
        a=list(map(int,words));i=a[0];assert i>last and a[-1]==0;last=i
        stop=a.index(0,1);cl=a[1:stop];hints=a[stop+1:-1];assert all(h>0 for h in hints),'RAT/extension step not supported here'
        values={};conflict=False
        for lit in cl:
            v=abs(lit);val=lit<0
            if v in values and values[v]!=val:conflict=True
            values[v]=val
        for hint in hints:
            assert hint in db
            if conflict:continue
            c=db[hint]
            if any(values.get(abs(l))==(l>0) for l in c if abs(l) in values):continue
            missing=set(l for l in c if abs(l) not in values)
            if not missing:conflict=True
            else:
                assert len(missing)==1,(i,hint,missing)
                lit=missing.pop();values[abs(lit)]=lit>0
        assert conflict,('not RUP',i)
        db[i]=cl;additions+=1;final=cl
    # An input empty clause already is a contradiction; CaDiCaL may emit no
    # additions in that case. All supplied additions still require valid RUP.
    assert final==[] or [] in initial,'no final contradiction'
    return {'rup_additions':additions,'bytes':Path(path).stat().st_size}

def check_cubes(graph,cubes,cnf):
    n,ring,edges=read_graph(graph);rows=Path(cubes).read_text().splitlines()
    magic,version,nn,rr,sym=rows[0].split();assert (magic,version,int(nn),int(rr))==('FC-CUBES','1',n,len(ring));sym=int(sym);assert sym in (0,1)
    inside=[v for v in range(n) if v not in ring];pos={v:i for i,v in enumerate(ring)};clauses=[]
    bit=lambda v,b:2*v+b+1
    eq=lambda v,c:2*n+4*v+c+1
    for a,b in edges:
        for c in range(4):clauses.append([(-1 if c>>k&1 else 1)*bit(v,k) for k in range(2) for v in (a,b)])
    for v in range(n):
        for c in range(4):
            conditions=[bit(v,k)*(1 if c>>k&1 else -1) for k in range(2)]
            clauses.extend([[-eq(v,c),lit] for lit in conditions]);clauses.append([eq(v,c)]+[-lit for lit in conditions])
    if sym:
        order=ring+inside
        for i,v in enumerate(order):
            for c in (1,2,3):clauses.append([-eq(v,c)]+[eq(u,c-1) for u in order[:i]])
    boxes=[]
    for row in rows[1:]:
        left,right=row.split('|');w=left.split();assert w[0]=='cube';colors=list(map(int,w[1:]));allowed=list(map(int,right.split()))
        assert len(colors)==len(inside) and all(0<=c<4 for c in colors)
        color=dict(zip(inside,colors));actual=[15]*len(ring)
        for a,b in edges:
            if a in color and b in color:assert color[a]!=color[b]
            if a in color and b in pos:actual[pos[b]]&=~(1<<color[a])
            if b in color and a in pos:actual[pos[a]]&=~(1<<color[b])
        assert actual==allowed
        clauses.append([eq(v,c) for i,v in enumerate(ring) for c in range(4) if not (allowed[i]>>c&1)])
        boxes.append(allowed)
    assert read_cnf(cnf)==(6*n,clauses)
    return boxes

def check_kempe(graph,witness,cnf):
    n,ring,edges=read_graph(graph);lines=Path(witness).read_text().splitlines();header=lines[0].split()
    assert header[0]=='FC-SYMBOLIC' and header[1] in ('1','2')
    version=int(header[1]);mode='cut' if version==1 else header.pop(2)
    assert mode in ('cut','trim','short','prime')
    r,nn,fixed=int(header[2]),int(header[3]),int(header[4]);source=list(map(int,header[5]))
    assert r==len(ring) and nn==n and len(source)==r and 1<=fixed<=3
    trace=[source[r-1-i]^source[(r-2-i)%r] for i in range(r)];assert all(trace)
    active=[i for i in range(r) if trace[i]!=fixed];assert len(active)%2==0
    chords=[(a,b) for i,a in enumerate(active) for j,b in enumerate(active) if i<j and (j-i)%2]
    clauses=[]
    for v in active:
        incident=[i+1 for i,e in enumerate(chords) if v in e];clauses.append(incident)
        clauses.extend([[-a,-b] for i,a in enumerate(incident) for b in incident[i+1:]])
    for i,(a,b) in enumerate(chords):
        for j,(c,d) in enumerate(chords[i+1:],i+1):
            if a<c<b<d or c<a<d<b:clauses.append([-i-1,-j-1])
    # Independent exhaustive semantic audit only, never called by the producer.
    # Enumerate arbitrary pairings and reject crossings rather than reproduce
    # the producer's smaller-side recurrence or SAT core reduction.
    def pairings(items):
        if not items:yield ();return
        a,*rest=items
        for b in rest:
            for tail in pairings([v for v in rest if v!=b]):
                p=((a,b),)+tail
                if not any(x<u<y<v or u<x<v<y for x,y in p for u,v in p):yield p
    matchings=[set(chords.index(e)+1 for e in p) for p in pairings(active)]
    masks=[];at=1
    while at<len(lines):
        w=lines[at].split();at+=1
        assert w[0]=='cover';mask=int(w[1]);color=list(map(int,w[2:]));assert 0<=mask<1<<r and len(color)==n and all(0<=c<4 for c in color)
        assert all(color[a]!=color[b] for a,b in edges)
        for i in range(r):
            assert trace[i]!=fixed or not (mask>>i&1)
            assert color[ring[r-1-i]]^color[ring[(r-2-i)%r]] == trace[i]^(fixed if mask>>i&1 else 0)
        cut=[i+1 for i,(a,b) in enumerate(chords) if (mask>>a&1)!=(mask>>b&1)]
        if version==1:blocks=[cut]
        else:
            blocks=[]
            while at<len(lines) and lines[at]!='end':
                w=lines[at].split();at+=1;assert w[0]=='block' and w[-1]=='0'
                c=list(map(int,w[1:-1]));assert all(0<abs(v)<=len(chords) for v in c)
                assert len(set(c))==len(c);blocks.append(c)
            assert at<len(lines) and lines[at]=='end';at+=1;assert blocks
            if mode=='cut':assert blocks==[cut]
            elif mode=='trim':assert len(blocks)==1 and set(blocks[0]).issubset(cut)
            else:assert all(v<0 for c in blocks for v in c)
        for matching in matchings:
            original=bool(matching.intersection(cut))
            reduced=all(any((v in matching) if v>0 else (-v not in matching) for v in c) for c in blocks)
            assert original==reduced,('inequivalent conflict',mask,blocks,matching)
        clauses.extend(blocks);masks.append(mask)
    assert read_cnf(cnf)==(len(chords),clauses)
    return active,masks
