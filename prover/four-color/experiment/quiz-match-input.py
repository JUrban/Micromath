#!/usr/bin/env python3
"""Propose exact-arity zipper matches. Every location is rechecked in uM.

Navigation is adapted from redpart.v (Microsoft/Inria, CeCILL-B; NOTICE.md).
This deliberately incomplete search does not guess top arities or split ranges.
"""
import argparse
import importlib.util
import os
from pathlib import Path
HERE=Path(__file__).resolve().parent
def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
q=module('quiz-input');lb=module('local-bound-input')
def fields(x):
    out=[]
    while isinstance(x,tuple):out.append(x[0]);x=x[1]
    if x!=0:raise ValueError('tuple terminator')
    return out
def arity(r):return r[0] if r[1]==r[0]+1 else 0
def inner_spoke(box,n,z):
    k,i=z;d=arity(box[5*((i-1)%n)]);j=k-13
    return d if 15<=k<=19 and 5<=d<=8 and 2<=j<=d-2 else 0

def root_pairs(box,n,*,extended=True):
    # Preserve old witnesses where possible; new candidates are a second pass.
    for i in range(n):
        yield from [((3,i),(5,i)),((5,i),(3,i)),((1,i),(2,(i+1)%n)),((2,(i+1)%n),(1,i))]
    if extended:
        for i in range(n):
            d=arity(box[5*((i-1)%n)])
            if 5<=d<=8:
                for j in range(2,d-1):
                    a=(j+13,i);b=(4 if j==d-2 else j+9,i)
                    yield a,b
                    yield b,a

def step(box,n,z,left):
    k,i=z
    if k>=15:
        d=inner_spoke(box,n,z)
        return (d-(k-13)+4,i) if d and not left else (0,i)
    def fan(j,base):
        degree=arity(box[5*(j%n)])
        return base+degree-5 if 5<=degree<=8 else 0
    # Do not inspect fan degrees for the constant transitions. Besides avoiding
    # work, this gives a precise read footprint for a successful quiz witness.
    if left and k==4:return fan(i,7),(i+1)%n
    if (left and k==5) or (not left and k==4):return fan(i-1,11),i
    if not left and k==6:return fan(i,7),(i+1)%n
    if left:table={1:(2,i-1),2:(4,i),3:(3,i+1),6:(1,i),7:(6,i),8:(7,i),9:(8,i),10:(9,i)}
    else:table={1:(3,i+1),2:(2,i-1),3:(4,i),5:(1,i),11:(5,i-1),12:(11,i),13:(12,i),14:(13,i)}
    a,b=table.get(k,(0,i));return a,b%n
def degree(box,n,z):
    k,i=z
    def cell(j,c):return box[5*(j%n)+c]
    if k>=15:return inner_spoke(box,n,z)
    if k==1:return n
    if k in (2,5):return arity(cell(i-1,0))
    if k in (3,6):return arity(cell(i,0))
    if k in (4,7):return arity(cell(i,1))
    if k==11:return arity(cell(i-1,1))
    f=arity(cell(i-1,0))-5
    if k in (8,9,10) and 0<=k-8<f<4:return arity(cell(i-1,1+f-(k-8)))
    if k in (12,13,14) and 0<=k-12<f<4:return arity(cell(i-1,k-10))
    return 0
def prepare_match(c):
    _,nodes,lr,rr=fields(c)
    return tuple(tuple(fields(x)) for x in nodes),lr,rr

def match_navigation(box,n):
    """One immutable box's navigation, shared across candidate quizzes."""
    degrees={};steps={}
    def at(z):
        if z not in degrees:degrees[z]=degree(box,n,z)
        return degrees[z]
    def move(z,left):
        key=z,left
        if key not in steps:steps[key]=step(box,n,z,left)
        return steps[key]
    return at,move

def compact_match(c,box,n,locs,prepared):
    """Forget degrees not read by this witness, never by all possible matches.

    This only proposes a more general box. The Micromath quiz checker still
    verifies it, and the local bound proves containment in that actual box.
    """
    _,lr,rr=prepared;roots=(locs[lr],locs[rr]);used=set()
    class Observed:
        def __getitem__(self,i):used.add(i);return box[i]
    observed=Observed()
    # The root-edge check has its own degree dependency for inner spokes.
    for z in roots:
        if z[0]>=15:inner_spoke(observed,n,z)
    replay=propose(c,observed,n,roots=[roots],prepared=prepared,compact=False)
    if fields(replay)[3]!=locs:raise ValueError('quiz footprint changed locations')
    sparse=[r if i in used else (0,0) for i,r in enumerate(box)]
    checked=propose(c,sparse,n,roots=[roots],prepared=prepared,compact=False)
    if fields(checked)[3]!=locs:raise ValueError('compacted quiz changed locations')
    return checked

def propose(c,box,n,*,roots=None,prepared=None,navigation=None,compact=None):
    if compact is None:compact=bool(os.getenv('MM4CT_SPARSE_MATCHES'))
    rows,lr,rr=prepare_match(c) if prepared is None else prepared
    at,move=navigation if navigation is not None else (lambda z:degree(box,n,z),lambda z,left:step(box,n,z,left))
    def visit(j,z,locs):
        tag,a,l,r,_,_=rows[j];locs[j]=z
        if tag==0:return True
        check=move(z,tag==5) if tag in (5,6) else z
        if at(check)!=a:return False
        if tag in (2,4,5) and not visit(l,move(check if tag==5 else z,True),locs):return False
        if tag in (3,4,6) and not visit(r,move(check if tag==6 else z,False),locs):return False
        return True
    candidates=root_pairs(box,n) if roots is None else roots
    for roots in candidates:
        locs=[None]*len(rows)
        if visit(lr,roots[0],locs) and visit(rr,roots[1],locs):
            if any(x is None for x in locs):raise ValueError('unreachable quiz node')
            if compact:
                return compact_match(c,box,n,locs,(rows,lr,rr))
            return q.tup(c,n,box,locs)
    raise ValueError('no exact-arity match in supported root locations')
def first_case():
    words=(q.ROOT/'prover/four-color/data/cf001.config').read_text().split();k=int(words[2])
    c,_=q.prepare(words[3+k:-1],list(map(int,words[3:3+k])))
    box=lb.box(lb.first_part())
    # The unique still-open branch of site 2 <=5: hats 2 and 3 forced to 5.
    # Does NOT itself certify the bound's other branches or their coverage.
    box[6]=(5,6);box[11]=(5,6)
    return propose(c,box,7)
def inner_root_case(*,compact=None):
    """Former open leaf, present7 line 290 sites [2,4] <=6.
    Reflected cf002 fits a spoke/hat edge, without any extra range split.
    """
    words=(q.ROOT/'prover/four-color/data/cf002.config').read_text().split();k=int(words[2])
    c,_=q.prepare(words[3+k:-1],list(map(int,words[3:3+k])),mirror=True)
    free=(0,0)
    rows=[[(5,6),(6,0),free,free,free],[(5,6),(5,6),free,free,free],
          [(5,6),(6,7),free,free,free],[(6,7),(6,7),free,free,free],
          [(7,8),(5,6),(6,0),(5,0),free],[(7,8),(5,0),(5,0),(6,0),free],
          [(6,7),(5,6),free,free,free]]
    return propose(c,[r for row in rows for r in row],7,compact=compact)

def rotated_root_case():
    """Other formerly open bound at present7:290, sites [4,7] <=3."""
    box=fields(inner_root_case(compact=False))[2]
    for i in (0,1):box[5*i+1]=(6,7)
    words=(q.ROOT/'prover/four-color/data/cf005.config').read_text().split();k=int(words[2])
    c,_=q.prepare(words[3+k:-1],list(map(int,words[3:3+k])))
    return propose(next(q.rotated_quizzes(c)),box,7)

def self_case(c):
    """Search around actual source-map darts; useful for articulation tests."""
    fs=fields(fields(c)[0]);edge,node,face=fs[:3];orbits=fs[7]
    for anchor in range(len(edge)):
        hub=len(orbits[anchor])
        if hub<5:continue
        box=[];x=anchor
        for _ in range(hub):
            y=edge[x];locations=[y]
            for j in range(1,6):
                y=face[y]
                if j>=2:locations.append(edge[y])
            box.extend((len(orbits[z]),len(orbits[z])+1) for z in locations);x=face[x]
        try:return propose(c,box,hub)
        except ValueError:pass
    raise ValueError('no supported self match')
def write(path,cases):path.write_text('MM4CT-QUIZ-MATCH-1 '+str(len(cases))+'\n'+'\n'.join(q.s.encode(c) for c in cases)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();a.output.parent.mkdir(parents=True,exist_ok=True);write(a.output,[first_case()])
