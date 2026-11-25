#!/usr/bin/env python3
"""Untrusted scoped proposals; labels identify bases, never accepted facts."""
import copy
import importlib.util
from pathlib import Path
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('presentation',HERE/'presentation-input.py');p=importlib.util.module_from_spec(spec);spec.loader.exec_module(p)
f=p.f;tup=p.tup

def split_box(box,cell,cut):
    q=list(box);r=list(box)
    q[cell]=p.g.p.meet(box[cell],(0,cut+1))
    r[cell]=p.g.p.meet(box[cell],(cut+1,0))
    return q,r

def scoped(case,base=None,high_first=False):
    """Expand reachable nodes into scopes, with first-child labels in siblings.

    A broader root base is permitted, but forced(base,current) then remains an
    explicit hypothesis. Choosing base=current yields the ordinary consumer.
    """
    hub,part,old,caps,matches=f(case)
    if base is None:base=p.g.lb.box(part)
    nodes=[]
    def visit(i,b,labels):
        box,kind,pivot,left,right=f(old[i])
        if kind==1:
            cell,cut=pivot;lo,hi=split_box(b,cell,cut)
            first,second=(right,left) if high_first else (left,right)
            fb,other=(hi,lo) if high_first else (lo,hi)
            left=visit(first,fb,labels)
            right=visit(second,b,[left]+labels)
            pivot=tup(cell,cut,int(high_first),other)
        j=len(nodes);nodes.append(tup(box,kind,pivot,left,right,b,list(labels)));return j
    visit(len(old)-1,base,[])
    return tup(hub,part,nodes,caps,matches,base)

def reuse_case():
    """Broader-base label plus a five-sector rotation; not a concrete alias.

    The first concrete branch fits a checked forbidden hubcap. Its published
    base only constrains hat1<=6; the second branch has hat1>=7 but hat6=5.
    Rotating by five sectors puts hat6 at hat1, allowing the scoped label.
    The broader root's forced-part hypothesis is retained in the conclusion.
    """
    source=p.sample_case();base=[(0,0)]*35
    c=f(scoped(source,base));row=f(c[2][1]);box=row[0]
    row[1]=4;row[2]=tup(0,box[25:]+box[:25],5)
    c[2][1]=tup(*row)
    return tup(*c)

def write(path,cases):
    path.write_text('MM4CT-SCOPED-PRESENTATION-1 '+str(len(cases))+'\n'+'\n'.join(p.g.p.encode(c) for c in cases)+'\n')

def mirror_case():
    c=f(reuse_case());row=f(c[2][1])
    _,part,_,_,_=f(p.sample_case())
    source=p.split_part(part,1,6)[1]
    # The mirror moves old hat6 to new hat3; rotate by two sectors.
    box=p.g.lb.box(p.g.lb.d.mirror(source));shift=2
    row[1]=5;row[2]=tup(0,box[5*shift:]+box[:5*shift],shift,source)
    c[2][1]=tup(*row)
    return tup(*c)

def closed_case(mirror=False):
    c=f(scoped(p.sample_case()));hub,part,nodes,caps,matches,base=c
    shift=2
    source=p.g.lb.d.rotate(part,hub-shift)
    if mirror:source=p.g.lb.d.mirror(source)
    box=p.g.lb.box(source)
    nodes.append(tup(box,7 if mirror else 6,tup(len(nodes)-1,base,shift,source),0,0,box,[]))
    return tup(hub,source,nodes,caps,matches,box)

def first_similar(catalog):
    """Close the actual first Similar to *L6_1[4] using its checked subtree.

    Here L6_1 itself has a closed concrete proof, so no open forced-part
    hypothesis is exported as a fact. Later labels may need scoped reuse.
    """
    source,stats=p.three_hubcaps(catalog)
    hub,part,nodes,caps,matches,base=f(scoped(source,high_first=True))
    current=copy.deepcopy(part)
    current[4][1][0]=(5,8)  # after the s[5]>7 branch is closed
    current[5][1][0]=(8,0)  # the first branch of Pcase: s[6]>7
    box=p.g.lb.box(current)
    transformed=p.g.lb.box(p.g.lb.d.rotate(p.g.lb.d.mirror(current),4))
    nodes.append(tup(box,7,tup(len(nodes)-1,transformed,4,current),0,0,box,[]))
    return tup(hub,current,nodes,caps,matches,box),stats
