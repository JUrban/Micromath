#!/usr/bin/env python3
"""Untrusted configuration quiz compiler and explicit traversal witnesses.

Compilation follows cfquiz.v (Microsoft/Inria, CeCILL-B; see ../data/NOTICE.md).
The kernel checks the resulting tree against the actual dart tables; neither
this compiler nor its choice of root is evidence.
"""
import argparse
import importlib.util
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
s=module('structure-input')
def tup(*xs):
    out=0
    for x in reversed(xs):out=(x,out)
    return out

# None is Qask0. Nonempty questions: (tag,arity,left,right).
def q(tag,a,l=None,r=None):return tag,a,l,r
def compile_quiz(program,ring_size):
    qs=[(False,0,None)]*ring_size
    for op in program:
        if op not in ('H','Y'):
            k=int(op)%len(qs);qs=qs[-k:]+qs[:-k] if k else qs;continue
        if len(qs)<3:raise ValueError('short compiler perimeter')
        (k1,a1,q1),(k2,a2,q2),(k3,a3,q3)=qs[:3]
        if op=='Y':
            if k2:
                a=a2+2
                if not 5<=a<=8:raise ValueError('small arity')
                v=q(4,a,q2,q1) if q1 and q2 else q(3,a,None,q1) if q1 else q(2,a,q2) if q2 else q(1,a)
            else:
                if not 3<=a2+2<=6:raise ValueError('ring arity')
                if q1 is None and q2 is None:v=None
                elif q2 is None and q1[0]==3:v=q(6,q1[1],None,q1[3])
                elif q1 is None and q2[0]==2:v=q(5,q2[1],q2[2])
                else:raise ValueError('unsupported Y articulation')
            qs=[(k1,a1+1,v),(k3,a3+1,q3)]+qs[3:]
        else:
            if k2:
                a=a2+3
                if not 5<=a<=8:raise ValueError('small H arity')
                if q1 is None and q2 is None:
                    v1,v2=(q(1,a),None) if k1 else (None,q(1,a))
                elif q1 is None:v1,v2=None,q(2,a,q2)
                elif q2 is None:v1,v2=q(3,a,None,q1),None
                else:raise ValueError('unsupported H articulation')
            else:
                if not 3<=a2+3<=6 or q1 or q2:raise ValueError('H ring')
                v1,v2=q1,q2
            qs=[(k1,a1+1,v1),(True,1,v2),(k3,a3+1,q3)]+qs[3:]
    if len(qs)<2:raise ValueError('compiler root')
    (k1,a1,q1),(k2,a2,q2)=qs[:2]
    if not k1 or not k2 or not 5<=a1+1<=11 or not 5<=a2+1<=8:raise ValueError('root arities')
    return q(3,a1+1,None,q2),q(3,a2+1,None,q1)

def traversal(m,quiz,root):
    e,n=m['edge'],m['node'];rows=[]
    def L(x):return n[e[n[x]]]
    def R(x):return n[e[x]]
    def visit(t,x):
        if t is None:
            i=len(rows);rows.append([0,0,0,0,x,x]);return i
        tag,a,l,r=t
        li=visit(l,L(L(x)) if tag==5 else L(x)) if tag in (2,4,5) else 0
        ri=visit(r,R(R(x)) if tag==6 else R(x)) if tag in (3,4,6) else 0
        v=e[n[L(x)]] if tag==5 else R(x) if tag==6 else x
        i=len(rows);rows.append([tag,a,li,ri,x,v]);return i
    a=visit(quiz[0],root);b=visit(quiz[1],e[root])
    return rows,a,b

def flip_question(t):
    if t is None:return None
    tag,a,l,r=t
    return q({1:1,2:3,3:2,4:4,5:6,6:5}[tag],a,flip_question(r),flip_question(l))

def reflect_graph(g):
    """Reverse orientation, preserving face sets and the underlying graph.

    With permutation composition read right-to-left, F'=F^-1 and
    N'=E N^-1 E. The outer node becomes E(reverse(ring)). The resulting map
    receives its own structural witnesses. Consumers retain its separate
    exclusion premise until a checked reflection certificate transports the
    original exclusion; this host transformation alone supplies no theorem.
    """
    m=g['dart_map'];e=m['edge'];n=m['node'];f=m['face']
    def inverse(p):
        out=[0]*len(p)
        for x,y in enumerate(p):out[y]=x
        return out
    ni=inverse(n);ring=[e[x] for x in reversed(m['ring'])]
    face=inverse(f);labels,_=s.source.maps.cycles(face)
    return {**g,'ring':[labels[x] for x in ring],
            'dart_map':{**m,'node':[e[ni[e[x]]] for x in range(len(e))],
                        'face':face,'ring':ring}}

def prepare(program,indices,*,mirror=False):
    g=s.source.maps.configuration(program,indices,with_map=True)
    m=g['dart_map'];quiz=compile_quiz(program,len(m['ring']))
    if mirror:
        g=reflect_graph(g);m=g['dart_map'];a,b=quiz
        quiz=q(3,a[1],None,flip_question(b[3])),q(3,b[1],None,flip_question(a[3]))
    fo=s.orbits(m['face']);kernel={row[0] for row in fo}-{fo[x][0] for x in m['ring']}
    for root in range(len(m['edge'])):
        rows,a,b=traversal(m,quiz,root)
        if rows[a][0]!=3 or rows[b][0]!=3:continue
        visits=[fo[r[5]][0] for r in rows if r[0]]
        if len(visits)==len(kernel) and set(visits)==kernel and all(not r[0] or len(fo[r[5]])==r[1] for r in rows):
            return tup(s.source_tuple(s.witnesses(g)),[tup(*r) for r in rows],a,b),{'questions':len(rows),'root':root,'darts':len(fo),'tags':sorted({r[0] for r in rows}),'reflected':mirror}
    raise ValueError('compiled quiz does not cover configuration kernel')

def rotated_quizzes(c):
    """Alternative triangle roots (quiztree.v:store_qz/quiz3/fitqz_rot).

    These are proposals, not an equivalence proof. Each returned traversal is
    checked against the SAME source map by QZ_CHECK, including exact kernel
    coverage. Keep ordinary quizzes first so existing matches remain stable.
    """
    def fields(v):
        out=[]
        while isinstance(v,tuple):out.append(v[0]);v=v[1]
        if v!=0:raise ValueError('tuple terminator')
        return out
    structure,rows,lr,rr=fields(c);rows=[fields(r) for r in rows]
    edge,node,face=fields(structure)[:3]
    def tree(i):
        tag,a,l,r,*_=rows[i]
        return q(tag,a,tree(l) if tag in (2,4,5) else None,
                 tree(r) if tag in (3,4,6) else None) if tag else None
    a,b=tree(lr),tree(rr);x,y=a[3],b[3];root=rows[lr][4]
    triples=[]
    if x and x[0] in (1,2,3,4):
        triples.append(((a[1],b[1],x[1],x[2],y,x[3]),root))
    if y and y[0] in (1,2,3,4):
        inverse=[0]*len(face)
        for i,j in enumerate(face):inverse[j]=i
        triples.append(((a[1],y[1],b[1],x,y[3],y[2]),inverse[root]))
    seen={(a,b)}
    for t,root in triples:
        for _ in range(3):
            a,b,c,u,v,w=t
            # Use the smallest equivalent constructor; do not add empty rows.
            branch=q(4,c,u,w) if u and w else q(2,c,u) if u else q(3,c,None,w) if w else q(1,c)
            quiz=q(3,a,None,branch),q(3,b,None,v)
            if quiz not in seen:
                seen.add(quiz)
                rs,l,r=traversal(dict(edge=edge,node=node),quiz,root)
                yield tup(structure,[tup(*row) for row in rs],l,r)
            t=c,a,b,w,u,v;root=edge[face[root]]

def write(path,cases):path.write_text('MM4CT-QUIZ-1 '+str(len(cases))+'\n'+'\n'.join(s.encode(c) for c in cases)+'\n')
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('name');p.add_argument('output',type=Path)
    p.add_argument('--catalog',type=Path,default=ROOT/'build/four-color/reference/configurations.v')
    p.add_argument('--mirror',action='store_true',help='Check the reflected map as a separate structural source');a=p.parse_args()
    _,program,indices=next(x for x in s.source.inputs.read_catalog(a.catalog) if x[0]==a.name)
    c,info=prepare(program,indices,mirror=a.mirror);a.output.parent.mkdir(parents=True,exist_ok=True);write(a.output,[c]);print(a.name,info)
if __name__=='__main__':main()
