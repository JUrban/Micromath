#!/usr/bin/env python3
"""Propose complementary postorder subtrees; no host result is proof evidence."""
import argparse
import copy
import importlib.util
import json
from pathlib import Path
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('ha',HERE/'hubcap-assembly-input.py');ha=importlib.util.module_from_spec(spec);spec.loader.exec_module(ha)
g=ha.g;ROOT=g.ROOT;f=g.qm.fields;tup=g.p.tup

def split_part(part,cell,cut):
    # These trials split active spokes/hats. Fan constructor refinement and
    # reference forced-part labels are not implemented by this operation.
    sector,field=divmod(cell,5)
    if field>1:raise ValueError('fan refinement not implemented')
    lo=copy.deepcopy(part);hi=copy.deepcopy(part)
    a,b=part[sector][1][field]
    lo[sector][1][field]=(a,min(b,cut+1) if b else cut+1)
    hi[sector][1][field]=(max(a,cut+1),b)
    return lo,hi

def sample_case():
    cap=ha.sample_case();part=cap[1][0];cell,cut=1,6
    lo,hi=split_part(part,cell,cut)
    nodes=[tup(g.lb.box(lo),0,0,0,0),tup(g.lb.box(hi),0,0,0,0),
           tup(g.lb.box(part),1,(cell,cut),0,1)]
    return tup(7,part,nodes,[cap],[])

def match_case():
    # Direct reducible leaves from the already checked cf024/cf119 range case.
    (local,matches),_=g.range_case();data=f(local);box=g.lb.box(data[1]);lo=list(box);hi=list(box)
    lo[1]=(5,6);hi[1]=(6,7)
    nodes=[tup(lo,2,0,0,0),tup(hi,2,1,0,0),tup(box,1,(1,5),0,1)]
    return tup(7,data[1],nodes,[],matches)

def reference_case(catalog):
    path=ROOT/'prover/four-color/data/present7-s6-subtree.json';spec=json.loads(path.read_text())
    n=spec['hub'];part=[g.lb.d.sector() for _ in range(n)]
    for kind,j,sign,cut in spec['root_constraints']:
        cell=5*(j-1)+{'s':0,'h':1}[kind]
        low,high=split_part(part,cell,cut);part=low if sign=='<=' else high
    kind,j,cut=spec['split'];cell=5*(j-1)+{'s':0,'h':1}[kind]
    low,high=split_part(part,cell,cut)
    quizzes=g.catalog_quizzes(catalog)
    rules,names=g.lb.d.load_catalog(ROOT/'definitions/four-color/discharge-catalog.c');full=g.lb.d.symmetrize([rules[name] for name in names])
    caps=[];stats=[]
    for side,p in [('low',low),('high',high)]:
        rows=[];bounds=[];local_stats=[]
        for positions,b in spec[side+'_hubcap']:
            sites=[i-1 for i in positions];rows.append((sites,(2,(max(b,0),max(-b,0)))))
            c,info=g.search(p,sites,b,full,quizzes,split_ranges=True)
            bounds.append(c);local_stats.append(info)
        caps.append(((n,rows),(p,bounds)));stats.append({'side':side,'bounds':local_stats})
    nodes=[tup(g.lb.box(low),0,0,0,0),tup(g.lb.box(high),0,1,0,0),
           tup(g.lb.box(part),1,(cell,cut),0,1)]
    return tup(n,part,nodes,caps,[]),stats

def three_hubcaps(catalog):
    """The enclosing s[4]>7 split, including the previously checked first cap."""
    sub,stats=reference_case(catalog);n,part,nodes,caps,matches=f(sub)
    first,first_stats=ha.first_case(catalog)
    caps.append(first)
    high_index=len(nodes);nodes.append(tup(g.lb.box(first[1][0]),0,len(caps)-1,0,0))
    part=copy.deepcopy(part);part[3][1][0]=(7,0)
    nodes.append(tup(g.lb.box(part),1,(15,7),high_index-1,high_index))
    stats.append({'side':'s4>7','bounds':first_stats})
    return tup(n,part,nodes,caps,matches),stats

def write(path,cases):
    path.write_text('UM4CT-PRESENTATION-1 '+str(len(cases))+'\n'+'\n'.join(g.p.encode(c) for c in cases)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path)
    modes=p.add_mutually_exclusive_group();modes.add_argument('--sample',action='store_true');modes.add_argument('--three-hubcaps',action='store_true')
    p.add_argument('--catalog',type=Path,default=ROOT/'build/four-color/reference/configurations.v');a=p.parse_args()
    c=sample_case() if a.sample else (three_hubcaps(a.catalog) if a.three_hubcaps else reference_case(a.catalog))[0]
    a.output.parent.mkdir(parents=True,exist_ok=True);write(a.output,[c])
