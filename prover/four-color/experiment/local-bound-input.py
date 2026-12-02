#!/usr/bin/env python3
"""Propose complete degree-box search DAGs. No admitted reducibility leaves."""
import importlib.util
from collections import OrderedDict
from pathlib import Path
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('di',HERE/'discharge-input.py');d=importlib.util.module_from_spec(spec);spec.loader.exec_module(d)
p=d.p
_host_spec=importlib.util.spec_from_file_location('bound_host',HERE/'host-preparation.py')
_host=importlib.util.module_from_spec(_host_spec);_host_spec.loader.exec_module(_host)
_native=_host.load()
class OpenBranch(ValueError):
    def __init__(self,message,*,box=None,excluded=None):
        super().__init__(message)
        # Diagnostic data only. Never serialized as a successful certificate.
        self.box=None if box is None else list(box)
        self.excluded=None if excluded is None else list(excluded)

def box(part):return [r for t,fs in part for r in fs[:2]+fs[2:2+t]+[(0,0)]*(3-t)]
def subset(a,b):return len(a)>=len(b) and all(p.subset(x,y) for x,y in zip(a,b))
def disjoint(a,b):return any(p.disjoint(x,y) for x,y in zip(a,b))
def aligned(rules,n,sites):
    result=[]
    for site in sites:
        shift=5*((site+n-2)%n)
        for r in rules:
            v=(box(r)+[(0,0)]*(5*n))[:5*n]
            result.append(v[-shift:]+v[:-shift] if shift else v)
    return result

def search(part,sites,bound,full,node_limit=2048,*,match=None,split=None,probe_match=None,pivot_strategy="first",tables=None):
    # A matcher returns a checked-certificate LIST INDEX, not a proof/Boolean.
    # Such output contains kind-3 leaves and REQUIRES the guarded verifier;
    # the original local-bound verifier continues to reject it.
    n=len(part)
    if n<2 or len(sites) not in (1,2) or any(not 0<=j<n for j in sites):raise ValueError('hub/sites')
    targets,sources=tables if tables is not None else (aligned(d.target(full,n),n,sites),aligned(d.source(full,n),n,sites))
    classifier=_native.bound_tables(targets,sources) if _native is not None else None
    if pivot_strategy not in ('first','terminal'):raise ValueError('unknown pivot strategy')
    nodes=[];memo={};visited=0;boxes=OrderedDict();pivot_probes=0;box_probes=0
    def state(v,excluded):
        # Box classifications are shared across the negative branches, but
        # exclusions are not. Keep target indices (not a set of target boxes):
        # repeated sites/rules contribute with their original multiplicities.
        nonlocal box_probes
        key=tuple(v)
        if key not in boxes:
            box_probes+=1
            if classifier is not None:
                empty,contained,possible,forced=_native.classify(classifier,v)
            else:
                empty=any(p.empty(r) for r in v)
                contained=set() if empty else {i for i,r in enumerate(targets) if subset(v,r)}
                possible=() if empty else tuple(i for i,r in enumerate(targets) if not disjoint(v,r))
                forced=0 if empty else sum(subset(v,r) for r in sources)
            boxes[key]=empty,contained,possible,forced
            if len(boxes)>max(1,4*node_limit):boxes.popitem(last=False)
        else:boxes.move_to_end(key)
        empty,contained,possible,forced=boxes[key];ex=set(excluded)
        return empty or bool(contained&ex),contained,[i for i in possible if i not in ex],forced
    def choose(v,excluded,unknown):
        nonlocal pivot_probes
        if pivot_strategy=='first':return unknown[0]
        scored=[]
        for i in unknown:
            child=p.intersection(v,targets[i]);bad,contained,possible,forced=state(child,excluded);pivot_probes+=1
            gap=len(possible)-forced-bound
            closed=bad or gap<=0
            matched=not closed and probe_match is not None and probe_match(child)
            # Any pivot removes one possible target in its negative branch.
            # Choose by the positive branch instead. All this is proposal work;
            # only selected witnesses and their two children reach the prover.
            # Arithmetic leaves avoid a source-map proof. Otherwise prefer an
            # immediately matched branch over another unbounded search.
            rank=0 if closed else 1 if matched else 2
            scored.append(((rank,max(gap,0),sum(j not in contained for j in possible),i),i))
        return min(scored)[1]

    def visit(v,excluded):
        nonlocal visited
        key=tuple(v),tuple(excluded)
        if key in memo:return memo[key]
        visited+=1
        if visited>node_limit:raise OpenBranch('search node budget')
        bad,contained,possible,forced=state(v,excluded)
        if bad:kind,pivot,left,right=1,0,0,0
        else:
            if len(possible)<=forced+bound:kind,pivot,left,right=0,0,0,0
            else:
                matched=match(v) if match is not None else None
                if matched is not None:kind,pivot,left,right=3,matched,0,0
                else:
                    unknown=[i for i in possible if i not in contained]
                    if unknown:
                        pivot=choose(v,excluded,unknown);kind=2
                        left=visit(p.intersection(v,targets[pivot]),excluded)
                        right=visit(v,excluded+[pivot])
                    else:
                        chosen=split(v) if split is not None else None
                        if chosen is None:raise OpenBranch('degree constraints insufficient; reducibility may be needed',box=v,excluded=excluded)
                        j,cut=chosen
                        if not 0<=j<len(v) or cut<v[j][0] or (v[j][1] and cut+1>=v[j][1]):raise ValueError('non-progressing range split')
                        low=list(v);high=list(v)
                        low[j]=(v[j][0],cut+1);high[j]=(cut+1,v[j][1])
                        kind,pivot=4,(j,cut)
                        left=visit(low,excluded);right=visit(high,excluded)
        i=len(nodes);nodes.append(p.tup(list(v),list(excluded),kind,pivot,left,right));memo[key]=i;return i
    root=visit(box(part),[])
    assert root==len(nodes)-1
    data=p.tup(n,part,sites,max(0,bound),max(0,-bound),nodes)
    return data,{'nodes':len(nodes),'visited':visited,'pivot_strategy':pivot_strategy,'pivot_probes':pivot_probes,'box_probes':box_probes,'targets':len(targets),'sources':len(sources),'bound':bound,'sites':sites}

def first_part():
    # Explicit constraints of the first terminal Hubcap in present7.v.
    # This is NOT an importer/proof of the preceding presentation branches.
    part=[d.sector() for _ in range(7)]
    for i in (0,1,2):part[i][1][0]=(5,6)
    for i in (3,4):part[i][1][0]=(8,0)
    part[6][1][0]=(7,0);part[5][1][1]=(5,6)
    return part

def reference_cases(path):
    rules,names=d.load(path);full=d.symmetrize([rules[n] for n in names]);part=first_part();cases=[];stats=[]
    # First two are actual first-hubcap premises. The third deliberately
    # illustrates nontrivial branching, NOT that hubcap's much stronger bound.
    for sites,bound in [([3],-2),([4],0),([6],21),([3,4],-2)]:
        value,info=search(part,sites,bound,full);cases.append(value);stats.append(info)
    return cases,stats

def write(path,cases):path.write_text('UM4CT-LOCAL-BOUND-1 '+str(len(cases))+'\n'+'\n'.join(p.encode(c) for c in cases)+'\n')
