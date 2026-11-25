#!/usr/bin/env python3
"""Untrusted count-cofactor diagnostic; no claim of kernel certification.

Keep weighted conjunctions instead of introducing a Boolean cardinality
counter. Canonical residual problems share subproof obligations. Bounds and
literal multiplicities are exact. A hard node cap protects this experiment.
"""
import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('sat_probe',HERE/'bound-sat-probe.py')
sat=importlib.util.module_from_spec(spec);spec.loader.exec_module(sat)

class CountProof:
    def __init__(self, limit=10000, grouping=False):
        self.limit=limit;self.memo={};self.rows=[];self.cofactors={}
        self.literal_visits=0;self.unit_steps=0;self.cache_hits=0
        self.grouping=grouping;self.group_pairs=set();self.group_leaves=0
    @staticmethod
    def canonical(terms,bans,k):
        count=Counter()
        for cube,w in terms:
            c=tuple(sorted(set(cube)))
            if any(-x in c for x in c):continue
            if c:count[c]+=w
            else:k-=w
        bs=set()
        for cube in bans:
            c=tuple(sorted(set(cube)))
            if any(-x in c for x in c):continue
            bs.add(c)
        return tuple(sorted(count.items())),tuple(sorted(bs)),k
    def cofactor(self,cube,lit):
        key=cube,lit
        if key in self.cofactors:return self.cofactors[key]
        self.literal_visits+=len(cube)
        result=None if -lit in cube else tuple(x for x in cube if x!=lit)
        self.cofactors[key]=result;return result
    def restrict(self,state,lit):
        terms,bans,k=state;ts=[];bs=[]
        for cube,w in terms:
            c=self.cofactor(cube,lit)
            if c is not None:ts.append((c,w))
        for cube in bans:
            c=self.cofactor(cube,lit)
            if c is not None:bs.append(c)
        return self.canonical(ts,bs,k)
    def groups(self,state):
        terms,bans,k=state;sets=[set(c) for c,_ in terms];edges={i:set() for i in range(len(terms))}
        for i,a in enumerate(sets):
            for j in range(i):
                union=a|sets[j]
                if any(-x in union for x in union) or any(set(b)<=union for b in bans):continue
                edges[i].add(j);edges[j].add(i)
        colors={};groups=[];weights=[]
        while len(colors)<len(terms):
            i=max((i for i in edges if i not in colors),key=lambda i:(len({colors[j] for j in edges[i] if j in colors}),len(edges[i]),terms[i][1],-i))
            used={colors[j] for j in edges[i] if j in colors}
            available=[c for c in range(len(groups)) if c not in used]
            c=min(available,key=lambda c:max(weights[c],terms[i][1])-weights[c]) if available else len(groups)
            if c==len(groups):groups.append([]);weights.append(0)
            groups[c].append(i);weights[c]=max(weights[c],terms[i][1]);colors[i]=c
        return groups,sum(weights)
    def prove(self,state):
        if state in self.memo:self.cache_hits+=1;return self.memo[state]
        if len(self.rows)>=self.limit:raise ValueError('count decision node budget')
        terms,bans,k=state
        if () in bans:row=('impossible',)
        elif sum(w for _,w in terms)<=k:row=('bound',)
        else:
            groups,upper=self.groups(state) if self.grouping else ([],k+1)
            if upper<=k:
                self.group_leaves+=1
                for group in groups:
                    for j,i in enumerate(group):
                        for other in group[:j]:self.group_pairs.add((terms[min(i,other)][0],terms[max(i,other)][0],bans))
                row=('groups',groups)
                i=len(self.rows);self.rows.append((state,row));self.memo[state]=i;return i
            unit=next((c[0] for c in bans if len(c)==1),None)
            if unit is not None:
                self.unit_steps+=1
                row=('unit',-unit,self.prove(self.restrict(state,-unit)))
            else:
                occurrences=Counter()
                for c,w in terms:
                    for lit in c:occurrences[abs(lit)]+=w
                for c in bans:
                    for lit in c:occurrences[abs(lit)]+=1
                if not occurrences:raise ValueError('counterexample to claimed bound')
                v=max(occurrences,key=lambda v:(occurrences[v],-v))
                a=self.prove(self.restrict(state,-v));b=self.prove(self.restrict(state,v))
                row=('branch',v,a,b)
        i=len(self.rows);self.rows.append((state,row));self.memo[state]=i;return i
    def run(self,problem):
        ts,bs,k=problem;initial=self.canonical([(c,1) for c in ts],bs,k)
        root=self.prove(initial)
        return dict(root=root,nodes=len(self.rows),branches=sum(r[0]=='branch' for _,r in self.rows),
                    unit_steps=self.unit_steps,shared_states=self.cache_hits,
                    distinct_cube_cofactors=len(self.cofactors),literal_visits=self.literal_visits,
                    group_leaves=self.group_leaves,group_pair_witnesses=len(self.group_pairs),
                    total_state_terms=sum(len(s[0])+len(s[1]) for s,_ in self.rows),
                    scope='host-only cofactor proposal; all transformations need kernel proofs')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path);parser.add_argument('--cap',type=int,default=0)
    parser.add_argument('--groups',action='store_true')
    args=parser.parse_args();reports=[]
    for case in sat.analysis.archive_bounds(args.archive,args.cap):
        formula,info=sat.encode(case,True);p=CountProof(grouping=args.groups)
        reports.append(dict(info,**p.run(formula.problem)))
    print(json.dumps(reports,indent=2))

if __name__=='__main__':main()
