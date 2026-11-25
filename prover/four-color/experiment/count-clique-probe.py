#!/usr/bin/env python3
"""Host certificate proposal for direct target-count bounds.

Search on target occurrences, not every coordinate. Two selected targets imply
both cubes. A forbidden cube covered by their accumulated literals rules out the
selection. A greedy coloring of the coexistence graph bounds the remaining
count. Repeated cubes remain distinct vertices. This is not a kernel proof.
"""
import argparse
import importlib.util
import json
from pathlib import Path
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('probe',HERE/'bound-sat-probe.py')
sat=importlib.util.module_from_spec(spec);spec.loader.exec_module(sat)
class Search:
    def __init__(self,problem):
        terms,bans,self.k=problem;self.cubes=list(map(frozenset,terms));self.bans=list(map(frozenset,bans))
        self.edges=[set() for _ in terms];self.pairs={};self.rows=[];self.memo={};self.pair_uses=set();self.conflicts=set()
        for i,a in enumerate(self.cubes):
            for j in range(i):
                reason=self.bad(self.close(a|self.cubes[j]))
                if reason is None:self.edges[i].add(j);self.edges[j].add(i)
                else:self.pairs[i,j]=reason
    def close(self,lits):
        lits=set(lits)
        changed=True
        while changed:
            changed=False
            for ban in self.bans:
                missing=ban-lits
                if len(missing)==1:
                    lit=-next(iter(missing))
                    if lit not in lits:lits.add(lit);changed=True
        return frozenset(lits)
    def bad(self,lits):
        for x in sorted(lits):
            if -x in lits:return ('literal',abs(x))
        for i,b in enumerate(self.bans):
            if b<=lits:return ('ban',i)
        return None
    def color(self,vs):
        colors={};groups=[]
        while len(colors)<len(vs):
            i=max((v for v in vs if v not in colors),key=lambda v:(len({colors[j] for j in self.edges[v] if j in colors}),len(self.edges[v]&vs),-v))
            used={colors[j] for j in self.edges[i] if j in colors}
            c=next((c for c in range(len(groups)) if c not in used),len(groups))
            if c==len(groups):groups.append([])
            groups[c].append(i);colors[i]=c
        return groups
    def prove(self,vs,lits,k):
        lits=self.close(lits)
        key=frozenset(vs),frozenset(lits),k
        if key in self.memo:return self.memo[key]
        if len(self.rows)>10000:raise ValueError('search budget')
        bad=self.bad(lits)
        if bad is not None:
            self.conflicts.add((frozenset(lits),bad));row=('conflict',bad)
        else:
            groups=self.color(vs)
            if len(groups)<=k:
                for g in groups:
                    self.pair_uses.update((max(i,j),min(i,j)) for i in g for j in g if i>j)
                row=('groups',groups)
            else:
                if k<0:raise ValueError('counterexample')
                # High degree in conflict graph deletes most candidates at once.
                v=max(vs,key=lambda v:(len(vs-self.edges[v]),len(self.cubes[v]),-v))
                rest=vs-{v};surviving=rest&self.edges[v]
                self.pair_uses.update((max(v,j),min(v,j)) for j in rest-surviving)
                left=self.prove(surviving,lits|self.cubes[v],k-1)
                right=self.prove(rest,lits,k)
                row=('split',v,left,right)
        i=len(self.rows);self.rows.append((key,row));self.memo[key]=i;return i
    def run(self):
        self.prove(set(range(len(self.cubes))),frozenset(),self.k)
        return dict(clique_nodes=len(self.rows),splits=sum(r[0]=='split' for _,r in self.rows),
                    conflict_leaves=len(self.conflicts),used_pairs=len(self.pair_uses),
                    literal_pairs=sum(self.pairs[p][0]=='literal' for p in self.pair_uses),
                    list_items=sum(len(k[0]) for k,_ in self.rows),
                    scope='host-only target-count certificate; kernel compilation not yet implemented')
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('archive',type=Path)
    p.add_argument('--cap',type=int,default=0);a=p.parse_args();out=[]
    for case in sat.analysis.archive_bounds(a.archive,a.cap):
        f,info=sat.encode(case,True);out.append(dict(info,**Search(f.problem).run()))
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
