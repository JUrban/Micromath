#!/usr/bin/env python3
"""Host-only shared decision-expression cost probe; no kernel proof claim.

Leaves are natural counts. Internal nodes test a threshold proposition. All
operations memoize exact operands, and the final maximum excludes forbidden
assignments. Counts preserve repeated target terms. No large files are emitted.
"""
import argparse
import importlib.util
import json
from pathlib import Path
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('probe',HERE/'bound-sat-probe.py')
sat=importlib.util.module_from_spec(spec);spec.loader.exec_module(sat)
class ADD:
    def __init__(self,limit=200000):
        self.nodes=[];self.unique={};self.calls={};self.limit=limit
    def node(self,v,a,b):
        if v and a==b:return a
        key=v,a,b
        if key not in self.unique:
            if len(self.nodes)>=self.limit:raise ValueError('decision-expression node budget')
            self.unique[key]=len(self.nodes);self.nodes.append(key)
        return self.unique[key]
    def number(self,n):return self.node(0,n,n)
    def apply(self,op,a,b):
        if op in ('add','or') and a>b:a,b=b,a
        key=op,a,b
        if key in self.calls:return self.calls[key]
        av,al,ah=self.nodes[a];bv,bl,bh=self.nodes[b]
        if not av and not bv:
            value={'add':lambda:al+bl,'or':lambda:int(bool(al or bl)),
                   'mask':lambda:0 if bl else al}[op]()
            r=self.number(value)
        else:
            v=min(x for x in (av,bv) if x)
            l=self.apply(op,al if av==v else a,bl if bv==v else b)
            h=self.apply(op,ah if av==v else a,bh if bv==v else b)
            r=self.node(v,l,h)
        self.calls[key]=r;return r
    def cube(self,c):
        r=self.number(1);z=self.number(0)
        for lit in sorted(c,key=abs,reverse=True):
            r=self.node(abs(lit),z if lit>0 else r,r if lit>0 else z)
        return r
    def fold(self,op,nodes):
        if not nodes:return self.number(0)
        if len(nodes)==1:return nodes[0]
        mid=len(nodes)//2
        return self.apply(op,self.fold(op,nodes[:mid]),self.fold(op,nodes[mid:]))
    def run(self,problem):
        ts,bs,k=problem
        count=self.fold('add',[self.cube(c) for c in ts])
        forbidden=self.fold('or',[self.cube(c) for c in bs])
        result=self.apply('mask',count,forbidden)
        visited=set();maximum=0
        def walk(i):
            nonlocal maximum
            if i in visited:return
            visited.add(i);v,a,b=self.nodes[i]
            if v:walk(a);walk(b)
            else:maximum=max(maximum,a)
        walk(result)
        if maximum>k:raise ValueError(('invalid bound',maximum,k))
        return dict(add_nodes=len(self.nodes),operation_instances=len(self.calls),
                    result_nodes=len(visited),maximum=maximum,
                    operation_counts={op:sum(o==op for o,a,b in self.calls) for op in ('add','or','mask')},
                    scope='host-only decision expression; semantic bridge and kernel cost unmeasured')
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('archive',type=Path)
    p.add_argument('--cap',type=int,default=0);a=p.parse_args();out=[]
    for case in sat.analysis.archive_bounds(a.archive,a.cap):
        f,info=sat.encode(case,True);out.append(dict(info,**ADD().run(f.problem)))
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
