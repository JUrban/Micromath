#!/usr/bin/env python3
"""Find bounded pairwise-exclusion covers; UNSAT is not a lower bound on proofs.

The solver chooses groups only. Pair incompatibility is recomputed from the
actual threshold conditions / forbidden cubes. Repeated targets stay separate.
No solver result or host check is a Micromath theorem.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import tempfile
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('probe',HERE/'bound-sat-probe.py')
sat=importlib.util.module_from_spec(spec);spec.loader.exec_module(sat)
def cover(problem,d,closure=False):
    terms,bans,k=problem;sets=[set(c) for c in terms];f=sat.Formula();n=len(terms)
    xs=[[f.var() for c in range(k)] for i in range(n)];edges=[];reasons={}
    for i in range(n):
        f.add(*xs[i])
        # first-use color symmetry; duplicate target occurrences remain vertices
        for c in range(1,k):f.add(-xs[i][c],*(xs[j][c-1] for j in range(i)))
        for j in range(i):
            union=sets[i]|sets[j];direct=next((x for x in sorted(union) if -x in union),None)
            if closure:
                changed=True
                while changed:
                    changed=False
                    for forbidden in bans:
                        missing=set(forbidden)-union
                        if len(missing)==1:
                            implied=-next(iter(missing))
                            if implied not in union:union.add(implied);changed=True
            opposite=next((x for x in union if -x in union),None)
            ban=next((b for b in bans if set(b)<=union),None)
            if opposite is None and ban is None:
                edges.append((i,j))
                for c in range(k):f.add(-xs[i][c],-xs[j][c])
            else:reasons[i,j]=('literal',direct) if direct is not None else ('propagated' if closure else 'forbidden',ban)
    cnf=d/'cover.cnf';f.write(cnf)
    import subprocess
    try:
        r=subprocess.run([str(sat.ROOT/'sat/cadical/build/cadical'),'--quiet',str(cnf)],
                         capture_output=True,timeout=2,preexec_fn=sat.limits)
    except subprocess.TimeoutExpired:return dict(cover='timeout',vertices=n,edges=len(edges))
    if r.returncode==20:return dict(cover='no pairwise cover',vertices=n,edges=len(edges))
    if r.returncode!=10:raise ValueError(r.stderr[-1000:])
    model={int(x) for line in r.stdout.decode().splitlines() if line.startswith('v ') for x in line.split()[1:] if int(x)>0}
    colors=[next(c for c in range(k) if xs[i][c] in model) for i in range(n)]
    groups=[[i for i in range(n) if colors[i]==c] for c in range(k)]
    witnesses=[reasons[i,j] for i in range(n) for j in range(i) if colors[i]==colors[j]]
    return dict(cover='found',vertices=n,edges=len(edges),group_sizes=list(map(len,groups)),
                pair_witnesses=len(witnesses),literal_witnesses=sum(w[0]=='literal' for w in witnesses),groups=groups)
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('archive',type=Path)
    p.add_argument('--cap',type=int,default=0);p.add_argument('--closure',action='store_true');a=p.parse_args();out=[]
    with tempfile.TemporaryDirectory(prefix='count-cover-',dir=sat.ROOT/'build/four-color') as tmp:
        for case in sat.analysis.archive_bounds(a.archive,a.cap):
            f,info=sat.encode(case,True);out.append(dict(info,closure=a.closure,**cover(f.problem,Path(tmp),a.closure)))
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
