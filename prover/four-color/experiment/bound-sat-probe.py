#!/usr/bin/env python3
"""Bounded SAT experiment for source-free local charge bounds.

Encodes the actual interval problem, not its search DAG: monotone degree
thresholds, target fitting, forbidden checked-match boxes, and a violating
target count. Optional Micromath replay checks ONLY the propositional CNF;
the interval/count-to-semantic-bound bridge is not implemented by this probe.
All large files live in a temporary directory and are removed after checking.
"""
import argparse
import hashlib
import importlib.util
import json
import re
import resource
import subprocess
import tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
def load(name,file):
    spec=importlib.util.spec_from_file_location(name,HERE/file)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module
analysis=load('cancellation','analyze-charge-cancellation.py')
check=load('symbolic_check','symbolic-check.py')
gb=analysis.gb;lb=gb.lb;ROOT=gb.ROOT

def limits():
    resource.setrlimit(resource.RLIMIT_AS,(1024**3,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE,(32*1024**2,)*2)

def run(command, expected=0, **kw):
    result=subprocess.run(list(map(str,command)),capture_output=True,timeout=20,
                          preexec_fn=limits,**kw)
    if result.returncode!=expected:
        raise RuntimeError((command[0],result.returncode,result.stdout[-1000:],result.stderr[-2000:]))
    return result

class Formula:
    def __init__(self):self.n=0;self.clauses=[]
    def var(self):self.n+=1;return self.n
    def add(self,*lits):
        if any(l is True for l in lits):return
        lits=list(dict.fromkeys(l for l in lits if l is not False))
        if any(-l in lits for l in lits):return
        self.clauses.append(lits)
    def atleast(self, inputs, k):
        if k<=0:return True
        previous=[True]+[False]*k
        for i,x in enumerate(inputs,1):
            current=[True]+[False]*k
            for j in range(1,min(k,i)+1):
                v=self.var();current[j]=v
                # v -> (previous[j] || (x && previous[j-1])).
                # The converse is unnecessary for the UNSAT certificate.
                self.add(-v,previous[j],x)
                self.add(-v,previous[j],previous[j-1])
            previous=current
        return previous[k]
    def write(self,path):
        with path.open('w') as f:
            f.write(f'p cnf {self.n} {len(self.clauses)}\n')
            for clause in self.clauses:f.write(' '.join(map(str,clause))+' 0\n')

def encode(case, simplify=False):
    data,matches=case
    hub,part,sites,positive,negative,nodes=gb.qm.fields(data)
    rules,names=lb.d.load_catalog(ROOT/'definitions/four-color/discharge-catalog.c')
    full=lb.d.symmetrize([rules[n] for n in names])
    if lb.d.source(full,hub):raise ValueError('probe requires a source-free bound')
    targets=lb.aligned(lb.d.target(full,hub),hub,sites)
    root=lb.box(part);banned=[gb.qm.fields(m)[2] for m in matches]
    original_count=len(targets)
    if simplify:
        targets=[t for t in targets if not lb.disjoint(root,t) and
                 not any(lb.subset(lb.p.intersection(root,t),b) for b in banned)]
        banned=[b for b in banned if not lb.disjoint(root,b)]
    def remaining(box):
        result=[]
        for j,(lo,hi) in enumerate(box):
            base=root[j] if simplify else (0,0)
            if lo and base[0]<lo:result.append((j,lo,True))
            if hi and (not base[1] or base[1]>hi):result.append((j,hi,False))
        return result
    target_conditions=[remaining(t) for t in targets]
    banned_conditions=[remaining(b) for b in banned]
    root_conditions=[] if simplify else [(j,v,sign) for j,(lo,hi) in enumerate(root)
                                          for v,sign in [(lo,True),(hi,False)] if v]
    f=Formula();thresholds={}
    for terms in [root_conditions]+target_conditions+banned_conditions:
        for j,v,_ in terms:
            if (j,v) not in thresholds:thresholds[j,v]=f.var()
    for j in range(len(root)):
        ts=sorted(v for i,v in thresholds if i==j)
        for lo,hi in zip(ts,ts[1:]):f.add(-thresholds[j,hi],thresholds[j,lo])
    def conditions(terms):return [thresholds[j,v]*(1 if sign else -1) for j,v,sign in terms]
    forbidden=[tuple(conditions(terms)) for terms in banned_conditions]
    forbidden.extend((-lit,) for lit in conditions(root_conditions))
    for j in range(len(root)):
        ts=sorted(v for i,v in thresholds if i==j)
        forbidden.extend((thresholds[j,hi],-thresholds[j,lo]) for lo,hi in zip(ts,ts[1:]))
    f.problem=(tuple(tuple(conditions(t)) for t in target_conditions),tuple(forbidden),positive-negative)
    for lit in conditions(root_conditions):f.add(lit)
    for terms in banned_conditions:f.add(*[-lit for lit in conditions(terms)])
    target_vars=[];known=0;shared={}
    for terms in target_conditions:
        lits=tuple(conditions(terms))
        if simplify and not lits:known+=1;continue
        if simplify and len(lits)==1:target_vars.append(lits[0]);continue
        if simplify and lits in shared:target_vars.append(shared[lits]);continue
        v=f.var();target_vars.append(v);shared[lits]=v
        for lit in lits:f.add(-v,lit)
    f.add(f.atleast(target_vars,positive-negative+1-known))
    return f,dict(search_nodes=len(nodes),targets=original_count,active_targets=len(targets),forced_targets=known,matches=len(matches),
                  allowance=positive-negative,thresholds=len(thresholds))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('--cap',type=int,default=0)
    parser.add_argument('--kernel',action='store_true',help='check the propositional portion in both kernels')
    parser.add_argument('--simplify',action='store_true',help='use proposed root containment/exclusion simplifications')
    args=parser.parse_args();reports=[]
    cases=analysis.archive_bounds(args.archive,args.cap)
    with tempfile.TemporaryDirectory(prefix='bound-sat-',dir=ROOT/'build/four-color') as tmp:
        d=Path(tmp)
        if args.kernel:run([ROOT/'build-axioms','--fragment','bool',d/'axioms.umd'])
        for i,case in enumerate(cases):
            f,report=encode(case,args.simplify);cnf=d/'input.cnf';lrat=d/'input.lrat';f.write(cnf)
            run([ROOT/'sat/cadical/build/cadical','--quiet','--lrat','--no-binary','--no-factor',cnf,lrat],20)
            report.update(variables=f.n,clauses=len(f.clauses),cnf_bytes=cnf.stat().st_size)
            report.update(check.check_lrat(cnf,lrat))
            hints=0
            for line in lrat.read_text().splitlines():
                words=line.split()
                if words[1]=='d':continue
                stop=words.index('0',1);hints+=len(words)-stop-2
            report['rup_hints']=hints
            if args.kernel:
                challenge=d/'challenge.umd';proof=d/'proof.ump'
                run([ROOT/'sat/build-challenge',d/'axioms.umd',cnf,challenge])
                replay=run([ROOT/'sat/prove-lrat',challenge,lrat,proof])
                counts=re.search(rb'exported (\d+) of (\d+) kernel steps',replay.stderr)
                if not counts:raise RuntimeError(replay.stderr[-1500:])
                report['propositional_exported']=int(counts[1]);report['propositional_generated']=int(counts[2])
                report['propositional_proof_bytes']=proof.stat().st_size
                phases=re.search(rb'Preparation (\d+), initial clause proofs (\d+), initial clause import/global facts (\d+), RUP (\d+) kernel calls',replay.stderr)
                if phases:
                    report['propositional_phases']=dict(zip(('library','input','import','rup'),map(int,phases.groups())))
                report['exporter_sha256']=hashlib.sha256((ROOT/'sat/prove-lrat').read_bytes()).hexdigest()
                if b'challenge proven' not in run([ROOT/'check-solution',challenge,proof]).stdout:raise RuntimeError('kernel check')
                with proof.open('rb') as stream:
                    if b'challenge proven' not in run([ROOT/'build/four-color/independent-check'],stdin=stream,cwd=d).stdout:raise RuntimeError('independent check')
            report['scope']='propositional only; interval/count bridge not yet certified'
            report['simplified']=args.simplify
            reports.append(report)
    print(json.dumps(reports,indent=2))

if __name__=='__main__':main()
