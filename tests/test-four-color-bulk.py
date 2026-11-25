#!/usr/bin/env python3
"""Independent explicit-state oracle for untrusted shared-tree computation.
No kernel-proof claim: checks the complete initial and fixed-point trace sets."""
import functools
import csv
import io
import importlib.util
import itertools
from pathlib import Path
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
def initial(program):
    traces={(c,c) for c in (1,2,3)}
    for op in reversed(program):
        new=set()
        for t in traces:
            if op=='Y':
                a,b=(c for c in (1,2,3) if c!=t[0]);new.add((a,b)+t[1:]);new.add((b,a)+t[1:])
            elif op=='H':
                if t[0]==t[1]:new.update((c,c)+t[2:] for c in (1,2,3) if c!=t[0])
                else:new.add((t[1],t[0])+t[2:])
            elif op=='U':new.update((c,c)+t for c in (1,2,3))
            elif op=='K':
                if t[0]!=t[1]:new.add((t[0]^t[1],)+t[2:])
            elif op=='A':
                if t[0]==t[1]:new.add(t if len(t)==2 else t[2:])
            else:n=int(op);new.add(t[n:]+t[:n])
        traces=new
    return traces
@functools.lru_cache(None)
def match_sets(n):
    # Enumerate complete balanced chromograms; independently expand all matches.
    def words(h,depth):
        if not h:
            if not depth:yield ()
            return
        for tail in words(h-1,depth):yield ('s',)+tail
        if depth+1<=h-1:
            for tail in words(h-1,depth+1):yield ('u',)+tail
        if depth:
            for tail in words(h-1,depth-1):
                yield ('p',)+tail;yield ('q',)+tail
    def matches(w,stack=()):
        if not w:
            if not stack:yield ()
            return
        head,*tail=w
        if head=='s':
            for t in matches(tail,stack):yield (1,)+t
        elif head=='u':
            for c in (2,3):
                for t in matches(tail,stack+(c,)):yield (c,)+t
        elif stack:
            c=stack[-1] if head=='p' else 5-stack[-1]
            for t in matches(tail,stack[:-1]):yield (c,)+t
    return {frozenset(matches(w)) for w in words(n,0)}
def explicit(program):
    a=initial(program);n=len(next(iter(a)))
    universe={t for t in itertools.product((1,2,3),repeat=n) if functools.reduce(int.__xor__,t,0)==0}
    b=universe-a
    while True:
        supported=set().union(*(w for w in match_sets(n) if w<=b))
        def perm(k):return {tuple(k if c==1 else 1 if c==k else c for c in t) for t in supported}
        next_b=supported & perm(2) & perm(3)
        assert next_b<=b
        if next_b==b:return a,b
        b=next_b
def encode(t):return sum(c<<(2*i) for i,c in enumerate(t))
programs=[]
for name in ('cf001','cf002'):
    w=(ROOT/f'prover/four-color/data/{name}.config').read_text().split()
    programs.append((name,w[3+int(w[2]):-1]))
programs.extend((f'toy{i}',p.split()) for i,p in enumerate(('Y','H Y','Y Y','H 1 Y Y','Y H Y Y','H 3 H Y Y Y','H 2 H 1 Y Y Y','H H H Y Y Y')))
with tempfile.TemporaryDirectory(prefix='bulk-test-',dir=BASE) as directory:
    d=Path(directory)
    for name,program in programs:
        a,b=explicit(program);prefix=d/name
        for flags in ([],['--audit'],['--plain'],['--rotate'],['--binary'],['--blocked']):
            subprocess.run([BASE/'bulk',*flags,'--dump',prefix],input=name+' '+' '.join(program)+'\n',text=True,capture_output=True,check=True)
            for suffix,expected in (('initial',a),('remaining',b)):
                got=set(map(int,prefix.with_suffix('.'+suffix).read_text().split()))
                assert got=={encode(t) for t in expected},(name,flags,suffix,len(got),len(expected))
    # Reusing the same DAG and operation cache must give exactly the same result.
    text=''.join(name+' '+' '.join(p)+'\n' for name,p in programs)
    def batch(text):
        run=subprocess.run([BASE/'bulk'],input=text,text=True,capture_output=True,check=True)
        rows=[line.split(',') for line in run.stdout.splitlines()[1:]]
        return {r[0]:r[1:5] for r in rows}
    assert batch(text)==batch(''.join(reversed(text.splitlines(keepends=True))))
    spec=importlib.util.spec_from_file_location('bulk_input',ROOT/'prover/four-color/experiment/bulk-input.py')
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    def canonical(t):
        rename={};return tuple(rename.setdefault(c,len(rename)) for c in t)
    def trace_colors(code,n):
        colors=[0]
        for i in range(n-1):colors.append(colors[-1]^((code>>(2*i))&3))
        return canonical(reversed(colors))
    def boundary(n):
        def go(p):
            if len(p)==n:
                if p[-1]!=0:yield p
            else:
                for c in range(min(4,max(p)+2)):
                    if c!=p[-1]:yield from go(p+(c,))
        return list(go((0,)))
    for name,expected_contract in (('cf001',15),('cf002',31),('cf006',215),('cf328',288)):
        config=ROOT/f'prover/four-color/data/{name}.config';w=config.read_text().split();k=int(w[2]);p=w[3+k:-1]
        cp=module.contraction(p,list(map(int,w[3:3+k])));prefix=d/name;n=2+p.count('Y')
        result=subprocess.run([BASE/'bulk','--finish','--audit','--dump',prefix],input=name+' '+' '.join(p)+' | '+' '.join(cp)+'\n',text=True,capture_output=True,check=True)
        row=next(csv.DictReader(io.StringIO(result.stdout)))
        assert int(row['contract'])==expected_contract and int(row['uncovered'])==0
        contract_codes=set(map(int,prefix.with_suffix('.contract').read_text().split()))
        assert contract_codes=={encode(t) for t in initial(cp)}
        subprocess.run([BASE/'pilot','search',config,d/'pilot.cert',d/'pilot'],text=True,capture_output=True,check=True)
        clauses=[list(map(int,l.split()))[:-1] for l in (d/'pilot.cnf').read_text().splitlines() if not l.startswith(('c','p'))]
        states=boundary(n);contract={states[i-1] for i in clauses[-1]}
        assert contract=={trace_colors(c,n) for c in contract_codes},name
        base={states[-cl[0]-1] for cl in clauses[:-1] if len(cl)==1}
        certificate=(d/'pilot.cert').read_text().splitlines();at=int(certificate[0].split()[2])+2
        eliminated=set()
        while at<len(certificate):
            state,pair,nrows=map(int,certificate[at].split());eliminated.add(states[state]);at+=1+nrows
        expected=set(states)-base-eliminated
        remaining={trace_colors(int(c),n) for c in prefix.with_suffix('.remaining').read_text().split()}
        assert remaining==expected,(name,len(remaining),len(expected))
for budget in ('0','8000001','1073741823'):
    subprocess.run([BASE/'bulk','--limit',budget],input='',text=True,capture_output=True,check=True)
for budget in ('','-1','999','1073741824','184467440737095516160'):
    assert subprocess.run([BASE/'bulk','--limit',budget],input='',text=True,capture_output=True).returncode!=0,budget
print('Bulk initial sets and complete Kempe fixed points match explicit chromogram enumeration; batch-order independence and budget parsing passed.')
