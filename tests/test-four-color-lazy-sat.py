#!/usr/bin/env python3
"""Small exhaustive differential tests for the untrusted SAT/Kempe experiment."""
import importlib.util
import itertools
import json
from pathlib import Path
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'

def module(name, file):
    spec=importlib.util.spec_from_file_location(name,ROOT/file)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
inputs=module('inputs','prover/four-color/experiment/bulk-input.py')
audit=module('audit','prover/four-color/experiment/lazy-sat-audit.py').audit

def run(args, **kwargs):
    p=subprocess.run(list(map(str,args)),capture_output=True,text=True,timeout=30,**kwargs)
    assert p.returncode==0,(args,p.stdout,p.stderr)
    return p.stdout

def canon(t):
    rename={}
    return tuple(rename.setdefault(c,len(rename)+1) for c in t)

def pairings(items):
    if not items:
        yield ()
        return
    a,*rest=items
    for b in rest:
        for tail in pairings([c for c in rest if c!=b]):
            p=((a,b),)+tail
            if not any(x<u<y<v or u<x<v<y for x,y in p for u,v in p):
                yield p

def check_semantics(ring, witness):
    states=[None]+[t for t in itertools.product((1,2,3),repeat=ring)
                  if canon(t)==t and __import__('functools').reduce(int.__xor__,t)==0]
    for line in witness.read_text().splitlines():
        s,fixed,*targets=map(int,line.split());source=states[s];chosen={states[t] for t in targets}
        active=[i for i,x in enumerate(source) if x!=fixed]
        patterns=list(pairings(active));assert len(patterns)==len(targets)
        for pairs in patterns:
            reachable=set()
            for bits in itertools.product((0,1),repeat=len(pairs)):
                t=list(source)
                for flip,(a,b) in zip(bits,pairs):
                    if flip:t[a]^=fixed;t[b]^=fixed
                reachable.add(canon(t))
            assert chosen&reachable,(source,fixed,pairs)

with tempfile.TemporaryDirectory(prefix='lazy-sat-test-',dir=BASE) as td:
    d=Path(td)
    for name in ('cf001','cf002','cf006','cf328'):
        tokens=(ROOT/f'prover/four-color/data/{name}.config').read_text().split()
        n=int(tokens[2]);indices=list(map(int,tokens[3:3+n]));program=tokens[3+n:-1]
        assert tokens[-1]=='end'
        line=name+' '+' '.join(program)+' | '+' '.join(inputs.contraction(program,indices))+'\n'
        prefix=d/name
        run([BASE/'bulk','--initial','--dump',prefix],input=line)
        ring=2+program.count('Y');common=[BASE/'lazy-sat',ring,str(prefix)+'.initial',str(prefix)+'.contract']
        for mode in ([],['--dense'],['--prefer-fixed']):
            body=d/'clauses';witness=d/'witness'
            r=json.loads(run(common+mode+['--seconds','10','--cnf',body,'--witness',witness]))
            assert r['result']=='UNSAT',r
            a=audit(body);assert a['result']=='UNSAT' and a['clauses']==r['clauses']
            r=json.loads(run(common+['--check',witness,'--cnf',d/'checked']))
            assert r['result']=='WITNESSES_CHECKED'
            assert body.read_bytes()==(d/'checked').read_bytes()
            if ring<=7:check_semantics(ring,witness)
        if name=='cf001':
            saved=witness.read_text();parts=saved.split();parts[2]='0';(d/'bad').write_text(' '.join(parts)+'\n')
            p=subprocess.run(list(map(str,common+['--check',d/'bad'])),capture_output=True,text=True)
            assert p.returncode!=0
            (d/'empty').write_text('')
            r=json.loads(run([BASE/'lazy-sat',ring,d/'empty',str(prefix)+'.contract','--seconds','10','--cnf',body]))
            assert r['result']=='SAT' and audit(body)['result']=='SAT',r
print('Lazy SAT: four obstructions checked in three modes; witness replay, independent small coverage and dual-Horn audit passed; closed-family and malformed-witness cases passed.')
