#!/usr/bin/env python3
"""Check many split assumptions and direct signed unit propagation."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parent.parent

def run(*args,ok=True):
    p=subprocess.run(list(map(str,args)),cwd=ROOT,capture_output=True,text=True,timeout=90)
    assert (p.returncode==0)==ok and p.returncode>=0,(args,p.stdout,p.stderr)
    return p

def app(head,args=()):
    return f'app({head},[],[{",".join(args)}])'

def lam(name,ty,body):
    return f'lam({name},{ty},{body})'

def neg(x):
    return f'~({x})'

def clause(name,ls,proof=None,source=None):
    j=f'proof({proof})' if proof is not None else f'input(axiom,{source})'
    return f'ir_step({name},clause([],[{",".join(ls)}]),{j}).'

def copy_split_clause(name,indices,signs,components,source):
    # Explicit component continuations also work after a guard-mode model
    # change; a split atom and its current component are linked by a proof.
    literals=[neg(f'sp{i}') if negative else f'sp{i}' for i,negative in zip(indices,signs)]
    body=app(source,[f'h({100+j})' for j in range(len(indices))])
    for j in reversed(range(len(indices))):
        i,negative=indices[j],signs[j]
        if negative:
            component=app(f'h({200+j})',[lam(f'h({100+j})',components[i],body)])
            body=app(f'h({j})',[lam(f'h({200+j})',f'sp{i}',component)])
        else:
            body=app(f'h({j})',[lam(f'h({100+j})',neg(components[i]),body)])
    for j in reversed(range(len(indices))):body=lam(f'h({j})',neg(literals[j]),body)
    return clause(name,literals,body)

def chain(n,mixed=False):
    ls=[neg(f'p{i}(a)') if mixed and i%2 else f'p{i}(a)' for i in range(n+1)]
    opposites=[f'p{i}(a)' if mixed and i%2 else neg(f'p{i}(a)') for i in range(n+1)]
    source=[f'cnf(start,axiom,{ls[0]}).',f'cnf(end,axiom,{opposites[-1]}).']
    ir=['micromath_ir(1).',"signature(a,[],[],'$i')."]
    ir += [f"signature(p{i},[],['$i'],'$o')." for i in range(n+1)]
    ir += [f"signature(sp{i},[],[],'$o')." for i in range(n+1)]
    ir += [clause('input_start',[ls[0]],source='start'),clause('input_end',[opposites[-1]],source='end')]
    for i in range(n):
        edge=[opposites[i],ls[i+1]]
        if i%2:edge.reverse()
        source += [f'cnf(edge{i},axiom,({"|".join(edge)})).']
        ir += [clause(f'input_edge{i}',edge,source=f'edge{i}')]
    for i,l in enumerate(ls):
        ir += [f'ir_step(def{i},formula(<=>(sp{i},{l})),split_def(sp{i},clause([],[{l}]))).']
    ir += [copy_split_clause('start',[0],[False],ls,'input_start')]
    ir += [copy_split_clause('end',[n],[True],ls,'input_end')]
    for i in range(n):
        indices,signs=[i,i+1],[True,False]
        if i%2:indices.reverse();signs.reverse()
        ir += [copy_split_clause(f'edge{i}',indices,signs,ls,f'input_edge{i}')]
    body=app('end',[f'h({n})'])
    for i in reversed(range(n)):
        pivot=f'h({1000+i})'
        args=[f'h({i})',pivot]
        if i%2:args.reverse()
        proof=lam(pivot,neg(f'sp{i+1}'),app(f'edge{i}',args))
        body=f'let(h({i+1}),{neg(neg(f"sp{i+1}"))},{proof},{body})'
    body=app('start',[lam('h(0)','sp0',body)])
    ir += [clause('finish',[],body),'end(finish).']
    return '\n'.join(source)+'\n','\n'.join(ir)+'\n'

def nested(n,order=None):
    # A split disjunction copied through n negative-assumption continuations.
    order=list(range(n)) if order is None else order
    width=len(order)
    source=[f'cnf(pos,axiom,({"|".join(f"p{i}(a)" for i in order)})).']
    source += [f'cnf(neg{i},axiom,~p{i}(a)).' for i in range(n)]
    ir=['micromath_ir(1).',"signature(a,[],[],'$i')."]
    ir += [f"signature(p{i},[],['$i'],'$o')." for i in range(n)]
    ir += [f"signature(sp{i},[],[],'$o')." for i in range(n)]
    ir += [clause('input_pos',[f'p{i}(a)' for i in order],source='pos')]
    ir += [clause(f'u{i}',[neg(f'p{i}(a)')],source=f'neg{i}') for i in range(n)]
    for i in range(n):
        ir += [f'ir_step(def{i},formula(<=>(sp{i},p{i}(a))),split_def(sp{i},clause([],[p{i}(a)]))).']
    body=app('input_pos',[f'h({width+j})' for j in range(width)])
    for j in reversed(range(width)):
        body=app(f'h({j})',[lam(f'h({width+j})',neg(f'p{order[j]}(a)'),body)])
    for j in reversed(range(width)):body=lam(f'h({j})',neg(f'sp{order[j]}'),body)
    ir += [clause('converted',[f'sp{i}' for i in order],body)]
    for i in range(n):
        ir += [copy_split_clause(f'negative{i}',[i],[True],[f'p{j}(a)' for j in range(n)],f'u{i}')]
    args=[app(f'negative{i}') for i in order]
    ir += [clause('finish',[],app('converted',args)),'end(finish).']
    return '\n'.join(source)+'\n','\n'.join(ir)+'\n'

def main():
    with tempfile.TemporaryDirectory(prefix='micromath-avatar-propagation-') as tmp:
        d=Path(tmp);run('./build-axioms','--fragment','quantifiers',d/'axioms.umd')
        scaling={}
        for kind,n,mixed in [('chain',16,False),('chain',64,True),('nested',16,False),('nested',64,False),('reordered',16,False)]:
            source,ir=chain(n,mixed) if kind=='chain' else nested(n,list(reversed(range(n)))+[0,n-1,0] if kind=='reordered' else None)
            (d/'problem.p').write_text(source);(d/'proof.mir').write_text(ir)
            run('./tptp/build-challenge',d/'axioms.umd',d/'problem.p',d/'challenge.umd')
            for mode in ['clause','guard']:
                for raw in [True,False]:
                    p=run('./tptp/prove-ir',d/'challenge.umd',d/'proof.mir',d/'solution.ump','--costs','--avatar='+mode,*(['--raw'] if raw else []))
                    assert run('./check-solution',d/'challenge.umd',d/'solution.ump').stdout.strip()=='challenge proven'
                    if raw:
                        units=int(re.search(r'Direct unit propagation: (\d+)',p.stderr)[1])
                        reuse=int(re.search(r'Continuation assumptions: (\d+)',p.stderr)[1])
                        replay=int(re.search(r'Replay: (\d+)',p.stderr)[1])
                        if kind=='chain':assert units>=n,p.stderr
                        if kind=='nested' and mode=='clause':assert reuse>=n,p.stderr
                        scaling[kind,n,mode]=replay
                        print(kind,n,mode,'replay',replay,'direct units',units,'reused assumptions',reuse)
        for kind in ['chain','nested']:
            for mode in ['clause','guard']:
                assert scaling[kind,64,mode] < 8*scaling[kind,16,mode],scaling
        source,ir=chain(8)
        (d/'problem.p').write_text(source)
        run('./tptp/build-challenge',d/'axioms.umd',d/'problem.p',d/'challenge.umd')
        bads=[ir.replace('app(edge0,[],[h(0),h(1000)])','app(edge0,[],[h(1),h(1000)])'),
              ir.replace('lam(h(1000),~(sp1)','lam(h(1000),~(sp2)'),
              ir.replace('app(edge0,[],[h(0),h(1000)])','app(edge0,[],[h(1000),h(0)])')]
        for bad in bads:
            assert bad!=ir
            (d/'proof.mir').write_text(bad)
            for mode in ['clause','guard']:
                run('./tptp/prove-ir',d/'challenge.umd',d/'proof.mir',d/'bad.ump','--avatar='+mode,ok=False)
        print('6 corrupted propagation proofs rejected')

if __name__=='__main__':main()
