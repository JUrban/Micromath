#!/usr/bin/env python3
"""Kernel-check transition lemmas, structural cases and guarded units."""
from pathlib import Path
import re
import tempfile
import importlib.util
spec=importlib.util.spec_from_file_location('propagation',Path(__file__).with_name('test-avatar-propagation.py'))
propagation=importlib.util.module_from_spec(spec);spec.loader.exec_module(propagation)
app,lam,neg,clause,run,copy_split_clause=(getattr(propagation,n) for n in ['app','lam','neg','clause','run','copy_split_clause'])

def opposite(literal):
    return literal[2:-1] if literal.startswith("~(") else neg(literal)

def transitions(n,mixed):
    v="'$VAR'(0)";bound=f":({v},'$i')"
    terms=['a']
    for _ in range(n):terms.append(f'f({terms[-1]})')
    literal=lambda i,t:neg(f'q({t})') if mixed and i%2 else f'p({t})'
    source=['cnf(start,axiom,p(a)).',f'cnf(end,axiom,{neg(literal(n,terms[-1]))}).']
    ir=['micromath_ir(1).',"signature(a,[],[],'$i').","signature(f,[],['$i'],'$i').","signature(p,[],['$i'],'$o').","signature(q,[],['$i'],'$o')."]
    for i in range(2 if mixed else 1):
        t=[opposite(literal(i,'X')),literal(i+1,'f(X)')]
        ls=[neg(literal(i,v)),literal(i+1,f'f({v})')]
        if i%2:t.reverse();ls.reverse()
        source.append(f'cnf(rule{i},axiom,({"|".join(t)})).')
        ir.append(f'ir_step(rule{i},clause([{bound}],[{",".join(ls)}]),input(axiom,rule{i})).')
    ir += [clause('u0',['p(a)'],source='start'),clause('end',[neg(literal(n,terms[-1]))],source='end')]
    for i in range(n):
        before,after=literal(i,terms[i]),literal(i+1,terms[i+1])
        excluded=lam('h(2)',neg(before),app('h(2)',['h(1)']))
        args=[excluded,'h(0)'];rule=i%2 if mixed else 0
        if rule:args.reverse()
        step=f'app(rule{rule},[{terms[i]}],[{",".join(args)}])'
        proof=lam('h(0)',neg(after),app(f'u{i}',[lam('h(1)',before,step)]))
        ir.append(clause(f'u{i+1}',[after],proof))
    ir += [clause('finish',[],app('end',[app(f'u{n}')])), 'end(finish).']
    return '\n'.join(source)+'\n','\n'.join(ir)+'\n'

def cases(n):
    leaves=[neg(f'p{i}(a)') if i%2 else f'p{i}(a)' for i in range(n)]
    tree=lambda xs:xs[0] if len(xs)==1 else f"'|'({xs[0]},{tree(xs[1:])})"
    tptp=lambda xs:xs[0] if len(xs)==1 else f'({xs[0]}|{tptp(xs[1:])})'
    source=[f'fof(pos,axiom,{tptp(leaves)}).']+[f'cnf(n{i},axiom,{opposite(l)}).' for i,l in enumerate(leaves)]
    ir=['micromath_ir(1).',"signature(a,[],[],'$i')."]+[f"signature(p{i},[],['$i'],'$o')." for i in range(n)]
    ir += [f'ir_step(pos,formula({tree(leaves)}),input(axiom,pos)).']
    ir += [clause(f'n{i}',[neg(l)],source=f'n{i}') for i,l in enumerate(leaves)]
    serial=iter(range(1000,1000+2*n))
    def walk(i,premise):
        if i==n-1:return app(premise,[f'h({i})']) if i%2 else app(f'h({i})',[premise])
        left,right=f'h({next(serial)})',f'h({next(serial)})'
        leaf=app(left,[f'h({i})']) if i%2 else app(f'h({i})',[left])
        return app("'$or'",[premise,lam(left,"'$inferred'",leaf),lam(right,"'$inferred'",walk(i+1,right))])
    body=walk(0,app('pos'))
    for i in reversed(range(n)):body=f'let(h({i}),{neg(leaves[i])},{app(f"n{i}")},{body})'
    ir += [clause('finish',[],body),'end(finish).']
    return '\n'.join(source)+'\n','\n'.join(ir)+'\n'

def wide_transitions(n,free_prefix=False):
    width=16;vs=[f"'$VAR'({i})" for i in range(width)]
    binders=lambda xs:','.join(f":({v},'$i')" for v in xs)
    atom=lambda xs:f'p({",".join(xs)})'
    terms=['a']
    for _ in range(n):terms.append(f'f({terms[-1]})')
    xs=[f'X{i}' for i in range(width)]
    source=[f'cnf(rule,axiom,(~{atom(xs)}|{atom(xs[:-1]+[f"f({xs[-1]})"])})).']
    ir=['micromath_ir(1).',"signature(a,[],[],'$i').","signature(b,[],[],'$i').","signature(f,[],['$i'],'$i').",
        "signature(p,[],["+','.join(["'$i'"]*width)+"],'$o').",
        f'ir_step(rule,clause([{binders(vs)}],[{neg(atom(vs))},{atom(vs[:-1]+[f"f({vs[-1]})"])}]),input(axiom,rule)).']
    for group in (['v'] if free_prefix else ['a','b']):
        prefix=vs[:-1] if free_prefix else [group]*(width-1)
        source.append(f'cnf(start{group},axiom,{atom(xs[:-1]+["a"] if free_prefix else prefix+["a"])}).')
        bs=vs[:-1] if free_prefix else []
        ir.append(f'ir_step({group}0,clause([{binders(bs)}],[{atom(prefix+["a"])}]),input(axiom,start{group})).')
        for i in range(n):
            before,after=atom(prefix+[terms[i]]),atom(prefix+[terms[i+1]])
            exclude=lam('h(2)',neg(before),app('h(2)',['h(1)']))
            step=f'app(rule,[{",".join(prefix+[terms[i]])}],[{exclude},h(0)])'
            body=lam('h(0)',neg(after),f'app({group}{i},[{",".join(bs)}],[{lam("h(1)",before,step)}])')
            for v in reversed(bs):body=lam(v,"'$i'",body)
            ir.append(f'ir_step({group}{i+1},clause([{binders(bs)}],[{after}]),proof({body})).')
    target=atom(['b']*(width-1)+[terms[-1]])
    source.append(f'cnf(end,axiom,{neg(target)}).')
    ir.append(clause('end',[neg(target)],source='end'))
    instance=f'app(v{n},[{",".join(["b"]*(width-1))}],[])' if free_prefix else app(f'b{n}')
    ir += [clause('finish',[],app('end',[instance])),'end(finish).']
    return '\n'.join(source)+'\n','\n'.join(ir)+'\n'

def regroup(n):
    leaves=[neg(f'p{i}(a)') if i%2 else f'p{i}(a)' for i in range(n)]
    target=leaves[n//2:]+leaves[:n//2]
    source=['cnf(pos,axiom,('+ '|'.join(leaves+leaves)+')).']
    source += [f'cnf(n{i},axiom,{opposite(l)}).' for i,l in enumerate(leaves)]
    ir=['micromath_ir(1).',"signature(a,[],[],'$i')."]
    ir += [f"signature(p{i},[],['$i'],'$o')." for i in range(n)]
    ir += [clause('pos',leaves+leaves,source='pos')]
    ir += [clause(f'n{i}',[neg(l)],source=f'n{i}') for i,l in enumerate(leaves)]
    body=app('pos',[f'h({target.index(l)})' for l in leaves+leaves])
    for i in reversed(range(n)):body=lam(f'h({i})',neg(target[i]),body)
    ir += [clause('regrouped',target,body)]
    # A further unchanged view must reuse the proved fact and its lifetime.
    body=app('regrouped',[f'h({i})' for i in range(n)])
    for i in reversed(range(n)):body=lam(f'h({i})',neg(target[i]),body)
    ir += [clause('copy',target,body),clause('finish',[],app('copy',[app(f'n{leaves.index(l)}') for l in target])),'end(finish).']
    return '\n'.join(source)+'\n','\n'.join(ir)+'\n'

def guarded():
    source='cnf(start,axiom,p(a)).\ncnf(edge,axiom,(~p(X)|q(X))).\ncnf(end,axiom,~q(a)).\n'
    v="'$VAR'(0)";p=f'p({v})';q=f'q({v})';ls=['~(sp0)',neg(p),q]
    ir=['micromath_ir(1).',"signature(a,[],[],'$i').","signature(p,[],['$i'],'$o').","signature(q,[],['$i'],'$o').","signature(sp0,[],[],'$o').",clause('start',['p(a)'],source='start'),clause('end',[neg('q(a)')],source='end'),f"ir_step(edge,clause([:({v},'$i')],[~({p}),{q}]),input(axiom,edge)).",'ir_step(def,formula(<=>(sp0,p(a))),split_def(sp0,clause([],[p(a)]))).',copy_split_clause('split_start',[0],[False],['p(a)'],'start')]
    body=f'app(edge,[{v}],[h(1),h(2)])'
    for i in reversed(range(3)):body=lam(f'h({i})',neg(ls[i]),body)
    body=lam(v,"'$i'",body)
    ir.append(f"ir_step(mixed,clause([:({v},'$i')],[{','.join(ls)}]),proof({body})).")
    body=lam('h(0)',neg('q(a)'),f'app(mixed,[a],[{app("split_start")},{app("start")},h(0)])')
    ir += [clause('unit',['q(a)'],body),clause('finish',[],app('end',[app('unit')])), 'end(finish).']
    return source,'\n'.join(ir)+'\n'

def main():
    with tempfile.TemporaryDirectory(prefix='micromath-replay-lemmas-') as tmp:
        d=Path(tmp);run('./build-axioms','--fragment','quantifiers',d/'axioms.umd')
        tests=[('transition',*transitions(32,False)),('signed-transition',*transitions(32,True)),
               ('wide-prefix',*wide_transitions(32)),('free-prefix',*wide_transitions(32,True)),
               ('regroup',*regroup(32)),
               ('cases',*cases(64)),('guarded',*guarded())]
        for name,source,ir in tests:
            (d/'problem.p').write_text(source);(d/'proof.mir').write_text(ir)
            run('./tptp/build-challenge',d/'axioms.umd',d/'problem.p',d/'challenge.umd')
            for mode in (['clause','guard'] if name=='guarded' else ['clause']):
                for raw in [True,False]:
                    p=run('./tptp/prove-ir',d/'challenge.umd',d/'proof.mir',d/'solution.ump','--costs','--avatar='+mode,*(['--raw'] if raw else []))
                    assert run('./check-solution',d/'challenge.umd',d/'solution.ump').stdout.strip()=='challenge proven'
                    if name.endswith('transition'):assert int(re.search(r'Prepared units: (\d+)',p.stderr)[1])>=32,p.stderr
                    if name=='cases':assert int(re.search(r'Structural cases: (\d+)',p.stderr)[1])>=64,p.stderr
                    if name=='guarded' and mode=='guard':assert int(re.search(r'Guarded units: (\d+)',p.stderr)[1])>=1,p.stderr
                    if name in ['wide-prefix','free-prefix']:
                        builds,uses=map(int,re.search(r'Transition prefixes: (\d+) lemmas; (\d+) uses',p.stderr).groups())
                        assert (builds>=4 and uses>=64) if name=='wide-prefix' else (builds==0 and uses==0),p.stderr
                    if name=='regroup':
                        records,branches=map(int,re.search(r'Clause regrouping: (\d+) records; (\d+) shared branches',p.stderr).groups())
                        assert records>=2 and branches>=2,p.stderr
                    print(name,mode,'raw' if raw else 'optimized',re.findall(r'(Replay|Certificate): (\d+)',p.stderr))
            if name=='transition':
                bads=[ir.replace('app(rule0,[a],','app(rule0,[f(a)],',1),ir.replace('app(h(2),[],[h(1)])','app(h(2),[],[h(0)])',1)]
            elif name=='cases':
                bads=[ir.replace('app(h(0),[],[h(1000)])','app(h(1),[],[h(1000)])',1),ir.replace("lam(h(1000),'$inferred'","lam(h(1000),p1(a)",1)]
            elif name=='guarded':
                bads=[ir.replace('app(mixed,[a],[app(split_start,[],[])','app(mixed,[a],[app(end,[],[])',1),ir.replace('app(mixed,[a],[app(split_start,[],[]),app(start,[],[])','app(mixed,[a],[app(split_start,[],[]),h(0)',1)]
            elif name=='wide-prefix':
                prefix=','.join(['a']*15)
                bads=[ir.replace(f'app(rule,[{prefix},f(f(f(f(a))))]',f'app(rule,[b,{",".join(["a"]*14)},f(f(f(f(a))))]',1)]
            elif name=='regroup':
                bads=[ir.replace('app(pos,[],[h(16),','app(pos,[],[h(17),',1),ir.replace('lam(h(1),','lam(h(0),',1)]
            else:bads=[]
            for bad in bads:
                assert bad!=ir
                (d/'proof.mir').write_text(bad)
                for mode in ['clause','guard']:run('./tptp/prove-ir',d/'challenge.umd',d/'proof.mir',d/'bad.ump','--avatar='+mode,ok=False)
        print('16 valid certificates checked; 18 malformed proofs rejected')

if __name__=='__main__':main()
