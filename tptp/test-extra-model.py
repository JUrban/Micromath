#!/usr/bin/env python3
"""Compare fixed-model replay and persistent extra assumptions; check both certificates."""
import argparse
import json
from pathlib import Path
import re
import runpy
import subprocess
import tempfile
import time

ROOT=Path(__file__).resolve().parent.parent

def call(*args):
    r=subprocess.run(list(map(str,args)),cwd=ROOT,text=True,capture_output=True,timeout=120)
    if r.returncode: raise AssertionError(f'{args}\n{r.stdout}{r.stderr}')
    return r

def app(head,terms=(),proofs=()): return f'app({head},[{",".join(terms)}],[{",".join(proofs)}])'
def lam(name,ty,body): return f'lam({name},{ty},{body})'
def eq(a,b): return f"$=('$i',{a},{b})"
def nt(a): return f'~({a})'
def ff(a,n):
    for _ in range(n): a=f'f({a})'
    return a

def clause(name,lits,proof): return f'ir_step({name},clause([],[{",".join(lits)}]),proof({proof})).'
def source(name,lits): return f'ir_step({name},clause([],[{",".join(lits)}]),input(axiom,{name})).'

def case(depth,count,avatar=False,distinct=False):
    assert count%2 or distinct
    constants=[f'a{i}' for i in range(count+1)] if distinct else ['a','b']
    lhs=constants[0];rhs=constants[-1]
    equalities=[eq(constants[i],constants[i+1]) for i in range(count)] if distinct else [eq(lhs,rhs)]
    signatures=['micromath_ir(1).']+[f"signature({c},[],[],'$i')." for c in constants]
    signatures += ["signature(f,[],['$i'],'$i').","signature(p,[],['$i'],'$o')."]
    start=f'p({ff(lhs,depth)})';end=f'p({ff(rhs,depth)})'
    smt=[];ir=[]
    for i,e in enumerate(equalities):
        # In the AVATAR variant the equality is activated by a real closed
        # component, discharged by a conflict clause before the SAT finish.
        name=f'e{i}'
        smt.append(f'cnf({name},axiom,{constants[i] if distinct else lhs} = {constants[i+1] if distinct else rhs}).')
        ir.append(source(name,[e]))
    smt += [f'cnf(pos,axiom,{start}).',f'cnf(neg,axiom,~{end}).']
    ir += [source('pos',[start]),source('neg',[nt(end)])]
    hole="'$VAR'(99)";motive=f'p({ff(hole,depth)})'
    chain='h(70)'
    for i in range(count):
        proof=f'h({i})' if distinct else 'h(0)'
        if not distinct and i%2: proof=app("'$sym'",["'$i'",lhs,rhs],[proof])
        chain=f"rewrite(:({hole},'$i'),{motive},{proof},{chain})"
    finish=app('neg',proofs=[lam('h(71)',nt(end),app('h(71)',proofs=[chain]))])
    finish=app('pos',proofs=[lam('h(70)',start,finish)])
    if not avatar:
        for i in reversed(range(len(equalities))): finish=app(f'e{i}',proofs=[lam(f'h({i})',equalities[i],finish)])
        ir.append(clause('done',[],finish));ir.append('end(done).')
    else:
        assert not distinct
        signatures.append("signature(split,[],[],'$o').")
        ir.append(f'ir_step(split_def,formula(<=>(split,{equalities[0]})),split_def(split,clause([],[{equalities[0]}]))).')
        component=app('h(81)',proofs=[lam('h(82)','split',app('h(82)',proofs=['h(80)']))])
        component=lam('h(80)',nt(equalities[0]),lam('h(81)',nt(nt('split')),component))
        ir.append(clause('component',[equalities[0],nt('split')],component))
        conflict=lam('h(83)',nt(nt('split')),app('component',proofs=[lam('h(0)',equalities[0],finish),'h(83)']))
        ir.append(clause('conflict',[nt('split')],conflict))
        # Activate the split from the input equality, preserving Isinglass's
        # continuation view of a split atom.
        introduce=lam('h(85)',nt(equalities[0]),app('h(85)',proofs=['h(84)']))
        final=app('e0',proofs=[lam('h(84)',equalities[0],app('conflict',proofs=[lam('h(86)',nt('split'),app('h(86)',proofs=[introduce]))]))])
        ir.append(clause('done',[],final));ir.append('end(done).')
    return '\n'.join(smt)+'\n','\n'.join(signatures+ir)+'\n'

def varied_case(depth=64,count=33):
    problem,ir=case(depth,1,True)
    v="'$VAR'(99)";w="'$VAR'(98)";chain='h(70)'
    for i in range(count):
        k=i%depth
        a,b=('a','b') if not i%2 else ('b','a')
        equality='h(0)' if not i%2 else app("'$sym'",["'$i'",'a','b'],['h(0)'])
        refl=app("'$refl'",["'$i'",ff(a,k)])
        lifted=f"rewrite(:({v},'$i'),{eq(ff(a,k),ff(v,k))},{equality},{refl})"
        chain=f"rewrite(:({w},'$i'),p({ff(w,depth-k)}),{lifted},{chain})"
    end=f'p({ff("b",depth)})';start=f'p({ff("a",depth)})'
    finish=app('neg',proofs=[lam('h(71)',nt(end),app('h(71)',proofs=[chain]))])
    finish=app('pos',proofs=[lam('h(70)',start,finish)])
    conflict=lam('h(83)',nt(nt('split')),app('component',proofs=[lam('h(0)',eq('a','b'),finish),'h(83)']))
    lines=ir.splitlines()
    lines=[clause('conflict',[nt('split')],conflict) if line.startswith('ir_step(conflict,') else line for line in lines]
    return problem,'\n'.join(lines)+'\n'

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--report',type=Path)
    p.add_argument('--stress',action='store_true')
    p.add_argument('--fixtures',action='store_true')
    p.add_argument('--isolate-boundaries',action='store_true',help='also measure a passive extra parameter and baseline atoms without conflict restriction')
    p.add_argument('--prover',default='./tptp/prove-ir')
    options=p.parse_args();report={}
    with tempfile.TemporaryDirectory(prefix='micromath-extra-') as directory:
        d=Path(directory);call('./build-axioms','--fragment','quantifiers',d/'axioms.umd')
        def compare(name,problem,ir):
            (d/'problem.p').write_text(problem);(d/'proof.mir').write_text(ir)
            call('./tptp/build-challenge',d/'axioms.umd',d/'problem.p',d/'challenge.umd')
            row={}
            modes=[('conditional',['--avatar=clause','--conditional-rewrites']),('fixed',['--avatar=clause']),('auto',[])]
            if options.isolate_boundaries:
                modes += [('passive',['--extra-assumptions=passive']),
                          ('baseline',['--extra-assumptions=baseline'])]
            modes.append(('extra',['--extra-assumptions']))
            for mode,flags in modes:
                start=time.monotonic()
                r=call(options.prover,d/'challenge.umd',d/'proof.mir',d/'solution.ump','--costs',*flags)
                elapsed=time.monotonic()-start
                assert call('./check-solution',d/'challenge.umd',d/'solution.ump').stdout.strip()=='challenge proven'
                preparation,replay,steps=map(int,re.findall(r'(?:Preparation|Replay|Certificate): (\d+)',r.stderr))
                row[mode]=dict(preparation=preparation,replay=replay,steps=steps,bytes=(d/'solution.ump').stat().st_size,seconds=elapsed)
                match=re.search(r'Equality rewriting: (\d+) native rewrites; (\d+) unit requests, (\d+) cache hits; (\d+) fallback lemma steps, (\d+) unit discharge steps',r.stderr)
                if match: row[mode]['detail']=dict(zip(['rewrites','unit_requests','unit_hits','fallback_lemmas','unit_discharge'],map(int,match.groups())))
                match=re.search(r'Model boundaries: (\d+) AVATAR entries \((\d+) steps\), contradiction discharge (\d+) steps',r.stderr)
                if match: row[mode]['boundaries']=dict(zip(['entries','entry_steps','discharge_steps'],map(int,match.groups())))
                match=re.search(r'Problem work excluding library: (\d+) kernel steps',r.stderr)
                assert match,r.stderr
                row[mode]['problem_steps']=int(match[1])
                if mode in ('passive','baseline'):
                    assert row[mode]['boundaries']['entries']==0
                match=re.search(r'AVATAR plan: (\d+) conflicts, (\d+) selected',r.stderr)
                if match: row[mode]['plan']=dict(zip(['conflicts','guard'],map(int,match.groups())))
                matches=re.findall(r'AVATAR conflict (\S+): (guard|clause); (\d+) steps \(entry (\d+), discharge (\d+)\)',r.stderr)
                row[mode]['conflicts']=[dict(name=n,mode=m,steps=int(t),entry=int(e),discharge=int(x)) for n,m,t,e,x in matches]
                match=re.search(r'Model agreement: (\d+) symbol lemmas, (\d+) cached applications',r.stderr)
                if match: row[mode]['agreement']=dict(zip(['lemmas','hits'],map(int,match.groups())))
                match=re.search(r'Parameter transport: (\d+) bodies, (\d+) cached nodes, (\d+) cache hits; representation (\d+) steps, bridges (\d+) steps',r.stderr)
                if match: row[mode]['parameter']=dict(zip(['bodies','nodes','hits','representation','bridges'],map(int,match.groups())))
                match=re.search(r'Branch substitutions: (\d+) terms, (\d+) facts, (\d+) cache hits; (\d+) kernel steps',r.stderr)
                if match: row[mode]['substitution']=dict(zip(['terms','facts','hits','steps'],map(int,match.groups())))
                if mode=='passive':
                    assert row[mode]['agreement']['lemmas']==0
            if options.isolate_boundaries:
                print(f'{name}: passive {row["passive"]["replay"]}, baseline {row["baseline"]["replay"]} replay steps',flush=True)
            report[name]=row
            print(f'{name}: replay conditional {row["conditional"]["replay"]}, clause {row["fixed"]["replay"]}, guard {row["extra"]["replay"]}, auto {row["auto"]["replay"]}; auto certificate {row["auto"]["steps"]} steps / {row["auto"]["bytes"]} bytes',flush=True)
        depths=[1,4,16,64] if options.stress else [1,8]
        counts=[1,3,9,33] if options.stress else [1,9]
        for depth in depths:
            for count in counts:
                for avatar in (False,True):
                    compare(f'{"avatar" if avatar else "plain"}-d{depth}-n{count}',*case(depth,count,avatar))
            if options.stress:
                for count in [3,9,33]: compare(f'distinct-d{depth}-n{count}',*case(depth,count,distinct=True))
        # Fixed and extra models both use exact equalities for global units.
        # The conditional mode remains a reference for this optimization.
        for depth in depths:
            for n in counts:
                fixed=report[f'plain-d{depth}-n{n}']['fixed']
                assert fixed['detail']['rewrites']==n
        # Rewrites never enter or leave an interpretation. Increasing their
        # count must leave the number of AVATAR specializations unchanged.
        for depth in depths:
            entries=[report[f'avatar-d{depth}-n{n}']['extra']['boundaries']['entries'] for n in counts]
            assert entries[0]>0 and len(set(entries))==1, entries
            for n in counts:
                detail=report[f'plain-d{depth}-n{n}']['extra']
                assert detail['boundaries']['entries']==0
                assert detail['detail']['rewrites']==n
                assert report[f'avatar-d{depth}-n{n}']['extra']['detail']['rewrites']==n
        # Distinct components share parameter-body analysis and evaluation
        # equations. The opaque bridge has bounded cost per component,
        # independent of the number of nested function applications.
        for count in (2,12):
            problem,ir=case(1,1,True)
            signatures=[];definitions=[]
            for i in range(count):
                name=f'extra_split_{i}'
                atom=eq(ff('a',i+1),ff('b',i+1))
                signatures.append(f"signature({name},[],[],'$o').")
                definitions.append(f'ir_step({name}_def,formula(<=>( {name},{atom})),split_def({name},clause([],[{atom}]))).')
            pos=ir.index('ir_step(')
            ir=ir[:pos]+'\n'.join(signatures)+'\n'+ir[pos:]
            pos=ir.index('ir_step(component,')
            ir=ir[:pos]+'\n'.join(definitions)+'\n'+ir[pos:]
            compare(f'agreement-reuse-{count}',problem,ir)
        short=report['agreement-reuse-2']['extra']['parameter']
        long=report['agreement-reuse-12']['extra']['parameter']
        assert long['bodies']==short['bodies']+10, (short,long)
        assert long['hits']>short['hits']>0, (short,long)
        assert long['bridges']-short['bridges']==10*144, (short,long)
        compare('varied-transports',*varied_case())
        assert report['varied-transports']['auto']['plan']['guard']==1
        assert report['varied-transports']['auto']['problem_steps']<report['varied-transports']['fixed']['problem_steps']
        # One expensive equality conflict and one cheap conflict in either
        # order: automatic replay must keep both interpretations separate.
        for cold_first in [True,False]:
            problem,ir=varied_case()
            e=eq('a','b')
            problem+='cnf(neq,axiom,a != b).\n'
            extra=source('neq',[nt(e)])+'\n'
            cold=lam('h(93)',nt(nt('split')),
                app('neq',proofs=[lam('h(90)',nt(e),
                    app('component',proofs=[lam('h(91)',e,
                        app('h(90)',proofs=['h(91)'])),'h(93)']))]))
            extra+=clause('cold_conflict',[nt('split')],cold)+'\n'
            at=ir.index('ir_step(conflict,' if cold_first else 'ir_step(done,')
            ir=ir[:at]+extra+ir[at:]
            name='mixed-cold-first' if cold_first else 'mixed-guard-first'
            compare(name,problem,ir)
            automatic=report[name]['auto']
            assert automatic['plan']['guard']==1,automatic
            routes={c['name']:c['mode'] for c in automatic['conflicts']}
            assert routes['conflict']=='guard' and routes['cold_conflict']=='clause',routes
        if options.fixtures:
            examples=runpy.run_path(str(ROOT/'tptp/test-ir.py'))['EXAMPLES']+runpy.run_path(str(ROOT/'tptp/test-avatar.py'))['FIXTURES']
            for name,source_path in examples:
                # Existing included problems must retain their source pathname.
                problem=ROOT/'tptp/examples'/source_path
                ir=(ROOT/'tptp/examples/ir'/f'{name}.mir').read_text()
                # Use a TPTP include to preserve relative corpus resolution.
                compare(name,f"include('{problem}').\n",ir)
    if options.report: options.report.write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__': main()
