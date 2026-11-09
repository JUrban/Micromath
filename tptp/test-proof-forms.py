#!/usr/bin/env python3
"""Exercise Isinglass proof constructors independently of Vampire heuristics."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent

def app(head, proofs=(), terms=()):
    return f"app({head},[{','.join(terms)}],[{','.join(proofs)}])"

def implies(a,b): return f"'=>'({a},{b})"
def neg(a): return f'~({a})'
def lam(h,a,p): return f'lam({h},{a},{p})'
def let(h,a,v,b): return f'let({h},{a},{v},{b})'
def eq(a,b): return f"'$='('$i',{a},{b})"
def all_(a): return f"!([:('$BOUND'(0),'$i')],{a})"
def ex(a): return f"?([:('$BOUND'(0),'$i')],{a})"
ZERO="'$false'"

def run(*args, ok=True):
    p=subprocess.run(list(map(str,args)),cwd=ROOT,capture_output=True,text=True,timeout=60)
    if (p.returncode==0)!=ok or p.returncode<0:
        raise AssertionError(f'{args}: {p.returncode}\n{p.stdout}{p.stderr}')
    return p

# IR formulas already use the prefix syntax which the TPTP parser does not.
# Fixtures supply both presentations explicitly to keep the input independent.
def fixture(premises, proof, extra=(), signatures=()):
    problem='\n'.join(f'fof({name},axiom,{text}).' for name,text,_ in premises)+'\n'
    lines=['micromath_ir(1).']+list(signatures)
    lines += [f'ir_step({name},formula({form}),input(axiom,{name})).' for name,_,form in premises]
    lines += list(extra)+[f'ir_step(done,clause([],[]),proof({proof})).','end(done).']
    return problem,'\n'.join(lines)+'\n'


def cases():
    sig=["signature(p,[],[],'$o').","signature(q,[],[],'$o')."]
    for rule, text, formula, branches in [
        ('and','p & q',"'&'(p,q)",[("p => (q => $false)",implies('p',implies('q',ZERO)))]),
        ('or','p | q',"'|'(p,q)",[("p => $false",implies('p',ZERO)),("q => $false",implies('q',ZERO))]),
        ('imp','p => q',implies('p','q'),[("~p => $false",implies(neg('p'),ZERO)),("q => $false",implies('q',ZERO))]),
        ('iff','p <=> q',"'<=>'(p,q)",[("p => (q => $false)",implies('p',implies('q',ZERO))),("~p => (~q => $false)",implies(neg('p'),implies(neg('q'),ZERO)))]),
        ('nand','~(p & q)',neg("'&'(p,q)"),[("~p => $false",implies(neg('p'),ZERO)),("~q => $false",implies(neg('q'),ZERO))]),
        ('nor','~(p | q)',neg("'|'(p,q)"),[("~p => (~q => $false)",implies(neg('p'),implies(neg('q'),ZERO)))]),
        ('nimp','~(p => q)',neg(implies('p','q')),[("p => (~q => $false)",implies('p',implies(neg('q'),ZERO)))]),
        ('niff','~(p <=> q)',neg("'<=>'(p,q)"),[("p => (~q => $false)",implies('p',implies(neg('q'),ZERO))),("~p => (q => $false)",implies(neg('p'),implies('q',ZERO)))])]:
        premises=[('source',text,formula)]+[(f'b{i}',t,f) for i,(t,f) in enumerate(branches)]
        ps=[app('source')]+[app(f'b{i}') for i in range(len(branches))]
        for supplied in range(len(branches)+1):
            p=app(f"'${rule}'",ps[:supplied+1])
            if supplied<len(branches):
                type_=ZERO
                for _,b in reversed(branches[supplied:]): type_=implies(b,type_)
                p=let('h(90)',type_,p,app('h(90)',ps[supplied+1:]))
            yield f'{rule}-{supplied}',fixture(premises,p,signatures=sig)
    yield 'negative-reference',fixture([('yes','p','p'),('no','~p',neg('p'))],app('no',[app('yes')]),signatures=sig[:1])
    # Infer the nested continuation type: nimp supplies A, not ~~A.
    pq="'&'(p,q)"
    branch=lam('h(0)',"'$inferred'",lam('h(1)',"'$inferred'",
        app("'$and'",['h(0)',lam('h(2)','p',lam('h(3)','q',app('no',['h(2)'])))])))
    yield 'nimp-compound-continuation',fixture(
        [('source','~((p & q) => q)',neg(implies(pq,'q'))),('no','~p',neg('p'))],
        app("'$nimp'",[app('source'),branch]),signatures=sig)
    # The challenge groups n-ary conjunctions in a balanced tree; an input
    # proof can use the right-associated binary presentation instead.
    qs=[all_(f"{name}('$BOUND'(0))") for name in ('q','r','s','t')]
    grouped=f"'&'({qs[0]},'&'({qs[1]},'&'({qs[2]},{qs[3]})))"
    signs=["signature(p,[],[],'$o')."]+[f"signature({name},[],['$i'],'$o')." for name in ('q','r','s','t')]
    yield 'balanced-quantified-input',fixture(
        [('shape','(![X]:q(X)) & (![X]:r(X)) & (![X]:s(X)) & (![X]:t(X))',grouped),
         ('yes','p','p'),('no','~p',neg('p'))],app('no',[app('yes')]),signatures=signs)
    # Use the aligned input in the refutation. Each quantified leaf needs a
    # checked comparison, while the balanced challenge and IR spine differ.
    for width in (8,32,128):
        leaves=[all_(f"p{i}('$BOUND'(0))") for i in range(width)]
        tail=leaves[-1]
        for leaf in reversed(leaves[1:-1]): tail=f"'&'({leaf},{tail})"
        grouped=f"'&'({leaves[0]},{tail})"
        wide_signs=["signature(a,[],[],'$i')."]+[f"signature(p{i},[],['$i'],'$o')." for i in range(width)]
        source=' & '.join(f'(![X]:p{i}(X))' for i in range(width))
        proof=app("'$and'",[app('shape'),lam('h(0)',leaves[0],lam('h(1)',tail,
                  app('no',[app('h(0)',terms=['a'])])))])
        yield f'association-scaling-{width}',fixture(
            [('shape',source,grouped),('no','~p0(a)',neg('p0(a)'))],proof,signatures=wide_signs)
    q,r=ex("q('$BOUND'(0))"),ex("r('$BOUND'(0))")
    yield 'quantified-xor-input',fixture(
        [('shape','(?[X]:q(X)) <~> (?[Y]:r(Y))',neg(f"'<=>'({q},{r})")),
         ('yes','p','p'),('no','~p',neg('p'))],app('no',[app('yes')]),signatures=signs[:3])
    yield 'negative-tail',fixture([('f','p => ~q',implies('p',neg('q'))),('yes','p','p'),('qyes','q','q')],app('f',[app('yes'),app('qyes')]),signatures=sig)
    isigs=["signature(a,[],[],'$i').","signature(p,[],['$i'],'$o')."]
    x="'$BOUND'(0)";px=f'p({x})'
    for rule,text,source,conttext,cont in [
        ('ex','?[X]:p(X)',ex(px),'![X]:(p(X) => $false)',all_(implies(px,ZERO))),
        ('nall','~(![X]:p(X))',neg(all_(px)),'![X]:(~p(X) => $false)',all_(implies(neg(px),ZERO)))]:
        premises=[('source',text,source),('branch',conttext,cont)]
        for partial in (False,True):
            p=app(f"'${rule}'",[app('source')]+([] if partial else [app('branch')]))
            if partial:p=let('h(90)',implies(cont,ZERO),p,app('h(90)',[app('branch')]))
            yield f'{rule}-'+('partial' if partial else 'reference'),fixture(premises,p,signatures=isigs[1:])
    p=let('h(90)',all_(neg(px)),app("'$nex'",[app('no')]),app('h(90)',[app('yes')],['a']))
    yield 'nex-apply-negative',fixture([('no','~(?[X]:p(X))',neg(ex(px))),('yes','p(a)','p(a)')],p,signatures=isigs)
    for mode in ('sym-proof','sym-objects','refl-object'):
        esig=["signature(a,[],[],'$i').","signature(b,[],[],'$i')."]
        if mode.startswith('sym'):
            premises=[('e','a=b',eq('a','b')),('n','b!=a',neg(eq('b','a')))]
            type_=implies(eq('a','b'),eq('b','a'))
            ts=["'$i'",'a','b']
            if mode=='sym-objects':
                x,y="'$BOUND'(1)","'$BOUND'(0)";type_=f"!([:({x},'$i'),:({y},'$i')],{implies(eq(x,y),eq(y,x))})";ts=["'$i'"]
            value=app("'$sym'",terms=ts)
            use=app('h(90)',[app('e')],['a','b'] if mode=='sym-objects' else [])
        else:
            premises=[('n','a!=a',neg(eq('a','a'))),('unused','b=b',eq('b','b'))]
            x="'$BOUND'(0)"
            type_=all_(eq(x,x));value=app("'$refl'",terms=["'$i'"]);use=app('h(90)',terms=['a'])
        yield mode,fixture(premises,let('h(90)',type_,value,app('n',[use])),signatures=esig)
    for tail in (False,True):
        form=implies('p','q') if tail else 'p'
        text='(p => q)' if tail else 'p'
        ps=[('nn',f'~~{text}',neg(neg(form))),('no','~q' if tail else '~p',neg('q' if tail else 'p'))]
        if tail:ps.append(('yes','p','p'))
        value=app("'$dne'",terms=[form])
        use=app('h(90)',[app('nn')]+([app('yes')] if tail else []))
        yield 'dne-'+str(tail),fixture(ps,let('h(90)',implies(neg(neg(form)),form),value,app('no',[use])),signatures=sig if tail else sig[:1])
    # Primitive result itself can be a function; extra proof arguments must
    # apply that result, not be misread as extra primitive premises.
    yield 'dne-extra-argument',fixture([('nn','~~(p => q)',neg(neg(implies('p','q')))),('p0','p','p'),('no','~q',neg('q'))],app('no',[app("'$dne'",[app('nn'),app('p0')],[implies('p','q')])]),signatures=sig)
    yield 'trivial',fixture([('no','~$true',neg("'$true'"))],app('no',[app("'$trivial'")]))
    # Explicit object lambda returning a residual universal reference.
    x,y="'$BOUND'(1)","'$BOUND'(0)";rr=f"r({x},{y})";allrr=f"!([:({x},'$i'),:({y},'$i')],{rr})"
    inner=app('source',terms=["'$VAR'(8)"])
    proof=lam("'$VAR'(8)","'$i'",inner)
    extra=[f'ir_step(copy,formula({allrr}),proof({proof})).']
    yield 'partial-universal-lambda',fixture([('source','![X,Y]:r(X,Y)',allrr),('no','~r(a,a)',neg('r(a,a)'))],app('no',[app('copy',terms=['a','a'])]),extra,["signature(a,[],[],'$i').","signature(r,[],['$i','$i'],'$o')."])

    # Packed quantifiers with a proof-valued continuation consume one
    # Isinglass binder at a time, despite one Micromath tuple binder.
    x,y="'$BOUND'(1)","'$BOUND'(0)"
    bs=f"[:({x},'$i'),:({y},'$i')]";r=f'r({x},{y})'
    for rule in ('ex','nall'):
        if rule=='ex':
            source=f'?({bs},{r})';cont=f"!([:({x},'$i')],'=>'(?([:({y},'$i')],{r}),{ZERO}))"
            texts=('?[X,Y]:r(X,Y)','![X]:((?[Y]:r(X,Y)) => $false)')
        else:
            source=f'~(!({bs},{r}))';cont=f"!([:({x},'$i')],'=>'(~(!([:({y},'$i')],{r})),{ZERO}))"
            texts=('~(![X,Y]:r(X,Y))','![X]:(~(![Y]:r(X,Y)) => $false)')
        premises=[('source',texts[0],source),('branch',texts[1],cont)]
        yield rule+'-packed-reference',fixture(premises,app(f"'${rule}'",[app('source'),app('branch')]),signatures=["signature(r,[],['$i','$i'],'$o')."])
    # A non-lambda, non-reference continuation (a proof let).
    value=let('h(7)',implies('p',ZERO),app('no'), 'h(7)')
    yield 'let-continuation',fixture([('source','p | q',"'|'(p,q)"),('no','p => $false',implies('p',ZERO)),('nq','q => $false',implies('q',ZERO))],app("'$or'",[app('source'),value,app('nq')]),signatures=sig)
    # Partial object instantiation of a clause, rather than a FOF formula.
    problem='cnf(source,axiom,r(X,Y)).\nfof(no,axiom,~r(a,a)).\n'
    x,y="'$VAR'(0)","'$VAR'(1)"
    v="'$BOUND'(0)";residual=all_(implies(neg(f'r(a,{v})'),ZERO))
    ir=("micromath_ir(1).\nsignature(a,[],[],'$i').\nsignature(r,[],['$i','$i'],'$o').\n"
        f"ir_step(source,clause([:({x},'$i'),:({y},'$i')],[r({x},{y})]),input(axiom,source)).\n"
        "ir_step(no,formula(~(r(a,a))),input(axiom,no)).\n"
        f"ir_step(part,formula({residual}),proof({app('source',terms=['a'])})).\n"
        f"ir_step(done,clause([],[]),proof({app('part',[app('no')],['a'])})).\nend(done).\n")
    yield 'partial-clause-objects',(problem,ir)
    # Source clause binders and the caller's object variables may have the
    # same IDs. Substitution must be simultaneous: x->y,y->x swaps them,
    # rather than rewriting the inserted y a second time.
    problem=('cnf(source,axiom,r(X,Y)).\nfof(no,axiom,![X,Y]:~r(X,Y)).\n'
             'cnf(names,axiom,r(a,b)|~r(a,b)).\n')
    swapped=app('source',[lam('h(0)',"'$inferred'",app('no',['h(0)'],[y,x]))],[y,x])
    copy=lam(x,"'$i'",lam(y,"'$i'",swapped))
    ir=("micromath_ir(1).\nsignature(a,[],[],'$i').\nsignature(b,[],[],'$i').\nsignature(r,[],['$i','$i'],'$o').\n"
        f"ir_step(source,clause([:({x},'$i'),:({y},'$i')],[r({x},{y})]),input(axiom,source)).\n"
        "ir_step(no,formula(!([:('$BOUND'(1),'$i'),:('$BOUND'(0),'$i')],~(r('$BOUND'(1),'$BOUND'(0))))),input(axiom,no)).\n"
        f"ir_step(copy,clause([:({x},'$i'),:({y},'$i')],[]),proof({copy})).\n"
        f"ir_step(done,clause([],[]),proof({app('copy',terms=['b','a'])})).\nend(done).\n")
    yield 'simultaneous-clause-arguments',(problem,ir)
    # Nullary predicates beneath quantifiers used to request the wrong
    # context law for the packed model guard.
    v="'$BOUND'(0)";e=eq(f'f({v})',f'g({v})')
    source=all_(f"'|'({e},r)")
    premises=[('source','![V]:(f(V)=g(V) | r)',source),('ne','f(a)!=g(a)',neg(eq('f(a)','g(a)'))),('nr','~r',neg('r'))]
    proof=app("'$or'",[app('source',terms=['a']),lam('h(1)',eq('f(a)','g(a)'),app('ne',['h(1)'])),lam('h(2)','r',app('nr',['h(2)']))])
    signs=["signature(a,[],[],'$i').","signature(f,[],['$i'],'$i').","signature(g,[],['$i'],'$i').","signature(r,[],[],'$o')."]
    yield 'quantified-nullary',fixture(premises,proof,signatures=signs)

    x="'$BOUND'(0)";q=all_(f'p({x})')
    premises=[('nn','~~(![X]:p(X))',neg(neg(q))),('no','~p(a)',neg('p(a)'))]
    value=app("'$dne'",terms=[q])
    proof=let('h(90)',implies(neg(neg(q)),q),value,
              let('h(91)',q,app('h(90)',[app('nn')]),app('no',[app('h(91)',terms=['a'])])))
    yield 'dne-quantified-result',fixture(premises,proof,signatures=isigs)
    x="'$BOUND'(0)";q=all_(f'q({x})')
    proof=lam('h(0)','p',lam("'$VAR'(0)","'$i'",app('source',terms=["'$VAR'(0)"])))
    extra=[f'ir_step(copy,formula({implies("p",q)}),proof({proof})).']
    final=let('h(1)',q,app('copy',[app('p0')]),app('no',[app('h(1)',terms=['a'])]))
    premises=[('source','![X]:q(X)',q),('p0','p','p'),('no','~q(a)',neg('q(a)'))]
    yield 'lambda-universal-result',fixture(premises,final,extra,["signature(a,[],[],'$i').","signature(p,[],[],'$o').","signature(q,[],['$i'],'$o')."])


UPSTREAM_CHECK = r"""
:- use_module(library(varnumbers)).
:- initialization(main,main).
load(S) :- read_term(S,T,[]), (T == end_of_file -> true ; put(T),load(S)).
put(signature(N,P,A,S)) :- !,db:record(symbol(N,P,A,S)).
put(ir_step(N,C,J)) :- !,db:record(ir_step(N,C,J)),
  (C=clause(_,_) -> varnumbers(C,D);D=C),db:record(step(N,D,J)).
put(_).
main :- current_prolog_flag(argv,[Root,P]),
  directory_file_path(Root,'src/checker.pl',Checker),use_module(Checker),
  open(P,read,S),load(S),close(S),(checker:emit_checker -> halt(0);halt(1)).
"""

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prover',default='./tptp/prove-ir')
    parser.add_argument('--report',type=Path)
    parser.add_argument('--isinglass',type=Path,help='also validate fixtures with the upstream checker (requires swipl)')
    options=parser.parse_args();report={}
    with tempfile.TemporaryDirectory(prefix='tptp-forms-') as tmp:
        d=Path(tmp);(d/'upstream.pl').write_text(UPSTREAM_CHECK)
        run('./build-axioms','--fragment','quantifiers',d/'axioms.umd')
        for name,(problem,ir) in cases():
            (d/'input.p').write_text(problem);(d/'proof.mir').write_text(ir)
            if options.isinglass:
                run('swipl','-q','-s',d/'upstream.pl','--',options.isinglass.resolve(),d/'proof.mir')
            run('./tptp/build-challenge',d/'axioms.umd',d/'input.p',d/'challenge.umd')
            for mode,flags in [('clause',['--avatar=clause']),('guard',['--avatar=guard'])]:
                scaling=name.startswith('association-scaling-')
                r=run(options.prover,d/'challenge.umd',d/'proof.mir',d/'proof.ump',*flags,
                      *(['--raw','--costs'] if scaling else []))
                assert run('./check-solution',d/'challenge.umd',d/'proof.ump').stdout.strip()=='challenge proven'
                report[name+'/'+mode]={k:int(v) for k,v in re.findall(r'(Preparation|Replay|Certificate): (\d+)',r.stderr)}
                if scaling:
                    report[name+'/'+mode]['alignment']=int(re.search(r'  shape: (\d+) kernel steps',r.stderr)[1])
            print(name,report[name+'/clause'],flush=True)
        for mode in ('clause','guard'):
            alignment=[report[f'association-scaling-{n}/{mode}']['alignment'] for n in (8,32,128)]
            assert all(b<6*a for a,b in zip(alignment,alignment[1:])),alignment
        problem,ir=dict(cases())['negative-reference']
        (d/'input.p').write_text(problem)
        run('./tptp/build-challenge',d/'axioms.umd',d/'input.p',d/'challenge.umd')
        original=app('no',[app('yes')])
        bad={
            'missing-premise':app("'$or'"),
            'extra-proof':app('no',[app('yes'),app('yes')]),
            'unknown-reference':app('missing'),
            'bad-rewrite-binder':f'rewrite(bad,p,{app("yes")},{app("yes")})',
            'uninstantiated-type':app("'$refl'"),
        }
        for name,value in bad.items():
            text=ir.replace(original,value);assert text!=ir,name
            (d/'proof.mir').write_text(text)
            run(options.prover,d/'challenge.umd',d/'proof.mir',d/'bad.ump',ok=False)
        print(f'{len(bad)} invalid/unsupported proof forms rejected')
    if options.report:
        options.report.parent.mkdir(parents=True,exist_ok=True)
        options.report.write_text(json.dumps(report,indent=2)+'\n')
    print(f'{len(report)} proof-form certificates checked')

if __name__=='__main__':main()
