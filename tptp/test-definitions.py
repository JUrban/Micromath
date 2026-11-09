#!/usr/bin/env python3
"""Definition layouts: kernel-checked edge cases and DAG scaling regressions."""
import argparse
import json
from pathlib import Path
import re
import tempfile
import subprocess
import time

ROOT = Path(__file__).resolve().parent.parent

def run(*args, ok=True):
    p = subprocess.run(list(map(str, args)), cwd=ROOT, capture_output=True,
                       text=True, timeout=60)
    if (p.returncode == 0) != ok or p.returncode < 0:
        raise AssertionError(f'{args}: exit {p.returncode}\n{p.stdout}{p.stderr}')
    return p

FIXTURES = {
    'predicate': """micromath_ir(1).
signature(a,[],[],'$i').
signature(f,[],['$i'],'$i').
signature(p,[],['$i'],'$o').
signature(q,[],['$i'],'$o').
signature(qf,[],['$i'],'$o').
ir_step(f2,clause([:('$VAR'(0),'$i')],[q(f('$VAR'(0))),~(p('$VAR'(0)))]),input(axiom,b)).
ir_step(qf_def,formula(!([:('$BOUND'(0),'$i')],<=>(qf('$BOUND'(0)),q(f('$BOUND'(0)))))),definition(qf,[:('$VAR'(7),'$i')],q(f('$VAR'(7))))).
ir_step(f3,clause([],[~(q(f(a)))]),input(axiom,c)).
ir_step(f4,clause([],[~(p(a))]),proof(lam(h(0),~(~(p(a))),app(f2,[a],[lam(h(1),qf(a),app(f3,[],[lam(h(2),~(qf(a)),app(h(2),[],[h(1)]))])),h(0)])))).
ir_step(f1,clause([],[p(a)]),input(axiom,a)).
ir_step(f5,clause([],[]),proof(app(f1,[],[lam(h(0),p(a),app(f4,[],[lam(h(1),~(p(a)),app(h(1),[],[h(0)]))]))]))).
end(f5).
""",
    'function': """micromath_ir(1).
signature(a,[],[],'$i').
signature(f,[],['$i'],'$i').
signature(p,[],['$i'],'$o').
signature(q,[],['$i'],'$o').
signature(g,[],['$i'],'$i').
ir_step(f2,clause([:('$VAR'(0),'$i')],[q(f('$VAR'(0))),~(p('$VAR'(0)))]),input(axiom,b)).
ir_step(g_def,clause([:('$VAR'(7),'$i')],['$='('$i',g('$VAR'(7)),f('$VAR'(7)))]),definition(g,[:('$VAR'(7),'$i')],f('$VAR'(7)))).
ir_step(f3,clause([],[~(q(f(a)))]),input(axiom,c)).
ir_step(f4,clause([],[~(p(a))]),proof(lam(h(0),~(~(p(a))),app(f2,[a],[lam(h(1),q(g(a)),app(f3,[],[lam(h(2),~(q(g(a))),app(h(2),[],[h(1)]))])),h(0)])))).
ir_step(f1,clause([],[p(a)]),input(axiom,a)).
ir_step(f5,clause([],[]),proof(app(f1,[],[lam(h(0),p(a),app(f4,[],[lam(h(1),~(p(a)),app(h(1),[],[h(0)]))]))]))).
end(f5).
""",
    'unused': """micromath_ir(1).
signature(a,[],[],'$i').
signature(f,[],['$i'],'$i').
signature(p,[],['$i'],'$o').
signature(q,[],['$i'],'$o').
signature(qf,[],['$i','$i'],'$o').
ir_step(f2,clause([:('$VAR'(0),'$i')],[q(f('$VAR'(0))),~(p('$VAR'(0)))]),input(axiom,b)).
ir_step(qf_def,formula(!([:('$BOUND'(0),'$i'),:('$BOUND'(1),'$i')],<=>(qf('$BOUND'(0),'$BOUND'(1)),q(f('$BOUND'(1)))))),definition(qf,[:('$VAR'(7),'$i'),:('$VAR'(8),'$i')],q(f('$VAR'(8))))).
ir_step(f3,clause([],[~(q(f(a)))]),input(axiom,c)).
ir_step(f4,clause([],[~(p(a))]),proof(lam(h(0),~(~(p(a))),app(f2,[a],[lam(h(1),qf(f(a),a),app(f3,[],[lam(h(2),~(qf(a,a)),app(h(2),[],[h(1)]))])),h(0)])))).
ir_step(f1,clause([],[p(a)]),input(axiom,a)).
ir_step(f5,clause([],[]),proof(app(f1,[],[lam(h(0),p(a),app(f4,[],[lam(h(1),~(p(a)),app(h(1),[],[h(0)]))]))]))).
end(f5).
""",
    'polarity': """micromath_ir(1).
signature(a,[],[],'$i').
signature(f,[],['$i'],'$i').
signature(p,[],['$i'],'$o').
signature(q,[],['$i'],'$o').
signature(np,[],['$i'],'$o').
ir_step(f2,clause([:('$VAR'(0),'$i')],[q(f('$VAR'(0))),~(p('$VAR'(0)))]),input(axiom,b)).
ir_step(f3,clause([],[~(q(f(a)))]),input(axiom,c)).
ir_step(np_def,formula(!([:('$BOUND'(0),'$i')],<=>(np('$BOUND'(0)),~(p('$BOUND'(0)))))),definition(np,[:('$VAR'(7),'$i')],~(p('$VAR'(7))))).
ir_step(f4,clause([],[np(a)]),proof(lam(h(0),~(np(a)),app(f2,[a],[lam(h(1),q(f(a)),app(f3,[],[lam(h(2),~(q(f(a))),app(h(2),[],[h(1)]))])),h(0)])))).
ir_step(f1,clause([],[p(a)]),input(axiom,a)).
ir_step(f5,clause([],[]),proof(app(f1,[],[lam(h(0),p(a),app(f4,[],[lam(h(1),np(a),app(h(1),[],[h(0)]))]))]))).
end(f5).
""",
    'reordered': """micromath_ir(1).
signature(a,[],[],'$i').
signature(b,[],[],'$i').
signature(c,[],[],'$i').
signature(r,[],['$i','$i'],'$o').
signature(s,[],['$i'],'$o').
signature(rp,[],['$i','$i'],'$o').
ir_step(f1,clause([:('$VAR'(0),'$i'),:('$VAR'(1),'$i'),:('$VAR'(2),'$i')],[r('$VAR'(0),'$VAR'(2)),s('$VAR'(1))]),input(axiom,a)).
ir_step(rp_def,formula(!([:('$BOUND'(0),'$i'),:('$BOUND'(1),'$i')],<=>(rp('$BOUND'(0),'$BOUND'(1)),r('$BOUND'(1),'$BOUND'(0))))),definition(rp,[:('$VAR'(8),'$i'),:('$VAR'(7),'$i')],r('$VAR'(7),'$VAR'(8)))).
ir_step(f2,clause([],[~(r(a,c))]),input(axiom,b)).
ir_step(f3,clause([],[~(s(b))]),input(axiom,c)).
ir_step(f4,clause([],[]),proof(app(f1,[a,b,c],[lam(h(0),rp(c,a),app(f2,[],[lam(h(1),~(rp(c,a)),app(h(1),[],[h(0)]))])),lam(h(2),s(b),app(f3,[],[lam(h(3),~(s(b)),app(h(3),[],[h(2)]))]))]))).
end(f4).
""",
    'quantified': """micromath_ir(1).
signature(a,[],[],'$i').
signature(b,[],[],'$i').
signature(r,[],['$i','$i'],'$o').
signature(qa,[],['$i'],'$o').
ir_step(f1,formula(!([:('$BOUND'(0),'$i'),:('$BOUND'(1),'$i')],r('$BOUND'(0),'$BOUND'(1)))),input(axiom,a)).
ir_step(qa_def,formula(!([:('$BOUND'(0),'$i')],<=>(qa('$BOUND'(0)),!([:('$BOUND'(1),'$i')],r('$BOUND'(0),'$BOUND'(1)))))),definition(qa,[:('$VAR'(7),'$i')],!([:('$BOUND'(0),'$i')],r('$VAR'(7),'$BOUND'(0))))).
ir_step(f2,formula(qa(a)),proof(app(f1,[a],[]))).
ir_step(f3,clause([],[~(r(a,b))]),input(axiom,b)).
ir_step(f4,clause([],[]),proof(app(f3,[],[lam(h(0),~(r(a,b)),app(h(0),[],[app(f2,[b],[])]))]))).
end(f4).
""",
    'rewrite': """micromath_ir(1).
signature(c,[],[],'$i').
signature(f,[],['$i'],'$i').
signature(g,[],['$i'],'$i').
ir_step(f2,clause([],[~($=('$i',f(f(f(c))),c))]),input(axiom,b)).
ir_step(f3,clause([],[~($=('$i',c,f(f(f(c)))))]),proof(lam(h(0),~(~($=('$i',c,f(f(f(c)))))),app(f2,[],[lam(h(1),~($=('$i',f(f(f(c))),c)),app(h(0),[],[lam(h(2),$=('$i',c,f(f(f(c)))),app(h(1),[],[app('$sym',['$i',c,f(f(f(c)))],[h(2)])]))]))])))).
ir_step(f1,clause([],[$=('$i',c,f(c))]),input(axiom,a)).
ir_step(g_def,clause([:('$VAR'(7),'$i')],['$='('$i',g('$VAR'(7)),f(f('$VAR'(7))))]),definition(g,[:('$VAR'(7),'$i')],f(f('$VAR'(7))))).
ir_step(f4,clause([],[~($=('$i',c,f(f(c))))]),proof(lam(h(0),~(~($=('$i',c,f(f(c))))),app(f3,[],[lam(h(1),~($=('$i',c,f(f(f(c))))),app(f1,[],[lam(h(2),$=('$i',c,f(c)),app(h(0),[],[rewrite(:('$VAR'(0),'$i'),~($=('$i',c,g('$VAR'(0)))),app('$sym',['$i',c,f(c)],[h(2)]),h(1))]))]))])))).
ir_step(f5,clause([],[~($=('$i',c,f(c)))]),proof(lam(h(0),~(~($=('$i',c,f(c)))),app(f4,[],[lam(h(1),~($=('$i',c,f(f(c)))),app(f1,[],[lam(h(2),$=('$i',c,f(c)),app(h(0),[],[rewrite(:('$VAR'(0),'$i'),~($=('$i',c,f('$VAR'(0)))),app('$sym',['$i',c,f(c)],[h(2)]),h(1))]))]))])))).
ir_step(f6,clause([],[]),proof(app(f1,[],[lam(h(0),$=('$i',c,f(c)),app(f5,[],[lam(h(1),~($=('$i',c,f(c))),app(h(1),[],[h(0)]))]))]))).
end(f6).
""",
    'proxy': """micromath_ir(1).
signature(c,[],[],'$i').
signature(f,[],['$i'],'$i').
signature(ep,[],['$i','$i'],'$o').
ir_step(f2,clause([],[~($=('$i',f(f(f(c))),c))]),input(axiom,b)).
ir_step(f3,clause([],[~($=('$i',c,f(f(f(c)))))]),proof(lam(h(0),~(~($=('$i',c,f(f(f(c)))))),app(f2,[],[lam(h(1),~($=('$i',f(f(f(c))),c)),app(h(0),[],[lam(h(2),$=('$i',c,f(f(f(c)))),app(h(1),[],[app('$sym',['$i',c,f(f(f(c)))],[h(2)])]))]))])))).
ir_step(f1,clause([],[$=('$i',c,f(c))]),input(axiom,a)).
ir_step(ep_def,formula(!([:('$BOUND'(0),'$i'),:('$BOUND'(1),'$i')],<=>(ep('$BOUND'(0),'$BOUND'(1)),'$='('$i','$BOUND'(0),'$BOUND'(1))))),definition(ep,[:('$VAR'(7),'$i'),:('$VAR'(8),'$i')],'$='('$i','$VAR'(7),'$VAR'(8)))).
ir_step(f4,clause([],[~($=('$i',c,f(f(c))))]),proof(lam(h(0),~(~($=('$i',c,f(f(c))))),app(f3,[],[lam(h(1),~($=('$i',c,f(f(f(c))))),app(f1,[],[lam(h(2),$=('$i',c,f(c)),app(h(0),[],[rewrite(:('$VAR'(0),'$i'),~(ep(c,f(f('$VAR'(0))))),app('$sym',['$i',c,f(c)],[h(2)]),h(1))]))]))])))).
ir_step(f5,clause([],[~($=('$i',c,f(c)))]),proof(lam(h(0),~(~($=('$i',c,f(c)))),app(f4,[],[lam(h(1),~($=('$i',c,f(f(c)))),app(f1,[],[lam(h(2),$=('$i',c,f(c)),app(h(0),[],[rewrite(:('$VAR'(0),'$i'),~($=('$i',c,f('$VAR'(0)))),app('$sym',['$i',c,f(c)],[h(2)]),h(1))]))]))])))).
ir_step(f6,clause([],[]),proof(app(f1,[],[lam(h(0),$=('$i',c,f(c)),app(f5,[],[lam(h(1),~($=('$i',c,f(c))),app(h(1),[],[h(0)]))]))]))).
end(f6).
""",
}

PROBLEMS = {'reordered': 'cnf(a,axiom,r(X,Z) | s(Y)).\ncnf(b,axiom,~r(a,c)).\ncnf(c,axiom,~s(b)).\n', 'quantified': 'fof(a,axiom,![X,Y]:r(X,Y)).\ncnf(b,axiom,~r(a,b)).\n'}


def stress(count, uses=16):
    lines = ['micromath_ir(1).', "signature(a,[],[],'$i').",
             "signature(h,[],['$i','$i'],'$i').", "signature(p,[],['$i'],'$o')."]
    lines += [f"signature(g{i},[],['$i'],'$i')." for i in range(count)]
    lines += ["ir_step(f1,clause([:('$VAR'(0),'$i')],[p('$VAR'(0))]),input(axiom,a)).",
              "ir_step(f2,clause([:('$VAR'(0),'$i')],[~(p('$VAR'(0)))]),input(axiom,b))."]
    for i in range(count):
        x = "'$VAR'(0)"
        child = f'g{i-1}({x})' if i else x
        body = f'h({child},{child})'
        lines += [f"ir_step(g{i}_def,clause([:({x},'$i')],['$='('$i',g{i}({x}),{body})]),definition(g{i},[:({x},'$i')],{body}))."]
    for i in range(uses):
        lines += [f"ir_step(use{i},clause([],[p(g{count-1}(a))]),proof(app(f1,[g{count-1}(a)],[])))."]
    value = f'g{count-1}(a)'
    lines += [f"ir_step(endproof,clause([],[]),proof(app(f1,[{value}],[lam(h(0),p({value}),app(f2,[{value}],[lam(h(1),~(p({value})),app(h(1),[],[h(0)]))]))]))).",
              'end(endproof).']
    return '\n'.join(lines) + '\n'


def boolean_stress(count):
    lines = ['micromath_ir(1).', "signature(a,[],[],'$i').",
             "signature(p,[],['$i'],'$o')."]
    lines += [f"signature(g{i},[],['$i'],'$o')." for i in range(count)]
    lines += ["ir_step(f1,clause([:('$VAR'(0),'$i')],[p('$VAR'(0))]),input(axiom,a)).",
              "ir_step(f2,clause([],[~(p(a))]),input(axiom,b))."]
    for i in range(count):
        def body(x):
            if not i:
                return f'p({x})'
            second = f'g{i-2}({x})' if i > 1 else f'p({x})'
            return f'&(g{i-1}({x}),{second})'
        v, b = "'$VAR'(0)", "'$BOUND'(0)"
        lines += [f"ir_step(g{i}_def,formula(!([:({b},'$i')],<=>(g{i}({b}),{body(b)}))),definition(g{i},[:({v},'$i')],{body(v)}))."]
    lines += [f"ir_step(use,clause([],[g{count-1}(a)]),proof(app(f1,[a],[]))).",
              "ir_step(endproof,clause([],[]),proof(app(f1,[a],[lam(h(0),p(a),app(f2,[],[lam(h(1),~(p(a)),app(h(1),[],[h(0)]))]))]))).",
              'end(endproof).']
    return '\n'.join(lines) + '\n'


def add_definition(source, signature, definition, before='ir_step(f4,'):
    pos = source.index('ir_step(')
    source = source[:pos] + signature + '\n' + source[pos:]
    pos = source.index(before)
    return source[:pos] + definition + '\n' + source[pos:]


def continuation_alignment(count):
    # The same continuation conversion around an increasingly large predicate.
    # Its quantified atoms have distinct context representations, so searching
    # for a propositional identity before aligning them wastes most of the proof.
    source = ['cnf(a,axiom,p(a)).', 'cnf(b,axiom,~p(a)).',
              'fof(r,axiom,(r1(a,a)|~r1(a,a))).']
    source += [f'fof(p{i},axiom,(p{i}(a)|~p{i}(a))).' for i in range(count)]
    lines = ['micromath_ir(1).', "signature(a,[],[],'$i').",
             "signature(p,[],['$i'],'$o').", "signature(r1,[],['$i','$i'],'$o')."]
    lines += [f"signature(p{i},[],['$i'],'$o')." for i in range(count)]
    lines += [f"signature({s},[],['$i'],'$o')." for s in ('sP60', 'sP121')]
    def body(x):
        z = "'$BOUND'(0)"
        leaves = [f"'|'(?([:({z},'$i')],&(r1({x},{z}),p{i}({z}))),p{i}({x}))"
                  for i in range(count)]
        result = leaves[-1]
        for leaf in reversed(leaves[:-1]):
            result = f'&({leaf},{result})'
        return result
    v, b = "'$VAR'(0)", "'$BOUND'(1)"
    lines += [f"ir_step(sP60_def,formula(!([:({b},'$i')],<=>(sP60({b}),{body(b)}))),definition(sP60,[:({v},'$i')],{body(v)})).",
              (ROOT / 'tests/tptp/definition-continuation.mir.inc').read_text(),
              "ir_step(a,clause([],[p(a)]),input(axiom,a)).",
              "ir_step(b,clause([],[~(p(a))]),input(axiom,b)).",
              "ir_step(finish,clause([],[]),proof(app(b,[],[app(a,[],[])]))).",
              'end(finish).']
    return '\n'.join(source)+'\n', '\n'.join(lines)+'\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path)
    parser.add_argument('--prover', default='./tptp/prove-ir', help='alternate executable, e.g. a sanitizer build')
    args = parser.parse_args()
    report = {}
    with tempfile.TemporaryDirectory(prefix='micromath-definition-layout-') as temp:
        d = Path(temp)
        run('./build-axioms', '--fragment', 'quantifiers', d / 'axioms.umd')
        for name in ('resolution', 'equality'):
            run('./tptp/build-challenge', d / 'axioms.umd',
                ROOT / f'tptp/examples/local/{name}.p', d / f'{name}.umd')
        problems = dict(PROBLEMS)
        problems['repeated'] = problems['reordered'].replace('~r(a,c)', '~r(a,a)')
        problems['collision'] = problems['repeated'].replace('r(X,Z)', 'r(X,X)')
        problems['stress'] = ('cnf(a,axiom,p(X)).\ncnf(b,axiom,~p(X)).\n'
                              'cnf(c,axiom,h(a,X)=h(a,X)).\n')
        for name, text in problems.items():
            source = d / f'{name}.p'
            source.write_text(text)
            run('./tptp/build-challenge', d / 'axioms.umd', source, d / f'{name}.umd')

        def replay(name, text, challenge, ok=True, raw=False):
            ir, proof = d / f'{name}.mir', d / f'{name}.ump'
            ir.write_text(text)
            started = time.monotonic()
            result = run(args.prover, d / f'{challenge}.umd', ir, proof, '--costs', *(['--raw'] if raw else []), ok=ok)
            elapsed = time.monotonic() - started
            if not ok:
                assert result.stderr.strip()
                return result.stderr
            assert run('./check-solution', d / f'{challenge}.umd', proof).stdout.strip() == 'challenge proven'
            counts = list(map(int, re.findall(r'(?:Preparation|Replay|Certificate): (\d+)', result.stderr)))
            counters = list(map(int, re.findall(r'\d+', re.search(r'Term layouts: (.*)', result.stderr)[1])))
            report[name] = dict(preparation=counts[0], replay=counts[1], exported=counts[2],
                                bytes=proof.stat().st_size, seconds=elapsed, counters=counters)
            print(f'{name}: replay {counts[1]}, exported {counts[2]} steps, {proof.stat().st_size} bytes')
            return result.stderr

        for name, text in FIXTURES.items():
            challenge = name if name in PROBLEMS else ('equality' if name in ('rewrite', 'proxy') else 'resolution')
            log = replay(name, text, challenge)
            if name == 'reordered':
                assert 'reused node, 3 layout slots, 2 live parameters' in log
            if name == 'unused':
                assert report[name]['counters'][6] >= 1  # alias instance hit despite changed dummy
        repeated = FIXTURES['reordered'].replace('~(r(a,c))', '~(r(a,a))').replace('[a,b,c]', '[a,b,a]').replace('rp(c,a)', 'rp(a,a)')
        replay('repeated', repeated, 'repeated')
        collision = repeated.replace("r('$VAR'(0),'$VAR'(2))", "r('$VAR'(0),'$VAR'(0))")
        log = replay('collision', collision, 'collision')
        assert 'compiled body, 2 layout slots, 2 live parameters' in log

        # A matching use of a reordered abbreviation keeps its original
        # three-slot layout, including the absent middle parameter.
        copy = "ir_step(copy,clause([:('$VAR'(0),'$i'),:('$VAR'(1),'$i'),:('$VAR'(2),'$i')],[rp('$VAR'(2),'$VAR'(0)),s('$VAR'(1))]),proof(lam('$VAR'(0),'$i',lam('$VAR'(1),'$i',lam('$VAR'(2),'$i',lam(h(0),~(rp('$VAR'(2),'$VAR'(0))),lam(h(1),~(s('$VAR'(1))),app(f1,['$VAR'(0),'$VAR'(1),'$VAR'(2)],[h(0),h(1)]))))))))."
        text = FIXTURES['reordered'].replace('ir_step(f2,', copy + '\nir_step(f2,').replace('app(f1,[a,b,c]', 'app(copy,[a,b,c]')
        replay('same-layout', text, 'reordered')
        assert report['same-layout']['counters'][7] >= 1  # exact node, no repacking

        base = (ROOT / 'tptp/examples/ir/resolution.mir').read_text()
        cases = [
            ('nullary', "signature(qa,[],[],'$o').",
             'ir_step(qa_def,formula(<=>(qa,q(f(a)))),definition(qa,[],q(f(a)))).',
             'q(f(a))', 'qa'),
            ('identity', "signature(g,[],['$i'],'$i').",
             "ir_step(g_def,clause([:('$VAR'(7),'$i')],['$='('$i',g('$VAR'(7)),'$VAR'(7))]),definition(g,[:('$VAR'(7),'$i')],'$VAR'(7))).",
             'p(a)', 'p(g(a))'),
        ]
        for name, signature, definition, old, new in cases:
            text = add_definition(base, signature, definition)
            text = '\n'.join(line.replace(old, new) if 'proof(' in line else line for line in text.splitlines()) + '\n'
            replay(name, text, 'resolution')
        nested = add_definition(FIXTURES['predicate'], "signature(qq,[],['$i'],'$o').",
            "ir_step(qq_def,formula(!([:('$BOUND'(0),'$i')],<=>(qq('$BOUND'(0)),qf('$BOUND'(0))))),definition(qq,[:('$VAR'(7),'$i')],qf('$VAR'(7)))).")
        nested = '\n'.join(line.replace('qf(a)', 'qq(a)') if 'proof(' in line else line for line in nested.splitlines()) + '\n'
        replay('nested', nested, 'resolution')
        # Isinglass signatures are global: definitions may follow their first
        # use, including a definition which depends on another later one.
        lines = nested.splitlines()
        definitions = [line for line in lines if '),definition(' in line]
        rest = [line for line in lines if line not in definitions]
        rest[-1:-1] = list(reversed(definitions))
        replay('forward-definitions', '\n'.join(rest)+'\n', 'resolution')
        cycle = nested.replace("definition(qf,[:('$VAR'(7),'$i')],q(f('$VAR'(7))))",
                               "definition(qf,[:('$VAR'(7),'$i')],qq('$VAR'(7)))")
        replay('definition-cycle', cycle, 'resolution', ok=False)
        constant = add_definition(base, "signature(always,[],['$i','$i'],'$o').",
            "ir_step(always_def,formula(!([:('$BOUND'(0),'$i'),:('$BOUND'(1),'$i')],<=>(always('$BOUND'(0),'$BOUND'(1)),'$true'))),definition(always,[:('$VAR'(7),'$i'),:('$VAR'(8),'$i')],'$true')).\nir_step(use,formula(always(a,f(a))),proof(app('$trivial',[],[]))).")
        replay('all-unused', constant, 'resolution')
        assert report['all-unused']['counters'][6] >= 1

        use_costs = []
        for count in (16, 64, 256):
            log = replay(f'stress-{count}', stress(count), 'stress')
            use_costs.append(int(re.search(r'use15: (\d+) kernel steps', log)[1]))
            # Body construction remains constant per definition, despite the
            # exponentially large expanded object term.
            assert int(re.search(rf'g{count-1}_def: (\d+) kernel steps', log)[1]) < 64
        assert len(set(use_costs)) == 1, use_costs
        log = replay('stress-repeat', stress(64, uses=256), 'stress')
        assert report['stress-repeat']['counters'][0] == report['stress-64']['counters'][0]
        assert report['stress-repeat']['counters'][3] == report['stress-64']['counters'][3]
        assert report['stress-repeat']['counters'][5:] == report['stress-64']['counters'][5:]

        replay('boolean-dag-16', boolean_stress(16), 'stress')
        replay('boolean-dag-64', boolean_stress(64), 'stress')
        assert report['boolean-dag-64']['replay'] < 4 * report['boolean-dag-16']['replay']

        alignment_previous = 0
        for count in (8, 16, 32, 64):
            problem, text = continuation_alignment(count)
            name = f'continuation-alignment-{count}'
            source = d / f'{name}.p'
            source.write_text(problem)
            run('./tptp/build-challenge', d / 'axioms.umd', source, d / f'{name}.umd')
            # Keep and independently check every executed instruction, including
            # this conversion: the final contradiction does not use its result.
            log = replay(name, text, name, raw=True)
            steps = int(re.search(r'f556_D: (\d+) kernel steps', log)[1])
            assert steps < 10000 * count + 50000, (count, steps)
            assert not alignment_previous or steps < 3 * alignment_previous
            alignment_previous = steps

        _, text = continuation_alignment(8)
        clause = "'|'(~(r1('$BOUND'(1),'$BOUND'(0))),sP60('$BOUND'(0)))"
        wrong = "'|'(~(r1('$BOUND'(1),'$BOUND'(0))),~(sP60('$BOUND'(0))))"
        invalid = text.replace(clause, wrong, 1)
        assert invalid != text
        replay('wrong-continuation-alignment', invalid, 'continuation-alignment-8', ok=False)

        source = FIXTURES['predicate']
        definition = next(line for line in source.splitlines() if line.startswith('ir_step(qf_def,'))
        mutations = [
            ('self', definition.replace("q(f('$VAR'(7)))", "qf('$VAR'(7))")),
            ('free-variable', definition.replace("q(f('$VAR'(7)))", "q(f('$VAR'(9)))")),
            ('sort', definition.replace(":('$VAR'(7),'$i')", ":('$VAR'(7),'$o')")),
            ('wrong-body', definition.replace("definition(qf,[:('$VAR'(7),'$i')],q(f('$VAR'(7))))", "definition(qf,[:('$VAR'(7),'$i')],p('$VAR'(7)))")),
            ('arity', definition.replace("definition(qf,[:('$VAR'(7),'$i')]", "definition(qf,[]")),
            ('redefine-source', definition.replace('definition(qf,', 'definition(p,')),
        ]
        for name, replacement in mutations:
            assert replacement != definition
            replay(name, source.replace(definition, replacement), 'resolution', ok=False)
        replay('duplicate-definition', source.replace(definition, definition + '\n' + definition.replace('ir_step(qf_def,', 'ir_step(again,'), 1), 'resolution', ok=False)
        replay('wrong-instance', source.replace('qf(a)', 'qf(f(a))'), 'resolution', ok=False)
        # Merely renaming an input literal without a proof is still rejected.
        replay('forward', source.replace('q(f(a))', 'qf(a)', 1), 'resolution', ok=False)
        unused = FIXTURES['unused']
        replay('duplicate-parameter', unused.replace("definition(qf,[:('$VAR'(7),'$i'),:('$VAR'(8),'$i')]", "definition(qf,[:('$VAR'(8),'$i'),:('$VAR'(8),'$i')]"), 'resolution', ok=False)
        future = source.replace("signature(qf,[],['$i'],'$o').", "signature(qf,[],['$i'],'$o').\nsignature(later,[],['$i'],'$o').")
        replay('forward-body', future.replace("q(f('$VAR'(7)))", "later('$VAR'(7))"), 'resolution', ok=False)
        replay('unused-undefined-argument', unused.replace('qf(f(a),a)', 'qf(missing(a),a)'), 'resolution', ok=False)
        replay('unused-ill-sorted-argument', unused.replace('qf(f(a),a)', 'qf(p(a),a)'), 'resolution', ok=False)
        print('14 invalid definition proofs rejected')
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
