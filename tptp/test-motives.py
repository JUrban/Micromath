#!/usr/bin/env python3
"""Boolean and quantified rewrite motives, checked by the standalone kernel."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
HOLE = 'hole'


def call(name, *args):
    return (name, *args)


def render(n, value, ir=False):
    if isinstance(n, str):
        if n == HOLE:
            return value
        if n.startswith('z'):
            return f"'$BOUND'({n[1:]})" if ir else n.upper()
        return n
    op, *args = n
    if op in ('!', '?'):
        variables, body = args
        if ir:
            binders = ','.join(f":('$BOUND'({v[1:]}),'$i')" for v in variables)
            return f'{op}([{binders}],{render(body, value, ir)})'
        return f"({op}[{','.join(v.upper() for v in variables)}]:{render(body, value, ir)})"
    children = [render(a, value, ir) for a in args]
    if op in ('&', '|', '=>', '<=>', '='):
        if ir:
            return (f"'$='('$i',{','.join(children)})" if op == '=' else
                    f"'{op}'({','.join(children)})")
        return '(' + f' {op} '.join(children) + ')'
    if op == '~':
        return f'~({children[0]})'
    return f"{op}({','.join(children)})"


def fixture(body, local=False, repeat=1, free=False):
    split = local and not free
    a = 'f(V)' if free else 'a'
    b = 'g(V)' if free else 'b'
    ia = "f('$VAR'(0))" if free else a
    ib = "g('$VAR'(0))" if free else b
    source, target = render(body, a), render(body, b)
    problem = [f'fof(e,axiom,{a}={b}' + (' | r' if split else '') + ').',
               f'fof(s,axiom,{source}).', f'fof(n,axiom,~({target})).']
    if free:
        problem = [line.replace('axiom,', 'axiom,![V]:(')[:-2] + ')).' for line in problem]
    if split:
        problem.append('fof(nr,axiom,~r).')
    sig = [('a', 0, '$i'), ('b', 0, '$i'), ('f', 1, '$i'), ('g', 1, '$i'),
           ('p', 2, '$o'), ('q', 1, '$o'), ('r', 0, '$o')]
    # All declared symbols must occur in the original problem; harmless
    # tautologies provide the otherwise unused signatures.
    problem += ['fof(vocabulary,axiom, (f(a)=g(b) | ~(f(a)=g(b))) & '
                '(p(a,b) | ~p(a,b)) & (q(a) | ~q(a)) & (r | ~r)).']
    lines = ['micromath_ir(1).'] + [
        f"signature({name},[],[{','.join([repr('$i')]*arity)}],'{sort}')."
        for name, arity, sort in sig]
    eq = f"'$='('$i',{ia},{ib})"
    s, t = render(body, ia, True), render(body, ib, True)
    def closed(text):
        if not free:
            return text
        body = text.replace("'$VAR'(0)", "'$BOUND'(99)")
        return f"!([:('$BOUND'(99),'$i')],{body})"
    terms = "['$VAR'(0)]" if free else '[]'
    if split:
        lines += [f'ir_step(e,clause([],[{eq},r]),input(axiom,e)).',
                  'ir_step(nr,formula(~(r)),input(axiom,nr)).']
    else:
        lines += [f'ir_step(e,formula({closed(eq)}),input(axiom,e)).']
    lines += [f'ir_step(s,formula({closed(s)}),input(axiom,s)).',
              f'ir_step(n,formula({closed("~("+t+")")}),input(axiom,n)).']
    motive = render(body, "'$VAR'(9)", True)
    evidence = 'h(2)' if local else f'app(e,{terms},[])'
    rewritten = f"rewrite(:('$VAR'(9),'$i'),{motive},{evidence},app(s,{terms},[]))"
    proof = f'app(h(1),[],[{rewritten}])'
    # Repeated transports in the same record must hit the proof-local DAG.
    for i in range(repeat - 1):
        proof = f'let(h({10+i}),{t},{rewritten},{proof})'
    proof = f'let(h(1),~({t}),app(n,{terms},[]),{proof})'
    if local and free:
        proof = (f"let(h(5),'=>'({eq},'$false'),lam(h(2),{eq},{proof}),"
                 f"app(h(5),[],[app(e,{terms},[])]))")
    elif local:
        other = 'let(h(4),~(r),app(nr,[],[]),app(h(4),[],[h(3)]))'
        proof = f'app(e,{terms},[lam(h(2),{eq},{proof}),lam(h(3),r,{other})])'
    if free:
        # Check a genuinely free object parameter before closing the proof.
        lines += [f"ir_step(general,clause([:('$VAR'(0),'$i')],[]),proof(lam('$VAR'(0),'$i',{proof})))."]
        proof = 'app(general,[a],[])'
    lines += [f'ir_step(done,clause([],[]),proof({proof})).', 'end(done).']
    return '\n'.join(problem) + '\n', '\n'.join(lines) + '\n'


def alias_motive(ir, body):
    ir = ir.replace('ir_step(e,', "signature(qa,[],['$i'],'$o').\nir_step(e,", 1)
    declaration = render(body, "'$BOUND'(90)", True)
    definition = render(body, "'$VAR'(7)", True)
    record = ("ir_step(qa_def,formula(!([:('$BOUND'(90),'$i')],"
              f"'<=>'(qa('$BOUND'(90)),{declaration}))),"
              f"definition(qa,[:('$VAR'(7),'$i')],{definition})).\n")
    ir = ir.replace('ir_step(done,', record + 'ir_step(done,', 1)
    return ir.replace(render(body, "'$VAR'(9)", True), "qa('$VAR'(9))")


def run(*args, ok=True):
    p = subprocess.run(list(map(str, args)), cwd=ROOT, capture_output=True,
                       text=True, timeout=60)
    if (p.returncode == 0) != ok or p.returncode < 0:
        raise AssertionError(f'{args}: exit {p.returncode}\n{p.stdout}{p.stderr}')
    return p


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path)
    parser.add_argument('--prover', default='./tptp/prove-ir')
    args = parser.parse_args()
    cases = {}
    for op in ('&', '|', '=>', '<=>'):
        cases[{'&': 'and', '|': 'or', '=>': 'implies', '<=>': 'iff'}[op]] = call(
            op, call('p', HOLE, 'a'), call('q', call('f', HOLE)))
    cases['negation'] = call('~', call('|', call('q', HOLE), call('=', HOLE, 'b')))
    cases['all'] = call('!', ['z0'], call('=>', call('p', HOLE, 'z0'), call('q', 'z0')))
    cases['exists'] = call('?', ['z0'], call('&', call('p', HOLE, 'z0'), call('q', 'z0')))
    cases['packed'] = call('!', ['z0', 'z1'], call('|', call('p', HOLE, 'z0'), call('p', 'z1', HOLE)))
    cases['adjacent'] = call('!', ['z0'], call('!', ['z1'], cases['packed'][2]))
    cases['mixed'] = call('!', ['z0'], call('?', ['z1'], call('<=>', call('p', HOLE, 'z0'), call('p', 'z1', HOLE))))
    cases['shadowed'] = call('!', ['z0'], call('&', call('p', HOLE, 'z0'), call('?', ['z0'], call('p', HOLE, 'z0'))))
    cases['independent'] = call('&', cases['all'], call('?', ['z1'], call('q', 'z1')))
    cases['free'] = cases['mixed']
    cases['repeated'] = cases['mixed']
    cases['alias-all'] = cases['all']
    cases['alias-mixed'] = cases['mixed']
    report = {}
    with tempfile.TemporaryDirectory(prefix='micromath-motives-') as directory:
        d = Path(directory)
        run('./build-axioms', '--fragment', 'quantifiers', d/'axioms.umd')
        for name, body in cases.items():
            for local in (False, True):
                key = name + ('-local' if local else '-global')
                problem, ir = fixture(body, local, 8 if name == 'repeated' else 1, name == 'free')
                if name.startswith('alias-'):
                    ir = alias_motive(ir, body)
                (d/'problem.p').write_text(problem)
                (d/'proof.mir').write_text(ir)
                run('./tptp/build-challenge', d/'axioms.umd', d/'problem.p', d/'challenge.umd')
                report[key] = {}
                for mode, options in [('native', []), ('conditional', ['--conditional-rewrites']),
                                      ('extra-model', ['--avatar=guard'])]:
                    result = run(args.prover, d/'challenge.umd', d/'proof.mir', d/'proof.ump', '--costs', *options)
                    assert run('./check-solution', d/'challenge.umd', d/'proof.ump').stdout.strip() == 'challenge proven'
                    stats = {k.lower(): int(v) for k, v in re.findall(r'(Preparation|Replay|Certificate): (\d+)', result.stderr)}
                    stats['bytes'] = (d/'proof.ump').stat().st_size
                    stats['lemmas'] = int(re.search(r'includes (\d+) new lemma steps', result.stderr)[1])
                    stats['hits'] = int(re.search(r'Rewrite transport: \d+ cached nodes, (\d+) hits', result.stderr)[1])
                    native = re.search(r'Equality rewriting: (\d+) native rewrites', result.stderr)
                    stats['native_rewrites'] = int(native[1]) if native else 0
                    # The interpretation is independent of the challenge:
                    # a conditional unit must not become an exact equality
                    # by assuming all objects share a fallback outside C.
                    assert stats['native_rewrites'] == 0, result.stderr
                    if name == 'repeated':
                        assert stats['hits'] >= 7, result.stderr
                    report[key][mode] = stats
                print(f'{key}: ' + ', '.join(f'{m} {s["replay"]} replay ({s["lemmas"]} lemmas)' for m, s in report[key].items()))
        # Invalid motives must not smuggle a capture or change an unrelated part.
        problem, ir = fixture(cases['mixed'], free=True)
        (d/'problem.p').write_text(problem)
        run('./tptp/build-challenge', d/'axioms.umd', d/'problem.p', d/'challenge.umd')
        invalid = {
            'capture': ir.replace("rewrite(:('$VAR'(9)", "rewrite(:('$VAR'(0)"),
            'wrong-body': ir.replace("p('$VAR'(9),'$BOUND'(0))", "q('$VAR'(9))"),
            'wrong-sort': ir.replace(":('$BOUND'(1),'$i')", ":('$BOUND'(1),'$o')"),
            'unbound': ir.replace("p('$BOUND'(1),'$VAR'(9))", "p('$BOUND'(42),'$VAR'(9))"),
        }
        for name, text in invalid.items():
            assert text != ir, name
            (d/'proof.mir').write_text(text)
            for options in ([], ['--conditional-rewrites']):
                run(args.prover, d/'challenge.umd', d/'proof.mir', d/'proof.ump', *options, ok=False)
        print(f'{len(report)*3} certificates checked; {len(invalid)*2} invalid motives rejected')
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2)+'\n')


if __name__ == '__main__':
    main()
