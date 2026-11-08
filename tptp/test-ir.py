#!/usr/bin/env python3
"""Replay saved Isinglass CNF/FOF proofs; the standalone kernel checks each result.

Python only runs programs and corrupts test inputs. The IR parser, translator,
and all Micromath proof generation are C; no external prover is needed here.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = [
    ('resolution', 'local/resolution.p'),
    ('factoring', 'local/factoring.p'),
    ('equality', 'local/equality.p'),
    ('PUZ001-1', 'Problems/PUZ/PUZ001-1.p'),
    ('SYN075-1', 'Problems/SYN/SYN075-1.p'),
    ('BOO003-4', 'Problems/BOO/BOO003-4.p'),
    ('fof', 'local/fof.p'),
    ('quantifiers', 'local/quantifiers.p'),
    ('skolem-function', 'local/skolem-function.p'),
    ('skolem-pair', 'local/skolem-pair.p'),
    ('boolean-fof', 'local/boolean-fof.p'),
    ('definitions', 'local/resolution.p'),
    ('PUZ001+1', 'Problems/PUZ/PUZ001+1.p'),
    ('SYN075+1', 'Problems/SYN/SYN075+1.p'),
]


def run(*args, ok=True):
    p = subprocess.run(list(map(str, args)), cwd=ROOT, capture_output=True,
                       text=True, timeout=60)
    if (p.returncode == 0) != ok or p.returncode < 0:
        raise AssertionError(f'{args}: exit {p.returncode}\n{p.stdout}{p.stderr}')
    return p


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path, help='save measured step and byte counts as JSON')
    options = parser.parse_args()
    report = {}
    with tempfile.TemporaryDirectory(prefix='micromath-tptp-ir-') as directory:
        d = Path(directory)
        run('./build-axioms', '--fragment', 'quantifiers', d / 'axioms.umd')
        for name, problem in EXAMPLES:
            challenge, proof = d / f'{name}.umd', d / f'{name}.ump'
            run('./tptp/build-challenge', d / 'axioms.umd',
                ROOT / 'tptp/examples' / problem, challenge)
            p = run('./tptp/prove-ir', challenge,
                    ROOT / f'tptp/examples/ir/{name}.mir', proof)
            result = run('./check-solution', challenge, proof)
            assert result.stdout.strip() == 'challenge proven', result.stdout
            costs = list(map(int, re.findall(r'(?:Preparation|Replay|Certificate): (\d+)', p.stderr)))
            assert len(costs) == 3, p.stderr
            helper = int(re.search(r'includes (\d+) new lemma steps', p.stderr)[1])
            data = dict(preparation=costs[0], replay=costs[1], replay_lemmas=helper,
                        replay_without_lemmas=costs[1]-helper,
                        exported=costs[2], bytes=proof.stat().st_size)
            report[name] = data
            print(f'{name}: preparation {costs[0]}, replay {costs[1]} '
                  f'({helper} new lemma steps), exported {costs[2]} steps, {data["bytes"]} bytes')

        source = (ROOT / 'tptp/examples/ir/resolution.mir').read_text()
        equality = (ROOT / 'tptp/examples/ir/equality.mir').read_text()
        # Alternate valid IR shapes: a clause as a first-class proof, and
        # non-refuting Boolean lambdas with positive/negative assumptions.
        partial = source.replace('ir_step(f5,',
            'ir_step(copy,clause([],[p(a)]),proof(app(f1,[],[]))).\nir_step(f5,')
        partial = partial.replace('proof(app(f1,[],[lam(h(0)', 'proof(app(copy,[],[lam(h(0)')
        valid = [('partial', partial)]
        for negative in (False, True):
            start = source.index('ir_step(f5,clause([],[]),proof(') + len('ir_step(f5,clause([],[]),proof(')
            end = source.index('\nend(f5).', start)
            expr = source[start:end][:-3]
            atom = '~(p(a))' if negative else 'p(a)'
            # Use the identity as a function when possible; for the negative
            # case keep the body as a scoped theorem checked on construction.
            if not negative:
                expr = expr.replace('[h(0)]', '[app(h(99),[],[h(0)])]')
            wrapped = f'let(h(99),=>({atom},{atom}),lam(h(98),{atom},h(98)),{expr})'
            valid.append(('abstraction-negative' if negative else 'abstraction',
                          source[:start] + wrapped + ')).' + source[end:]))
        for name, text in valid:
            ir, proof = d / 'variant.mir', d / 'variant.ump'
            ir.write_text(text)
            run('./tptp/prove-ir', d / 'resolution.umd', ir, proof)
            assert run('./check-solution', d / 'resolution.umd', proof).stdout.strip() == 'challenge proven'
        print(f'{len(valid)} alternate abstraction/application proofs checked')
        bad = [
            ('nonliteral', source.replace('ir_step(f4,clause([],[~(p(a))])', 'ir_step(f4,clause([],[\'|\'(p(a),q(a))])'), 'resolution'),
            ('version', source.replace('micromath_ir(1)', 'micromath_ir(2)'), 'resolution'),
            ('truncated', source[:-10], 'resolution'),
            ('directive', ':- halt.\n' + source, 'resolution'),
            ('unknown-rule', source.replace('proof(', 'unknown_rule(', 1), 'resolution'),
            ('unresolved', source.replace('proof(', 'todo(', 1), 'resolution'),
            ('source', source.replace('input(axiom,b)', 'input(axiom,c)'), 'resolution'),
            ('unknown-source', source.replace('input(axiom,b)', 'input(axiom,missing)'), 'resolution'),
            ('substitution', source.replace('app(f2,[a]', 'app(f2,[f(a)]'), 'resolution'),
            ('forward-reference', source.replace('app(f2,[a]', 'app(f5,[a]'), 'resolution'),
            ('final', source.replace('end(f5)', 'end(f1)'), 'resolution'),
            ('sort', source.replace("signature(a,[],[],'$i')", "signature(a,[],[],'$int')"), 'resolution'),
            ('hypothesis', source.replace('app(h(1),[],[h(0)])', 'app(h(99),[],[h(0)])'), 'resolution'),
            ('duplicate-step', source.replace('end(f5).', "ir_step(f5,clause([],[]),proof(app(f5,[],[]))).\nend(f5)."), 'resolution'),
            ('rewrite', equality.replace('h(2)]),h(1))', 'h(1)]),h(1))', 1), 'equality'),
            ('motive', equality.replace("f(f('$VAR'(0)))", "f('$VAR'(0))", 1), 'equality'),
        ]
        quantified = (ROOT / 'tptp/examples/ir/quantifiers.mir').read_text()
        parameterized = (ROOT / 'tptp/examples/ir/skolem-function.mir').read_text()
        fof = (ROOT / 'tptp/examples/ir/fof.mir').read_text()
        bad += [
            ('fof-source', fof.replace('input(axiom,a)', 'input(axiom,b)'), 'fof'),
            ('quantified-instance', fof.replace("app(h(2),['$VAR'(0)],[])", "app(h(2),[a],[])"), 'fof'),
            ('quantifier-sort', fof.replace(":('$BOUND'(0),'$i')", ":('$BOUND'(0),'$o')", 1), 'fof'),
            ('missing-quantifier-argument', fof.replace("app(h(2),['$VAR'(0)],[])", 'app(h(2),[],[])'), 'fof'),
            ('wrong-negated-conjecture', fof.replace('negated_conjecture(f3)', 'negated_conjecture(f1)'), 'fof'),
            ('wrong-conjecture-refutation', fof.replace('conjecture(goal,f4,f11)', 'conjecture(goal,f4,f1)'), 'fof'),
            ('skolem-self-reference', quantified.replace("skolem_def(sK0,[],?([:('$BOUND'(0),'$i')],p('$BOUND'(0))))", "skolem_def(sK0,[],?([:('$BOUND'(0),'$i')],p(sK0)))"), 'quantifiers'),
            ('skolem-forward-reference', quantified.replace('input(axiom,a)', 'proof(app(sK0_def,[],[]))'), 'quantifiers'),
            ('skolem-claim', quantified.replace("p(sK0))),skolem_def", "q(sK0))),skolem_def"), 'quantifiers'),
            ('skolem-parameter', parameterized.replace("skolem_def(sK0,[:('$VAR'(0),'$i')]", "skolem_def(sK0,[:('$VAR'(9),'$i')]"), 'skolem-function'),
            ('skolem-redefinition', quantified.replace('ir_step(f7,', next(line for line in quantified.splitlines() if line.startswith('ir_step(sK0_def,')).replace('ir_step(sK0_def,', 'ir_step(redefined,') + '\nir_step(f7,'), 'quantifiers'),
        ]
        pair = (ROOT / 'tptp/examples/ir/skolem-pair.mir').read_text()
        partial = pair.replace("app(h(1),['$VAR'(0),'$VAR'(1)],[])",
            "let(h(99),!([:('$BOUND'(1),'$i')],?([:('$BOUND'(0),'$i')],r('$VAR'(0),'$BOUND'(1),'$BOUND'(0)))),app(h(1),['$VAR'(0)],[]),app(h(99),['$VAR'(1)],[]))")
        negative_skolem = '\n'.join(
            line.replace("?([:('$BOUND'(0),'$i')],p('$BOUND'(0)))",
                         "~(!([:('$BOUND'(0),'$i')],~(p('$BOUND'(0)))))")
            if line.startswith('ir_step(sK0_def,') else line
            for line in quantified.splitlines()) + '\n'
        for name, text, challenge in [('partial-quantifier', partial, 'skolem-pair'),
                                       ('negative-skolem', negative_skolem, 'quantifiers')]:
            assert text not in (pair, quantified), name
            ir, proof = d / 'quantifier-variant.mir', d / 'quantifier-variant.ump'
            ir.write_text(text)
            run('./tptp/prove-ir', d / f'{challenge}.umd', ir, proof)
            assert run('./check-solution', d / f'{challenge}.umd', proof).stdout.strip() == 'challenge proven'
        print('2 additional quantifier/Skolem proof shapes checked')
        bad += [
            ('partial-quantifier-instance', partial.replace("app(h(99),['$VAR'(1)],[])","app(h(99),[a],[])"), 'skolem-pair'),
            ('packed-witness', pair.replace("r('$BOUND'(2),'$BOUND'(1),sK0('$BOUND'(2),'$BOUND'(1)))", "r('$BOUND'(2),'$BOUND'(1),sK0('$BOUND'(1),'$BOUND'(2)))", 1), 'skolem-pair'),
        ]
        originals = {source, equality, quantified, parameterized, fof}
        for name, text, challenge in bad:
            assert text not in originals, name
            ir, proof = d / 'bad.mir', d / 'bad.ump'
            ir.write_text(text)
            result = run('./tptp/prove-ir', d / f'{challenge}.umd', ir, proof, ok=False)
            assert result.stderr.strip(), name
        run('./tptp/prove-ir', d / 'missing.umd', d / 'bad.mir', d / 'bad.ump', ok=False)
        assert 'Usage:' in run('./tptp/prove-ir', '--help').stdout
        print(f'{len(bad)} altered IR proofs rejected')
    if options.report:
        options.report.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
