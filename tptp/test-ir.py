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
    ('skolem-alternation', 'local/skolem-alternation.p'),
    ('skolem-tuple', 'local/skolem-tuple.p'),
    ('exists-block', 'local/exists-block.p'),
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

            raw_proof = d / f'{name}-raw.ump'
            raw = run('./tptp/prove-ir', challenge,
                      ROOT / f'tptp/examples/ir/{name}.mir', raw_proof, '--raw', '--costs')
            if name == 'skolem-tuple':
                assert 'Skolem tuples: 1 blocks, 2 reused witnesses' in raw.stderr
            if name == 'exists-block':
                assert int(re.search(r'Structural formulas: (\d+) records', raw.stderr)[1]) >= 1
                assert 'Skolem tuples: 1 blocks, 2 reused witnesses' in raw.stderr
            raw_costs = list(map(int, re.findall(
                r'(?:Preparation|Replay|Certificate): (\d+)', raw.stderr)))
            assert raw_costs[:2] == costs[:2], raw.stderr
            assert raw_costs[2] == sum(raw_costs[:2]), raw.stderr
            assert run('./check-solution', challenge, raw_proof).stdout.strip() == 'challenge proven'

            if name == 'resolution':
                # Admission budgets only control reuse. Disabled, immediately
                # full, and larger caches must prove the same challenge.
                for budget in (0, 1, 65536):
                    run('./tptp/prove-ir', challenge,
                        ROOT / f'tptp/examples/ir/{name}.mir', raw_proof,
                        '--raw', f'--sharing-budget={budget}')
                    assert run('./check-solution', challenge, raw_proof).stdout.strip() == 'challenge proven'

        print(f'{len(EXAMPLES)} raw certificates independently checked')

        # Different predicates often use the same wide variable tuple. The
        # domain proof and tuple conversion should be shared across clauses,
        # while each predicate keeps its own checked interpretation law.
        tuple_costs = {}
        base_problem = (ROOT / 'tptp/examples/local/resolution.p').read_text()
        base_ir = (ROOT / 'tptp/examples/ir/resolution.mir').read_text()
        for width in (16, 64):
            variables = ','.join(f'X{i}' for i in range(width))
            arguments = ','.join(f"'$VAR'({i})" for i in range(width))
            bindings = ','.join(f":('$VAR'({i}),'$i')" for i in range(width))
            sorts = ','.join(["'$i'"] * width)
            for count in (8, 32):
                problem = base_problem + ''.join(
                    f'cnf(tuple{i},axiom,tuple_pred{i}({variables})).\n' for i in range(count))
                declarations = ''.join(
                    f"signature(tuple_pred{i},[],[{sorts}],'$o').\n" for i in range(count))
                inputs = ''.join(
                    f'ir_step(tuple{i},clause([{bindings}],[tuple_pred{i}({arguments})]),input(axiom,tuple{i})).\n'
                    for i in range(count))
                source, ir = d / 'tuple.p', d / 'tuple.mir'
                source.write_text(problem)
                ir.write_text(base_ir.replace('ir_step(f2,', declarations + inputs + 'ir_step(f2,'))
                challenge, proof = d / 'tuple.umd', d / 'tuple.ump'
                run('./tptp/build-challenge', d / 'axioms.umd', source, challenge)
                result = run('./tptp/prove-ir', challenge, ir, proof, '--raw')
                assert f'({count + 3} input clauses)' in result.stderr
                assert run('./check-solution', challenge, proof).stdout.strip() == 'challenge proven'
                tuple_costs[width, count] = int(re.search(r'Preparation: (\d+)', result.stderr)[1])
        narrow = tuple_costs[16, 32] - tuple_costs[16, 8]
        wide = tuple_costs[64, 32] - tuple_costs[64, 8]
        assert wide < 2 * narrow, tuple_costs
        print(f'Shared variable tuples: {tuple_costs} preparation steps')

        # Padding the trusted challenge must not trigger interpretation and
        # quantifier proofs for declarations unused by the saved refutation.
        # It must still prove that exact, larger challenge in the kernel.
        padding_costs = []
        for count in (256, 2048):
            padded = d / f'padded-{count}.p'
            padded.write_text(''.join(
                f'cnf(extra{i},axiom,unused{i}(constant{i})).\n'
                for i in range(count)) +
                (ROOT / 'tptp/examples/local/resolution.p').read_text())
            challenge, proof = d / 'padded.umd', d / 'padded.ump'
            run('./tptp/build-challenge', d / 'axioms.umd', padded, challenge)
            result = run('./tptp/prove-ir', challenge,
                         ROOT / 'tptp/examples/ir/resolution.mir', proof, '--raw')
            assert '(3 input clauses)' in result.stderr, result.stderr
            padding_costs.append(int(re.search(r'Preparation: (\d+)', result.stderr)[1]))
            assert run('./check-solution', challenge, proof).stdout.strip() == 'challenge proven'
        assert padding_costs[1] < 2 * padding_costs[0], padding_costs
        print(f'Unused-input scaling: {padding_costs} preparation steps for 256/2048 extra declarations')

        # Unused alternating quantifiers must also stay outside model/context
        # preparation. Check the exact padded challenge, not a selected subset.
        quantified_costs = []
        for count in (256, 2048):
            padded = d / f'padded-quantifiers-{count}.p'
            padded.write_text(''.join(
                f'fof(extra{i},axiom,![X]: ?[Y]: '
                f'(unused{i}(X,Y) | unused{i}(unused_f{i}(X),Y))).\n'
                for i in range(count)) +
                (ROOT / 'tptp/examples/local/resolution.p').read_text())
            challenge, proof = d / 'padded-quantifiers.umd', d / 'padded-quantifiers.ump'
            run('./tptp/build-challenge', d / 'axioms.umd', padded, challenge)
            result = run('./tptp/prove-ir', challenge,
                         ROOT / 'tptp/examples/ir/resolution.mir', proof, '--raw')
            assert '(3 input clauses)' in result.stderr, result.stderr
            quantified_costs.append(int(re.search(r'Preparation: (\d+)', result.stderr)[1]))
            assert run('./check-solution', challenge, proof).stdout.strip() == 'challenge proven'
        assert quantified_costs[1] < 2 * quantified_costs[0], quantified_costs
        assert quantified_costs[1] < 2 * padding_costs[1], (padding_costs, quantified_costs)
        print(f'Unused quantified input: {quantified_costs} preparation steps for 256/2048 formulas')

        source = (ROOT / 'tptp/examples/ir/resolution.mir').read_text()
        equality = (ROOT / 'tptp/examples/ir/equality.mir').read_text()
        # Full-library regressions: labels need not be globally unique,
        # quoted objects have a separate namespace, and unconstrained fresh
        # symbols in checked tautologies need no Skolem definition.
        local_source = (ROOT / 'tptp/examples/local/resolution.p').read_text()
        # Each modal-style suffix has a small free-variable interface. Its
        # preparation should transport that interface, not reopen every nested
        # body at each binder. Raw replay checks even the intermediate facts.
        closure_costs = []
        for depth in (8, 16, 32):
            body, ir_body = f'p(X{depth})', f"p('$BOUND'({depth}))"
            for level in range(depth, 0, -1):
                quantifier = '!' if level % 2 else '?'
                body = f'{quantifier}[X{level}]:(edge(X{level-1},X{level})|({body}))'
                ir_body = (f"{quantifier}([:('$BOUND'({level}),'$i')],"
                           f"'|'(edge('$BOUND'({level-1}),'$BOUND'({level})),{ir_body}))")
            body = f'![X0]:({body})'
            ir_body = f"!([:('$BOUND'(0),'$i')],{ir_body})"
            problem, ir_path = d / 'closure.p', d / 'closure.mir'
            problem.write_text(f'fof(nested,axiom,{body}).\n' + local_source)
            ir_text = source.replace('signature(a,', "signature(edge,[],['$i','$i'],'$o').\nsignature(a,")
            ir_path.write_text(ir_text.replace('ir_step(f2,',
                f'ir_step(nested,formula({ir_body}),input(axiom,nested)).\nir_step(f2,'))
            challenge, proof = d / 'closure.umd', d / 'closure.ump'
            run('./tptp/build-challenge', d / 'axioms.umd', problem, challenge)
            result = run('./tptp/prove-ir', challenge, ir_path, proof, '--raw')
            assert run('./check-solution', challenge, proof).stdout.strip() == 'challenge proven'
            closure_costs.append(int(re.search(r'Preparation: (\d+)', result.stderr)[1]))
        assert all(b < 3 * a for a, b in zip(closure_costs, closure_costs[1:])), closure_costs
        print(f'Nested closure preparation at depths 8/16/32: {closure_costs}')
        duplicate_source = 'cnf(a,axiom,unrelated).\n' + local_source
        # Exercise deeper projection aliases too: unused nullary predicates
        # must not make primitive rounding templates opaque to congruence.
        duplicate_source_wide = ''.join(
            f'cnf({"a" if i == 0 else "extra" + str(i)},axiom,unused{i}).\n'
            for i in range(8)) + local_source
        object_source = local_source.replace('p(a)', 'p("object")').replace('f(a)', 'f("object")')
        object_ir = source.replace("signature(a,", "signature(object,").replace('p(a)', 'p(object)').replace('f(a)', 'f(object)').replace('[a]', '[object]')
        fresh_ir = source.replace('signature(a,', "signature(fresh,[],[],'$i').\nsignature(a,")
        fresh_ir = fresh_ir.replace('ir_step(f2,', "ir_step(fresh_refl,clause([],[$=('$i',fresh,fresh)]),proof(lam(h(90),~($=('$i',fresh,fresh)),app(h(90),[],[app('$refl',['$i',fresh],[])])))).\nir_step(f2,")
        atoms = [f'wide{i}' for i in range(64)]
        def spine(op, values):
            result = values[-1]
            for value in reversed(values[:-1]):
                result = f"{op}({value},{result})"
            return result
        groups = [atoms[i:i+8] for i in range(0, 64, 8)]
        wide_source = 'fof(wide,axiom,~(' + ' | '.join('(' + ' & '.join(g) + ')' for g in groups) + ')).\n' + local_source
        wide_formula = '~(' + spine("'|'", [spine('&', g) for g in groups]) + ')'
        wide_ir = source.replace('signature(a,', ''.join(f"signature({a},[],[],'$o').\n" for a in atoms) + 'signature(a,')
        wide_ir = wide_ir.replace('ir_step(f2,', f'ir_step(wide,formula({wide_formula}),input(axiom,wide)).\nir_step(f2,')
        for name, problem_text, ir_text in [
                ('nested-boolean-input', wide_source, wide_ir),
                ('repeated-source-label', duplicate_source, source),
                ('repeated-source-label-wide', duplicate_source_wide, source),
                ('distinct-object', object_source, object_ir),
                ('unconstrained-fresh-symbol', local_source, fresh_ir)]:
            problem, ir_path = d / (name + '.p'), d / (name + '.mir')
            problem.write_text(problem_text)
            ir_path.write_text(ir_text)
            challenge, proof = d / (name + '.umd'), d / (name + '.ump')
            run('./tptp/build-challenge', d / 'axioms.umd', problem, challenge)
            for flags in [[], ['--raw']]:
                run('./tptp/prove-ir', challenge, ir_path, proof, *flags)
                assert run('./check-solution', challenge, proof).stdout.strip() == 'challenge proven'
            if name.startswith('repeated-source-label'):
                ir_path.write_text(ir_text.replace('input(axiom,a)', 'input(axiom,c)'))
                run('./tptp/prove-ir', challenge, ir_path, proof, ok=False)
        print('Repeated labels, distinct objects and unconstrained fresh symbols checked')
        # Alternate valid IR shapes: a clause as a first-class proof, and
        # non-refuting Boolean lambdas with positive/negative assumptions.
        partial = source.replace('ir_step(f5,',
            'ir_step(copy,clause([],[p(a)]),proof(app(f1,[],[]))).\nir_step(f5,')
        partial = partial.replace('proof(app(f1,[],[lam(h(0)', 'proof(app(copy,[],[lam(h(0)')
        valid = [('partial', partial)]
        # A CNF source may be requested as a closed formula, an open clause,
        # or both. Direct clause preparation must preserve the formula path
        # whenever it has a consumer, including a quantified source.
        formula_only = source.replace(
            'ir_step(f1,clause([],[p(a)]),input(axiom,a)).',
            'ir_step(f1_formula,formula(p(a)),input(axiom,a)).\n'
            'ir_step(f1,clause([],[p(a)]),proof(lam(h(200),~(p(a)),'
            'app(h(200),[],[app(f1_formula,[],[])])))).')
        valid.append(('cnf-formula-only', formula_only))
        for name, formula, axiom in [
                ('ground', 'p(a)', 'a'),
                ('universal', "!([:('$BOUND'(0),'$i')],'|'(q(f('$BOUND'(0))),~(p('$BOUND'(0)))))", 'b')]:
            start = source.index('ir_step(f5,clause([],[]),proof(') + len('ir_step(f5,clause([],[]),proof(')
            end = source.index('\nend(f5).', start)
            expr = source[start:end][:-3]
            wrapped = f'let(h(201),{formula},app(formula_copy,[],[]),{expr})'
            text = source[:start] + wrapped + ')).' + source[end:]
            text = text.replace('ir_step(f5,',
                f'ir_step(formula_copy,formula({formula}),input(axiom,{axiom})).\nir_step(f5,')
            valid.append((f'cnf-both-{name}', text))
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
        packed = (ROOT / 'tptp/examples/ir/skolem-tuple.mir').read_text()
        bad += [
            ('shared-skolem-claim', packed.replace('p(sK0,sK1,sK2))),skolem_def',
                'p(sK0,sK1,sK0))),skolem_def', 1), 'skolem-tuple'),
            ('shared-skolem-antecedent', packed.replace('formula(=>(?',
                'formula(=>(!', 1), 'skolem-tuple'),
        ]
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
