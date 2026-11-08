#!/usr/bin/env python3
"""Check saved AVATAR certificates, assumption scopes, and sharing.

Only test orchestration is Python. Translation and all kernel proof steps are C.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
FIXTURES = [
    ('avatar', 'local/avatar.p'),
    ('avatar-nonground', 'local/avatar-nonground.p'),
    ('avatar-pair', 'local/avatar-pair.p'),
    ('PUZ001-1-avatar', 'Problems/PUZ/PUZ001-1.p'),
    ('PUZ001+1-avatar', 'Problems/PUZ/PUZ001+1.p'),
]


def run(*args, ok=True):
    p = subprocess.run(list(map(str, args)), cwd=ROOT, capture_output=True,
                       text=True, timeout=60)
    if (p.returncode == 0) != ok or p.returncode < 0:
        raise AssertionError(f'{args}: exit {p.returncode}\n{p.stdout}{p.stderr}')
    return p


def app(head, terms=(), proofs=()):
    return f'app({head},[{",".join(terms)}],[{",".join(proofs)}])'


def lam(binders, body):
    for name, annotation in reversed(binders):
        body = f'lam({name},{annotation},{body})'
    return body


def step(name, variables, literals, proof):
    bs = ','.join(f":({v},'$i')" for v in variables)
    proof = lam([(v, "'$i'") for v in variables], proof)
    return f'ir_step({name},clause([{bs}],[{",".join(literals)}]),proof({proof})).'


def insert_after(text, prefix, extra):
    lines = text.splitlines()
    i, = [i for i, line in enumerate(lines) if line.startswith(prefix)]
    lines[i + 1:i + 1] = extra
    return '\n'.join(lines) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prover', default='./tptp/prove-ir')
    parser.add_argument('--report', type=Path)
    parser.add_argument('--extra-assumptions', nargs='?', const='restricted',
                        choices=['passive', 'baseline', 'restricted'])
    options = parser.parse_args()
    report = {}
    with tempfile.TemporaryDirectory(prefix='micromath-avatar-') as directory:
        d = Path(directory)
        run('./build-axioms', '--fragment', 'quantifiers', d / 'axioms.umd')

        def check(name, source, challenge, *, valid=True):
            ir, proof = d / 'current.mir', d / 'current.ump'
            ir.write_text(source)
            p = run(options.prover, d / f'{challenge}.umd', ir, proof,
                    *([f'--extra-assumptions={options.extra_assumptions}'] if options.extra_assumptions else []), ok=valid)
            if not valid:
                assert p.stderr.strip()
                return
            assert run('./check-solution', d / f'{challenge}.umd', proof).stdout.strip() == 'challenge proven'
            prep, replay, exported = map(int, re.findall(r'(?:Preparation|Replay|Certificate): (\d+)', p.stderr))
            split = re.search(r'AVATAR: (\d+) component definitions \((\d+) steps\), first-order/bridges (\d+) steps, propositional (\d+) steps \((\d+) records\)', p.stderr)
            assert split, p.stderr
            definitions, bridge, prop = int(split[2]), int(split[3]), int(split[4])
            guards = re.search(r'Split assumptions: (\d+) mixed clauses, (\d+) sets \((\d+) reused\), (\d+) subset bridges \((\d+) reused\)', p.stderr)
            assert guards, p.stderr
            report[name] = dict(preparation=prep, replay=replay, exported=exported,
                bytes=proof.stat().st_size, component_definitions=definitions,
                first_order=bridge, propositional=prop,
                assumptions=list(map(int, guards.groups())))
            print(f'{name}: replay {replay}, exported {exported} steps / {proof.stat().st_size} bytes')
            return p

        for name, problem in FIXTURES:
            run('./tptp/build-challenge', d / 'axioms.umd', ROOT / 'tptp/examples' / problem,
                d / f'{name}.umd')
            source = (ROOT / f'tptp/examples/ir/{name}.mir').read_text()
            check(name, source, name)
        ground = (ROOT / 'tptp/examples/ir/avatar.mir').read_text()
        non = (ROOT / 'tptp/examples/ir/avatar-nonground.mir').read_text()
        pair = (ROOT / 'tptp/examples/ir/avatar-pair.mir').read_text()
        v = "'$VAR'(0)"
        p = f'p({v})'
        split = 'spl0_3'
        # Reordering literals must not change which split assumptions activate
        # the ordinary clause. Repeated copies must reuse the same set.
        extra = []
        previous = 'f14'
        for i in range(40):
            name = f'copy{i}'
            rev = i % 2 == 0
            literals = [f'~({split})', p] if rev else [p, f'~({split})']
            assumptions = [('h(80)', f'~({literals[0]})'), ('h(81)', f'~({literals[1]})')]
            # Every copy reverses the previous clause's literal order.
            refs = ['h(81)', 'h(80)']
            extra.append(step(name, [v], literals, lam(assumptions, app(previous, [v], refs))))
            previous = name
        varied = insert_after(non, 'ir_step(f14,', extra)
        # The final copy has the original order; the original refutation uses it.
        start = varied.index('ir_step(f9,')
        varied = varied[:start] + varied[start:].replace('app(f14,', f'app({previous},')
        check('reuse-and-reorder', varied, 'avatar-nonground')
        assert report['reuse-and-reorder']['assumptions'][1] == report['avatar-nonground']['assumptions'][1]
        assert report['reuse-and-reorder']['assumptions'][2] >= 40
        assert report['reuse-and-reorder']['exported'] - report['avatar-nonground']['exported'] < 5000

        # The same theorem is referenced twice with different continuations
        # inside one conflict. Its branch instance must be imported once and
        # its original fact restored once when leaving that conflict.
        point = "'$inhabited'('$i')"
        positive = f'p({point})'
        finish = app('f10', [point], [
            lam([('h(92)', f'~({positive})')], app('h(92)', proofs=['h(91)'])), 'h(0)'])
        twice = app('f14', [point], [
            lam([('h(90)', positive)], app('f14', [point], [
                lam([('h(91)', positive)], finish), 'h(1)'])), 'h(1)'])
        duplicate = step('f21', [], ['~(spl0_2)', '~(spl0_3)'],
            lam([('h(0)', '~(~(spl0_2))'), ('h(1)', '~(~(spl0_3))')], twice))
        original = next(line for line in non.splitlines() if line.startswith('ir_step(f21,'))
        check('repeated-dependency', non.replace(original, duplicate), 'avatar-nonground')

        # Repeated inferences combine two singleton assumptions into the same
        # two-member set; subset bridges should be proved just once each.
        union = next(line for line in pair.splitlines() if line.startswith('ir_step(f21,'))
        copies = [union.replace('ir_step(f21,', f'ir_step(union{i},', 1) for i in range(24)]
        combined = insert_after(pair, 'ir_step(f21,', copies)
        start = combined.index('ir_step(f22,')
        combined = combined[:start] + combined[start:].replace('app(f21,', 'app(union23,')
        check('reuse-subsets', combined, 'avatar-pair')
        assert report['reuse-subsets']['assumptions'][1] == report['avatar-pair']['assumptions'][1]
        assert report['reuse-subsets']['assumptions'][3] == report['avatar-pair']['assumptions'][3]
        assert report['reuse-subsets']['assumptions'][4] >= 48

        # A mixed clause used as a first-class continuation needs its original
        # full clause view. This is built lazily and cached with that clause.
        partial = step('partial', [v], [p, f'~({split})'], app('f14', [v]))
        partial_source = insert_after(non, 'ir_step(f14,', [partial])
        start = partial_source.index('ir_step(f9,')
        partial_source = partial_source[:start] + partial_source[start:].replace('app(f14,', 'app(partial,')
        check('partial-clause', partial_source, 'avatar-nonground')

        # Negative split activation is legal for a ground component.
        a = [('h(80)', '~(~(p(a)))'), ('h(81)', '~(spl0_2)')]
        neg = step('negative', [], ['~(p(a))', 'spl0_2'], lam(a, app('h(81)', proofs=['h(80)'])))
        copy = step('negative_copy', [], ['~(p(a))', 'spl0_2'], lam(a, app('negative', proofs=['h(80)', 'h(81)'])))
        check('negative-activation', insert_after(ground, 'ir_step(f10,', [neg, copy]), 'avatar')

        # A closed multi-literal component must remain ONE SAT atom, even when
        # it happens to share the same kernel node as an open disjunction.
        multi = ground.replace('ir_step(f4,', "signature(multi,[],[],'$o').\nir_step(f4,", 1)
        definition = "ir_step(multi_def,formula(<=>(multi,'|'(p(a),q(b)))),split_def(multi,clause([],[p(a),q(b)])))."
        body = app('h(80)', proofs=[lam([('h(83)', 'multi')], app('h(83)', proofs=['h(81)', 'h(82)']))])
        component = step('multi_component', [], ['~(multi)', 'p(a)', 'q(b)'],
            lam([('h(80)', '~(~(multi))'), ('h(81)', '~(p(a))'), ('h(82)', '~(q(b))')], body))
        tautology = step('multi_tautology', [], ['multi', '~(multi)'],
            lam([('h(80)', '~(multi)'), ('h(81)', '~(~(multi))')], app('h(81)', proofs=['h(80)'])))
        check('multi-literal-atom', insert_after(multi, 'ir_step(f6,', [definition, component, tautology]), 'avatar')

        wrong_component = non.replace("split_def(spl0_3,clause([:('$VAR'(0),'$i')],[p('$VAR'(0))]))", "split_def(spl0_3,clause([:('$VAR'(0),'$i')],[q('$VAR'(0))]))", 1)
        first_def = next(l for l in non.splitlines() if l.startswith('ir_step(f13,'))
        first_component = next(l for l in non.splitlines() if l.startswith('ir_step(f14,'))
        bad = [
            ('different-component', wrong_component, 'avatar-nonground'),
            ('dropped-assumption', non.replace(first_component, first_component.replace(f'[{p},~({split})]', f'[{p}]', 1)), 'avatar-nonground'),
            ('open-component', non.replace("split_def(spl0_3,clause([:('$VAR'(0),'$i')]", 'split_def(spl0_3,clause([]', 1), 'avatar-nonground'),
            ('duplicate-definition', insert_after(non, 'ir_step(f13,', [first_def.replace('ir_step(f13,', 'ir_step(duplicate,', 1)]), 'avatar-nonground'),
            ('non-nullary-split', non.replace("signature(spl0_3,[],[],'$o')", "signature(spl0_3,[],['$i'],'$o')"), 'avatar-nonground'),
            ('wrong-split-sort', non.replace("signature(spl0_3,[],[],'$o')", "signature(spl0_3,[],[],'$i')"), 'avatar-nonground'),
            ('complement-universal', non.replace("formula(<=>(spl0_1,!([:('$BOUND'(0),'$i')],~(q('$BOUND'(0))))))", "formula(<=>(spl0_1,~(!([:('$BOUND'(0),'$i')],q('$BOUND'(0))))))", 1), 'avatar-nonground'),
            ('missing-component-argument', pair.replace("app(h(3),['$VAR'(0),'$VAR'(1)],[h(0),h(1)])", "app(h(3),['$VAR'(0)],[h(0),h(1)])", 1), 'avatar-pair'),
        ]
        # Wrong-sign activation: retain the same alleged proof but reverse the
        # split literal in a mixed conclusion.
        changed = first_component.replace(f'[{p},~({split})]', f'[{p},{split}]', 1)
        bad.append(('reversed-assumption', non.replace(first_component, changed), 'avatar-nonground'))
        for name, text, challenge in bad:
            assert text not in (non, pair, ground), name
            check(name, text, challenge, valid=False)
        print(f'{len(bad)} invalid AVATAR proofs rejected')
    if options.report:
        options.report.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
