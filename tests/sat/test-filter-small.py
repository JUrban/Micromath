"""Joint small-clause preparation with each literal warmed independently."""
from pathlib import Path
import os
import re
import subprocess
import tempfile


def run(args, **kwargs):
    p = subprocess.run(list(map(str, args)), capture_output=True, **kwargs)
    assert p.returncode == 0, (args, p.stdout[-1000:], p.stderr[-3000:])
    return p


with tempfile.TemporaryDirectory(prefix='sat-filter-small-') as directory:
    root = Path(directory)
    axioms, cnf, goal, lrat, proof = [root / name for name in
                                    ('axioms', 'input.cnf', 'goal', 'input.lrat', 'proof')]
    run(['./build-axioms', '--boolean', axioms])
    for width in (2, 3):
        for signs in range(1 << width):
            clauses, learned, units, proofs = [], [], [], []
            next_variable = width + 1

            def fresh():
                global next_variable
                value = next_variable
                next_variable += 1
                return value

            def inp(literals):
                clauses.append(literals)
                return len(clauses)

            def learn(literals, hints):
                learned.append((literals, hints))
                return ('learned', len(learned) - 1)

            def group(literals):
                z = fresh()
                clause = learn(literals, [inp(literals + [z]), inp(literals + [-z])])
                for output in literals:
                    u = fresh()
                    hints = [inp([-v, u]) for v in literals if v != output]
                    hints += [clause, inp([-output, u])]
                    units.append(u)
                    proofs.append(learn([u], hints))
                return clause

            targets = [(i + 1) * (-1 if signs & (1 << i) else 1) for i in range(width)]
            # No pair of target literals occurs together before the final group.
            for i, literal in enumerate(targets):
                literals = [fresh() for _ in range(width)]
                literals[i] = literal
                group(literals)
            target = group(targets)
            conflict = inp([-u for u in units])
            learn([], proofs + [conflict])

            def cid(value):
                return len(clauses) + 1 + value[1] if isinstance(value, tuple) else value

            cnf.write_text(f'p cnf {next_variable - 1} {len(clauses)}\n' +
                           ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses))
            lrat.write_text(''.join(f'{len(clauses)+i+1} ' + ' '.join(map(str, c)) + ' 0 ' +
                                   ' '.join(str(cid(h)) for h in hints) + ' 0\n'
                                   for i, (c, hints) in enumerate(learned)))
            run(['./sat/build-challenge', axioms, cnf, goal])
            env = dict(os.environ, MICROMATH_SAT_FILTERS='1', MICROMATH_FILTER_NO_LAZY='1', MICROMATH_FILTER_CLAUSE_PROFILE='1',
                       MICROMATH_FILTER_ORIENTATION_PROFILE='1')
            env.pop('MICROMATH_FILTER_LEGACY', None)
            env.pop('MICROMATH_FILTER_NO_SMALL', None)
            policies = ('heavy', 'light') if width == 2 and os.environ.get('MICROMATH_FILTER_EMBED_CNF') != '0' else ('heavy',)
            for policy in policies:
                env['MICROMATH_FILTER_SMALL'] = policy
                for raw in (False, True):
                    p = run(['./sat/prove-lrat', goal, lrat, proof] + (['--raw'] if raw else []), env=env)
                    assert run(['./check-solution', goal, proof]).stdout == b'challenge proven\n'
                    lines = p.stderr.decode().splitlines()
                    setup = next(s for s in lines if s.startswith(f'Filter setup id={cid(target)} '))
                    outputs = [next(s for s in reversed(lines) if s.startswith(
                        f'Filter orientation literal={literal} width={width} ')) for literal in targets]
                    total = sum(int(re.search(fr' {key}=(\d+)', setup)[1]) for key in ('tree', 'assumptions'))
                    total += sum(int(re.search(r' total=(\d+)', s)[1]) for s in outputs)
                    assert total == (28 if policy == 'light' else 15 if width == 2 else 60), (width, signs, raw, total, setup, outputs)
                print(f'{policy}, width {width}, signs {signs}: {total} warm steps; compact/raw replay passed')
