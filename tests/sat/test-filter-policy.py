"""Default backend and proof-free shortcut decisions, with independent replay."""
import os
from pathlib import Path
import re
import subprocess
import tempfile


def run(args, **kwargs):
    p = subprocess.run(list(map(str, args)), capture_output=True, **kwargs)
    assert p.returncode == 0, (args, p.stderr[-4000:])
    return p


with tempfile.TemporaryDirectory(prefix='sat-filter-policy-') as directory:
    root = Path(directory)
    axioms, cnf, goal, lrat, proof = [root/name for name in ('axioms', 'input.cnf', 'goal', 'input.lrat', 'proof')]
    run(['./build-axioms', '--boolean', axioms])
    env = {k: v for k, v in os.environ.items()
           if not k.startswith('MICROMATH_FILTER_') and k != 'MICROMATH_SAT_FILTERS'}
    env['MICROMATH_FILTER_PROFILE'] = '1'
    for name, count, shared, sign, expected, width, outputs in (
        ('small-cold', 3, False, 1, 'generic', 2, 2),
        ('global-schema-reuse', 420, False, 1, 'light', 2, 2),
        ('literal-package-reuse', 400, True, -1, 'heavy', 2, 2),
        ('ternary-package-reuse', 1000, True, 1, 'heavy', 3, 2),
    ):
        clauses, rows, units, final_hints = [], [], [], []
        fresh = width+1 if shared else 1

        def variable():
            global fresh
            result = fresh
            fresh += 1
            return result

        def inp(c):
            clauses.append(c)
            return len(clauses)

        def learn(c, hints):
            rows.append((c, hints))
            return ('learned', len(rows)-1)

        for _ in range(count):
            literals = [sign*(i+1 if shared else variable()) for i in range(width)]
            z = variable()
            learned = learn(literals, [inp(literals+[z]), inp(literals+[-z])])
            for output in literals[:outputs]:
                u = variable()
                hints = [inp([-other, u]) for other in literals if other != output]
                final_hints.append(learn([u], hints + [learned, inp([-output, u])]))
                units.append(u)
            # The planner must collect demand before deletion frees literals.
            rows.append((None, [learned]))
        final = inp([-u for u in units])
        learn([], final_hints + [final])

        def cid(value):
            return len(clauses)+1+value[1] if isinstance(value, tuple) else value

        cnf.write_text(f'p cnf {fresh-1} {len(clauses)}\n' + ''.join(
            ' '.join(map(str, c))+' 0\n' for c in clauses))
        text = ''.join(f'{len(clauses)+i+1} ' +
                       ('d ' if c is None else ' '.join(map(str, c))+' 0 ') +
                       ' '.join(str(cid(h)) for h in hints)+' 0\n'
                       for i, (c, hints) in enumerate(rows))
        lrat.write_text(text)
        run(['./sat/build-challenge', axioms, cnf, goal])
        for raw in (False, True):
            p = run(['./sat/prove-lrat', goal, lrat, proof] + (['--raw'] if raw else []), env=env)
            m = re.search(rb'Filter small policy auto: generic (\d+); light (\d+); heavy (\d+); planned binary (\d+); ternary (\d+)', p.stderr)
            assert m, p.stderr
            counts = dict(zip(('generic', 'light', 'heavy'), map(int, m.groups()[:3])))
            assert counts[expected] == count and sum(counts.values()) == count, (name, counts)
            assert int(m[4]) == (count if width == 2 else 0), m.groups()
            assert int(m[5]) == (count if width == 3 else 0), m.groups()
            assert run(['./check-solution', goal, proof]).stdout == b'challenge proven\n'
        if name == 'small-cold':
            for mode in ('generic', 'light', 'heavy'):
                p = run(['./sat/prove-lrat', goal, lrat, proof, '--raw'],
                        env=dict(env, MICROMATH_FILTER_SMALL=mode))
                assert f'Filter small policy {mode}:'.encode() in p.stderr
                assert run(['./check-solution', goal, proof]).stdout == b'challenge proven\n'
            p = run(['./sat/prove-lrat', goal, '/dev/stdin', proof, '--raw'], env=env, input=text.encode())
            assert b'planned binary 0; ternary 0' in p.stderr
            assert run(['./check-solution', goal, proof]).stdout == b'challenge proven\n'
            p = run(['./sat/prove-lrat', goal, lrat, proof, '--raw'], env=dict(env, MICROMATH_SAT_FILTERS='0'))
            assert b'Filter small policy' not in p.stderr
            assert run(['./check-solution', goal, proof]).stdout == b'challenge proven\n'
        print(f'{name}: default selected {expected}; compact/raw independent replay passed')
