"""Selective input preparation, global UP and demand-driven residual filters."""
import os
from pathlib import Path
import re
import subprocess
import tempfile


def run(args, **kw):
    p = subprocess.run(list(map(str, args)), capture_output=True, **kw)
    assert p.returncode == 0, (args, p.stdout[-2000:], p.stderr[-4000:])
    return p


cases = [
    ('global-chain', [[-1], [1, 2], [-2, 3], [-3]], '5 0 2 3 0\n', 0, 0, 0),
    ('binary-residual', [[-1], [1, 2, 3], [2, -3], [-2, 4], [-2, -4]],
     '6 2 0 2 3 0\n7 0 4 5 0\n', 2, 1, 4),
    ('ternary-residual', [[-1], [-2], [-3], [1, 2, 3, 4, 5, 6], [4, 5, -6],
                          [4, -5], [-4, 7], [-4, -7]],
     '9 4 0 6 4 5 0\n10 0 7 8 0\n', 3, 3, 6),
    ('global-deferred-conflict', [[1, 2, 3], [1, 2, -3], [-1], [-2]],
     '5 1 2 0 1 2 0\n5 d 1 2 0\n6 0 5 0\n', 0, 0, 0),
    ('global-deferred-unit', [[1, 2, 3], [1, 2, -3], [-1], [-3], [-2, 4], [-4]],
     '7 1 2 0 1 2 0\n7 d 1 2 0\n8 4 0 7 5 0\n9 0 8 0\n', 0, 0, 0),
    # Input 1 is converted first in row 12, after global -3. It must retain
    # the direction needed by recipe 10, whose use is delayed until row 13.
    ('historical-cache', [[1, 2, 3], [1, 2, -3], [-3, 6], [-3, -6], [-1, 4],
                          [-2, 4], [-1, 5], [-2, 5], [-4, -5]],
     '10 1 2 0 1 2 0\n11 -3 0 3 4 0\n12 4 0 5 1 6 0\n'
     '13 5 0 7 10 8 0\n14 0 9 0\n', None, None, None),
]
# Most of this source conjunction is unused. Its unselected branches must not
# be descended or converted merely because they appear in the input snapshot.
clauses = [[-1], [1, 2], [-2, 3], [-3]] + [[4+2*i, 5+2*i] for i in range(4096)]
cases.append(('unused-input', clauses, f'{len(clauses)+1} 0 2 3 0\n', 0, 0, 0))

with tempfile.TemporaryDirectory(prefix='sat-filter-input-') as directory:
    root = Path(directory)
    axioms, cnf, goal, lrat, proof = [root / x for x in ('axioms', 'input.cnf', 'goal', 'input.lrat', 'proof')]
    run(['./build-axioms', '--boolean', axioms])
    env = {k: v for k, v in os.environ.items() if not k.startswith('MICROMATH_FILTER_')}
    env.update(MICROMATH_SAT_FILTERS='1', MICROMATH_FILTER_PROFILE='1')
    if os.environ.get('MICROMATH_FILTER_EMBED_CNF'):
        env['MICROMATH_FILTER_EMBED_CNF'] = os.environ['MICROMATH_FILTER_EMBED_CNF']
    for name, clauses, trace, converted, removed, filters in cases:
        for sign in (1, -1):
            count = max(abs(v) for c in clauses for v in c)
            cnf.write_text(f'p cnf {count} {len(clauses)}\n' +
                          ''.join(' '.join(str(sign*v) for v in c) + ' 0\n' for c in clauses))
            rows = []
            for row in trace.splitlines():
                words = row.split()
                if words[1] != 'd':
                    stop = words.index('0', 1)
                    words[1:stop] = [str(sign*int(v)) for v in words[1:stop]]
                rows.append(' '.join(words))
            lrat.write_text('\n'.join(rows) + '\n')
            run(['./sat/build-challenge', axioms, cnf, goal])
            for raw in (False, True):
                p = run(['./sat/prove-lrat', goal, lrat, proof] + (['--raw'] if raw else []), env=env)
                if converted is not None:
                    expected = f'Filter input conversions {converted}; removed literals {removed};'.encode()
                    assert expected in p.stderr, p.stderr
                    assert f'literal filters {filters};'.encode() in p.stderr, p.stderr
                if name.startswith('global-deferred'):
                    assert b'global recipes 1\n' in p.stderr, p.stderr
                if name == 'unused-input':
                    m = re.search(rb'initial clause proofs (\d+),', p.stderr)
                    assert m and int(m[1]) < 3000, p.stderr
                assert run(['./check-solution', goal, proof]).stdout == b'challenge proven\n'
        print(f'{name}: both polarities, compact/raw independent replay passed')
