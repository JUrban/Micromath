"""Prepared-clause lifetimes: conflict-only, mixed uses and retired hints."""
import os
from pathlib import Path
import subprocess
import tempfile


def run(args, **kwargs):
    p = subprocess.run(list(map(str, args)), capture_output=True, **kwargs)
    assert p.returncode == 0, (args, p.stderr[-4000:])
    return p


cases = [
    ('conflict-only', [[1, 2, 3], [1, 2, -3], [-1], [-2]],
     '5 1 2 0 1 2 0\n6 0 5 0\n'),
    # Clause 7 has retired after row 8. Row 10 still references it but is
    # already contradictory through global 5. Its ID must remain valid.
    ('retired-hint', [[1, 2, 3], [1, 2, -3], [-1, 4], [-2, 4], [-4, 5], [-4, -5]],
     '7 1 2 0 1 2 0\n8 4 0 3 7 4 0\n9 5 0 5 0\n'
     '10 1 5 0 7 0\n11 0 8 9 6 10 0\n'),
    # The first learned clause supplies both propagation directions and a
    # conflict. Its original zero certificate must survive preparation.
    ('mixed-uses', [[1, 2, 3], [1, 2, -3], [-1, 4], [-2, 4], [-2, 5], [-1, 5],
                    [-1, 6], [-2, 6], [-4, -5, -6]],
     '10 1 2 0 1 2 0\n11 4 0 3 10 4 0\n12 5 0 5 10 6 0\n'
     '13 1 2 0 10 0\n14 6 0 7 13 8 0\n15 0 11 12 14 9 0\n'),
]
with tempfile.TemporaryDirectory(prefix='sat-filter-lifetimes-') as directory:
    root = Path(directory)
    axioms, cnf, goal, lrat, proof = [root / x for x in ('axioms', 'input.cnf', 'goal', 'input.lrat', 'proof')]
    run(['./build-axioms', '--boolean', axioms])
    env = dict(os.environ, MICROMATH_SAT_FILTERS='1', MICROMATH_FILTER_NO_LAZY='1', MICROMATH_FILTER_PROFILE='1')
    env.pop('MICROMATH_FILTER_LEGACY', None)
    env.pop('MICROMATH_FILTER_KEEP_PREPARATION', None)
    for name, clauses, trace in cases:
        count = max(abs(v) for c in clauses for v in c)
        cnf.write_text(f'p cnf {count} {len(clauses)}\n' +
                       ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses))
        lrat.write_text(trace)
        run(['./sat/build-challenge', axioms, cnf, goal])
        for raw in (False, True):
            p = run(['./sat/prove-lrat', goal, lrat, proof] + (['--raw'] if raw else []), env=env)
            assert b'Filter lifetimes sealed 0;' not in p.stderr, p.stderr
            assert run(['./check-solution', goal, proof]).stdout == b'challenge proven\n'
        if name == 'retired-hint':
            # Releasing proof data must not bypass LRAT deletion validation.
            lrat.write_text(trace.replace('10 1 5', '9 d 7 0\n10 1 5'))
            p = subprocess.run(['./sat/prove-lrat', str(goal), str(lrat), str(proof)],
                               env=env, capture_output=True)
            assert p.returncode != 0
        print(f'{name}: compact/raw independent replay passed')
