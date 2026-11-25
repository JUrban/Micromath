"""Deferred RUP replay: nested contexts, historical units, pins and deletion."""
import os
from pathlib import Path
import re
import subprocess
import tempfile


def run(args, **kwargs):
    p = subprocess.run(list(map(str, args)), capture_output=True, **kwargs)
    assert p.returncode == 0, (args, p.stdout[-1000:], p.stderr[-4000:])
    return p


cases = [
    ('conflict', [[1, 2, 3], [1, 2, -3], [-1], [-2]],
     '5 1 2 0 1 2 0\n5 d 1 2 0\n6 0 5 0\n', 1, 0, 1),
    ('nested-unit', [[1, 2, 3], [1, 2, -3], [-2, 4], [-1, 5], [-4, 5], [-5, 6], [-5, -6]],
     '8 1 2 0 1 2 0\n9 1 4 0 8 3 0\n9 d 1 2 3 8 0\n'
     '10 5 0 4 9 5 0\n11 6 0 6 0\n12 0 7 0\n', 2, 2, 0),
    # C=7 is needed inside D=8, then AGAIN in the caller at row 9. Releasing
    # D's pin must not retire C before the current outer row has finished.
    ('same-row-retirement', [[1, 2, 3], [1, 2, -3], [-2, 4], [-1, 5], [-2, -4, 5], [-5]],
     '7 1 2 0 1 2 0\n8 1 4 0 7 3 0\n9 5 0 4 8 7 5 0\n10 0 9 6 0\n', 1, 1, 0),
    # The later global 3 would satisfy input 1 when replaying 9; replay must
    # instead see the units that existed when 9 was declared.
    ('historical-unit', [[1, 2, 3], [1, 2, -3], [3, 6], [3, -6],
                         [-1, 4], [-2, 4], [-4, 5], [-4, -5]],
     '9 1 2 0 1 2 0\n10 3 0 3 4 0\n11 4 0 5 9 6 0\n12 5 0 7 0\n13 0 8 0\n', 1, 1, 0),
    ('duplicate-literal', [[1, 2, 3], [1, 2, -3], [-1, 4], [-2, 4], [-4, 5], [-4, -5]],
     '7 1 1 2 0 1 2 0\n8 4 0 3 7 4 0\n9 5 0 5 0\n10 0 6 0\n', 1, 1, 0),
]

# A long chain exercises the explicit frame stack, and physical retention of
# already-deleted recipes. Conflict-only nested calls add no kernel steps.
depth = 1500
trace = '7 1 2 0 1 2 0\n7 d 1 2 0\n'
for i in range(8, 7 + depth):
    trace += f'{i} 1 2 0 {i-1} 0\n{i} d {i-1} 0\n'
last = 6 + depth
trace += f'{last+1} 4 0 3 {last} 4 0\n{last+2} 5 0 5 0\n{last+3} 0 6 0\n'
cases.append(('deep-chain', [[1, 2, 3], [1, 2, -3], [-1, 4], [-2, 4], [-4, 5], [-4, -5]],
              trace, depth, 1, depth-1))

with tempfile.TemporaryDirectory(prefix='sat-filter-lazy-') as directory:
    root = Path(directory)
    axioms, cnf, goal, lrat, proof = [root / x for x in ('axioms', 'input.cnf', 'goal', 'input.lrat', 'proof')]
    run(['./build-axioms', '--boolean', axioms])
    env = dict(os.environ, MICROMATH_SAT_FILTERS='1', MICROMATH_FILTER_PROFILE='1')
    for name in ('MICROMATH_FILTER_LEGACY', 'MICROMATH_FILTER_KEEP_PREPARATION', 'MICROMATH_FILTER_NO_LAZY'):
        env.pop(name, None)
    for name, clauses, trace, deferred, units, conflicts in cases:
        # Sign reversal exercises both And-positive and Diff-negative filters.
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
            for raw, exchange in ((False, 0), (True, 0), (False, 1), (True, 1)):
                env["MICROMATH_FILTER_LAZY_EXCHANGE"] = str(exchange)
                p = run(['./sat/prove-lrat', goal, lrat, proof] + (['--raw'] if raw else []), env=env)
                m = re.search(rb'Filter lazy deferred (\d+); unit (\d+); conflict (\d+);', p.stderr)
                assert m and tuple(map(int, m.groups())) == (deferred, units, conflicts), p.stderr
                assert run(['./check-solution', goal, proof]).stdout == b'challenge proven\n'
            if name == 'nested-unit':
                # Pinning keeps old data alive; it never authorizes a fresh use
                # of an ID that LRAT has explicitly deleted (even redundant).
                invalid = lrat.read_text().replace('12 0 7 0', '12 0 7 8 0')
                lrat.write_text(invalid)
                p = subprocess.run(['./sat/prove-lrat', str(goal), str(lrat), str(proof)], env=env, capture_output=True)
                assert p.returncode != 0 and b'deleted' in p.stderr, p.stderr
        print(f'{name}: both polarities, both transports, compact/raw independent replay passed')
