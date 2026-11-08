"""Goal bitvectors, wide learned clauses, and nonseekable replay."""
from pathlib import Path
import os
import subprocess
import tempfile


def run(args, **kwargs):
    p = subprocess.run(list(map(str, args)), capture_output=True, **kwargs)
    assert p.returncode == 0, (args, p.stdout[-1000:], p.stderr[-3000:])
    return p


with tempfile.TemporaryDirectory(prefix='sat-filter-goals-') as directory:
    root = Path(directory)
    axioms, cnf, goal, lrat, proof = [root / name for name in
                                    ('axioms', 'input.cnf', 'goal', 'input.lrat', 'proof')]
    run(['./build-axioms', '--boolean', axioms])
    for width in (3, 64, 65, 128, 129, 257, 2048):
        # Only the final literal is an output. Its bit crosses several words.
        literals = list(range(1, width + 1))
        z, u = width + 1, width + 2
        clauses = [literals + [z], literals + [-z]]
        clauses += [[-v] for v in literals[:-1]]
        clauses += [[-literals[-1], u], [-u]]
        n = len(clauses)
        text = (f'{n+1} ' + ' '.join(map(str, literals)) + ' 0 1 2 0\n' +
                f'{n+2} {u} 0 {n+1} {n-1} 0\n{n+3} 0 {n+2} {n} 0\n')
        cnf.write_text(f'p cnf {u} {n}\n' +
                       ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses))
        lrat.write_text(text)
        run(['./sat/build-challenge', axioms, cnf, goal])
        env = dict(os.environ, MICROMATH_SAT_FILTERS='1', MICROMATH_FILTER_NO_LAZY='1',
                   MICROMATH_FILTER_CLAUSE_PROFILE='1',
                   MICROMATH_FILTER_ORIENTATION_PROFILE='1')
        env.pop('MICROMATH_FILTER_LEGACY', None)
        for raw in (False, True):
            p = run(['./sat/prove-lrat', goal, lrat, proof] + (['--raw'] if raw else []), env=env)
            assert run(['./check-solution', goal, proof]).stdout == b'challenge proven\n'
            log = p.stderr.decode()
            assert f'Filter layout id={n+1} width={width} outputs=1 goal_words={(width+63)//64}' in log, log
            assert f'Filter orientation literal={width} width={width} visited=0' in log, log
        # Single-use wide clauses also replay lazily, without a width cutoff.
        lazy_env = dict(env, MICROMATH_FILTER_PROFILE='1')
        lazy_env.pop('MICROMATH_FILTER_NO_LAZY')
        p = run(['./sat/prove-lrat', goal, lrat, proof, '--raw'], env=lazy_env)
        assert b'Filter lazy deferred 1; unit 1; conflict 0;' in p.stderr, p.stderr
        assert run(['./check-solution', goal, proof]).stdout == b'challenge proven\n'
        # A pipe has no lookahead. Its proof must still be accepted and checked.
        p = run(['./sat/prove-lrat', goal, '/dev/stdin', proof, '--raw'], env=lazy_env, input=text.encode())
        assert b'Filter layout ' not in p.stderr
        assert run(['./check-solution', goal, proof]).stdout == b'challenge proven\n'
        print(f'width {width}: bitvector, compact/raw proof, and pipe fallback passed')

    for width, outputs in ((5, [1, 3]), (5, [1, 3, 5]),
                           (65, list(range(1, 66))), (129, [1, 65, 129])):
        # Exercise multiple words and more than 64 requested directions too.
        literals = list(range(1, width + 1))
        z = width + 1
        clauses = [literals + [z], literals + [-z]]
        hints, units = [], []
        for i, output in enumerate(outputs):
            u = width + 2 + i
            units.append(u)
            group = []
            for literal in literals:
                if literal != output:
                    clauses.append([-literal, u])
                    group.append(len(clauses))
            clauses.append([-output, u])
            hints.append((group, len(clauses)))
        clauses.append([-u for u in units])
        n = len(clauses)
        text = f'{n+1} ' + ' '.join(map(str, literals)) + ' 0 1 2 0\n'
        for i, (group, last) in enumerate(hints):
            text += (f'{n+2+i} {units[i]} 0 ' +
                     ' '.join(map(str, group + [n+1, last])) + ' 0\n')
        text += (f'{n+2+len(units)} 0 ' +
                 ' '.join(str(n+2+i) for i in range(len(units))) + f' {n} 0\n')
        cnf.write_text(f'p cnf {units[-1]} {n}\n' +
                       ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses))
        lrat.write_text(text)
        run(['./sat/build-challenge', axioms, cnf, goal])
        for raw in (False, True):
            p = run(['./sat/prove-lrat', goal, lrat, proof] + (['--raw'] if raw else []), env=env)
            assert run(['./check-solution', goal, proof]).stdout == b'challenge proven\n'
            assert (f'Filter layout id={n+1} width={width} outputs={len(outputs)} '
                    f'goal_words={(width+63)//64}') in p.stderr.decode(), p.stderr[-3000:]
        print(f'width {width}, {len(outputs)} outputs: compact/raw replay passed')
