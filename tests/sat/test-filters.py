"""Independent replay and cold/warm cost comparison of unary-filter LRAT proofs.

The large bv_decide case is deliberately excluded. Run after building the SAT
frontends, checker and Boolean axioms builder.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time


def run(args, **kw):
    p = subprocess.run(list(map(str, args)), capture_output=True, **kw)
    assert p.returncode == 0, (args, p.stdout, p.stderr)
    return p


with tempfile.TemporaryDirectory(prefix='sat-filters-') as directory:
    root = Path(directory)
    axioms = root/'axioms.dump'
    run(['./build-axioms', '--boolean', axioms])
    cases = [(name, Path('experiments/lrat-sharing/inputs')/(name+'.cnf'),
              Path('experiments/lrat-sharing/inputs')/(name+'.lrat'))
             for name in ('shared-chain', 'rederived-premise')]
    cases = [case for case in cases if case[1].exists()]
    cases.append(('unsat5', Path('sat/examples/unsat5.cnf'), Path('sat/examples/unsat5.lrat')))
    # The first two binary hints share the same false antecedent, hence the
    # same CNF cofactor. The third has a different antecedent. All three
    # outputs are needed to close the final four-literal conflict.
    shared = [[1,2], [1,3], [4,5], [-2,-3,-5,6], [-1], [-4], [-6]]
    shared_cnf, shared_lrat = root/'shared-binary.cnf', root/'shared-binary.lrat'
    shared_cnf.write_text('p cnf 6 7\n'+''.join(' '.join(map(str,c))+' 0\n' for c in shared))
    shared_lrat.write_text('8 6 0 1 2 3 4 0\n9 0 8 7 0\n')
    cases.append(('shared-binary-cofactor', shared_cnf, shared_lrat))
    # Learned trees share the (1,2) subtree, but belong to different clauses.
    # Reusing its algebra must preserve independent clause-local parent links.
    shared = [[1,2,3,4,7], [1,2,3,4,-7], [1,2,5,6,8], [1,2,5,6,-8],
              [-1], [-2], [-3], [-5], [-4,-6]]
    shared_cnf, shared_lrat = root/'shared-tree.cnf', root/'shared-tree.lrat'
    shared_cnf.write_text('p cnf 8 9\n'+''.join(' '.join(map(str,c))+' 0\n' for c in shared))
    shared_lrat.write_text('10 1 2 3 4 0 1 2 0\n11 1 2 5 6 0 3 4 0\n'
                           '12 0 5 6 7 8 10 11 9 0\n')
    cases.append(('shared-learned-subtree', shared_cnf, shared_lrat))
    solver = Path('sat/cadical/build/cadical')
    if solver.exists():
        for holes in (4, 5):
            pigeons = holes+1
            def v(p,h): return 1+p*holes+h
            clauses = [[v(p,h) for h in range(holes)] for p in range(pigeons)]
            clauses += [[-v(p,h), -v(q,h)] for h in range(holes)
                        for p in range(pigeons) for q in range(p+1,pigeons)]
            cnf, lrat = root/f'php-{pigeons}-{holes}.cnf', root/f'php-{pigeons}-{holes}.lrat'
            cnf.write_text(f'p cnf {pigeons*holes} {len(clauses)}\n' +
                           ''.join(' '.join(map(str,c))+' 0\n' for c in clauses))
            p = subprocess.run([str(solver), '-q', '-n', '--lrat', '--no-binary',
                                '--no-factor', str(cnf), str(lrat)], capture_output=True)
            assert p.returncode == 20, p.stderr
            cases.append((cnf.stem, cnf, lrat))
    for name, cnf, lrat in cases:
        goal, proof = root/'goal.dump', root/'solution.proof'
        run(['./sat/build-challenge', axioms, cnf, goal])
        costs = []
        for filters in (False, True):
            env = dict(os.environ)
            env['MICROMATH_SAT_FILTERS'] = '0'
            env.pop('MICROMATH_FILTER_PROFILE', None)
            if filters:
                env.update(MICROMATH_SAT_FILTERS='1', MICROMATH_FILTER_PROFILE='1')
            start = time.monotonic()
            p = run(['./sat/prove-lrat', goal, lrat, proof], env=env)
            elapsed = time.monotonic()-start
            assert run(['./check-solution', goal, proof]).stdout == b'challenge proven\n'
            log = p.stderr.decode()
            counts = re.search(r'exported (\d+) of (\d+) kernel steps', log)
            costs.append(f'{"filters" if filters else "signed"}: {counts[2]} executed, '
                         f'{counts[1]} exported, {elapsed:.3f}s')
            if filters:
                profile = re.search(r'Filter applications (\d+): (\d+) kernel steps; orientation preparation (\d+); assumptions (\d+)', log)
                assert profile, log
                costs.append(profile[0])
                phases=next(l for l in log.splitlines() if l.startswith('Filter replay tree '))
                costs.append(phases)
        print(name+': '+'; '.join(costs), flush=True)
        if name == 'shared-learned-subtree':
            # A false diagnostic/strategy switch must be equivalent to leaving
            # it unset, including for the actual recorded proof and logging.
            flags = ('LEGACY', 'KEEP_PREPARATION', 'NO_LAZY', 'NO_SMALL',
                     'AND_NEGATIVE', 'BINARY', 'PROFILE', 'CLAUSE_PROFILE',
                     'ORIENTATION_PROFILE')
            clean = {k: v for k, v in os.environ.items()
                     if not k.startswith('MICROMATH_FILTER_')}
            clean['MICROMATH_SAT_FILTERS'] = '1'
            args = ['./sat/prove-lrat', goal, lrat, proof, '--raw']
            run(args, env=clean)
            expected = proof.read_bytes()
            zero = dict(clean, **{'MICROMATH_FILTER_'+k: '0' for k in flags})
            result = run(args, env=zero)
            assert b'Filter ' not in result.stderr, result.stderr
            assert proof.read_bytes() == expected
            assert run(['./check-solution', goal, proof]).stdout == b'challenge proven\n'
print('Small LRAT proofs passed independent replay with both backends.')
