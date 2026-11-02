"""Reproducible workloads shared by C proof tests and measurements."""
def problem(signature, conflicts, clauses=''):
    return ('(primo-conflicts (version 1) (logic QF_UF) '
            '(signature (declare-sort U 0) ' + signature + ') (cnf ' + clauses +
            ') (conflicts ' + ' '.join('(conflict ' + c + ')' for c in conflicts) + '))')


def small(n):
    signature = '(declare-fun f (U) U) ' + ' '.join(
        f'(declare-const a{i} U) (declare-const b{i} U)' for i in range(n))
    return problem(signature, [f'(= a{i} b{i}) (not (= (f a{i}) (f b{i})))' for i in range(n)])


def wide(n, all_changed=True):
    signature = ' '.join(f'(declare-const a{i} U) (declare-const b{i} U)' for i in range(n))
    signature += ' (declare-fun h (' + ' '.join(['U'] * n) + ') U)'
    left = '(h ' + ' '.join(f'a{i}' for i in range(n)) + ')'
    right = '(h ' + ' '.join(f'b{i}' if all_changed or i == 0 else f'a{i}' for i in range(n)) + ')'
    equalities = ' '.join(f'(= a{i} b{i})' for i in range(n if all_changed else 1))
    return problem(signature, [equalities + f' (not (= {left} {right}))'])


def cyclic(n):
    term = '(f ' * n + 'c' + ')' * n
    return problem('(declare-const c U) (declare-fun f (U) U)',
                   [f'(= c (f c)) (not (= {term} c))'])


def chain(n):
    signature = ' '.join(f'(declare-const a{i} U)' for i in range(n+1))
    assumptions = ' '.join(f'(= a{i} a{i+1})' for i in range(n))
    return problem(signature, [assumptions + f' (not (= a0 a{n}))'])
