"""Standalone EUF checking, including differential closure tests."""
from pathlib import Path
from itertools import product
import random
import subprocess
import sys

sys.path.insert(0, str(Path('tests/smt/reference').resolve()))
from congruence import check, verify
from primo import Clause, Error, Literal, Parser, Problem, Term, abstraction, load, term_text

def c_check(p, clause):
    signature = {}
    for term in p.terms:
        signature[term.function] = len(term.arguments)
    declarations = ' '.join('(declare-fun ' + name + ' (' + ' '.join(['U']*arity) + ') U)'
                            for name, arity in signature.items())
    literals = []
    for lit in clause.literals:
        if lit.atom is None:
            literals.append('true' if lit.positive else 'false')
        else:
            a, b = lit.atom
            eq = f'(= {term_text(p,a)} {term_text(p,b)})'
            literals.append(eq if lit.positive else f'(not {eq})')
    source = ('(primo-conflicts (version 1) (logic QF_UF) (signature (declare-sort U 0) '
              + declarations + ') (cnf) (conflicts (conflict ' + ' '.join(literals) + ')))')
    result = subprocess.run(['./smt/check-conflicts', '-', '--explain'], input=source, text=True, capture_output=True)
    assert result.returncode in (0,1), result.stderr
    if result.returncode:
        assert 'is consistent under congruence closure' in result.stderr, result.stderr
    return result.returncode == 0



def problem(assumptions, clauses='', signature=None):
    signature = signature or ('(declare-sort U 0) (declare-const a U) (declare-const b U) '
                              '(declare-const c U) (declare-fun f (U) U) '
                              '(declare-fun g (U) U) (declare-fun h (U U) U)')
    return Parser(f'(primo-conflicts (version 1) (logic QF_UF) (signature {signature}) '
                  f'(cnf {clauses}) (conflicts (conflict {assumptions})))', 'fixture').problem()


valid = [
    'false', '(not true)', '(not (= a a))', '(= a b) (not (= b a))',
    '(= a b) (= b c) (not (= a c))',
    '(= a b) (not (= (f a) (f b)))',
    '(= a b) (not (= (f (g a)) (f (g b))))',
    '(= a b) (= (f a) c) (not (= (f b) c))',
    '(= a b) (not (= (h a a) (h b b)))',
    '(= a (f a)) (not (= a (f (f a))))',
    '(= (f a) b) (= (f c) a) (= b c) (not (= (g a) (g (f b))))',
    'true (= a b) (= a b) (not (not (= b c))) (not (= a c))',
]
invalid = [
    '', 'true', '(= a b)', '(= a (f a))', '(not (= a b))',
    '(= (f a) (f b)) (not (= a b))',  # no injectivity
    '(= a b) (not (= (f a) (g b)))',  # distinct functions
    '(= a b) (not (= (h a c) (h b a)))',
    '(= a b) (not (= a c))',
]
for text in valid:
    p = problem(text)
    result = check(p, p.conflicts[0])
    assert result.contradiction and c_check(p, p.conflicts[0]), text
    assert len(verify(p)) == 1
for text in invalid:
    p = problem(text, '(clause false)')  # CNF cannot supply conflict assumptions
    assert not check(p, p.conflicts[0]).contradiction and not c_check(p, p.conflicts[0]), text
    try:
        verify(p)
    except Error as error:
        assert 'conflict 1 is consistent' in str(error)
    else:
        raise AssertionError(text)

# Checking one conflict must not leave equalities behind for the next one.
p = problem('(= a b) (not (= a b))')
atom = p.conflicts[0].literals[0].atom
p.conflicts.append(Clause([Literal(atom, False)], 99))
try:
    verify(p)
except Error as error:
    assert 'fixture:99: conflict 2' in str(error)
else:
    raise AssertionError('conflicts leaked assumptions')


def reference(p, clause):
    """Deliberately simple fixed point: scan every pair of ground terms."""
    parent = list(range(len(p.terms)))

    def find(a):
        while parent[a] != a:
            a = parent[a]
        return a

    def merge(a, b):
        a, b = find(a), find(b)
        if a == b:
            return False
        parent[a] = b
        return True

    for lit in clause.literals:
        if lit.atom is None and not lit.positive:
            return True
        if lit.atom is not None and lit.positive:
            merge(*lit.atom)
    changed = True
    while changed:
        changed = False
        for i, a in enumerate(p.terms):
            for j, b in enumerate(p.terms[:i]):
                if a.function == b.function and all(find(x) == find(y) for x, y in zip(a.arguments, b.arguments)):
                    changed |= merge(i, j)
    return any(lit.atom is not None and not lit.positive and find(lit.atom[0]) == find(lit.atom[1])
               for lit in clause.literals)


rng = random.Random(20261102)
for trial in range(300):
    terms = [Term(name, ()) for name in ('a', 'b', 'c', 'd')]
    for _ in range(24):
        function, arity = rng.choice([('f', 1), ('g', 1), ('h', 2), ('k', 3)])
        term = Term(function, tuple(rng.randrange(len(terms)) for _ in range(arity)))
        if term not in terms:
            terms.append(term)
    literals = [Literal((rng.randrange(len(terms)), rng.randrange(len(terms))), rng.random() < .7)
                for _ in range(rng.randrange(1, 16))]
    p = Problem('random', {}, terms, [], [])
    clause = Clause(literals, 1)
    assert check(p, clause).contradiction == reference(p, clause) == c_check(p, clause), (trial, terms, literals)

# A long cascade of congruences, with only reachable terms considered.
terms = [Term('a', ()), Term('b', ())]
left, right = 0, 1
for _ in range(2000):
    terms.extend([Term('f', (left,)), Term('f', (right,))])
    left, right = len(terms)-2, len(terms)-1
terms.append(Term('unused', ()))
p = Problem('deep', {}, terms, [], [])
result = check(p, Clause([Literal((0, 1)), Literal((left, right), False)], 1))
assert result.contradiction and result.terms == 4002 and result.congruence_merges == 2000
assert term_text(p, left).count('(f ') == 2000

# The Boolean abstraction preserves orientation and reflexive atoms. Conflict
# literals are negated; clauses retain their IDs even when tautological.
p = problem('(= a b) (not (= b a))', '(clause (= a b) (not (= b a))) (clause (= a a))')
atoms, clauses, origins, variables = abstraction(p)
assert variables == 3 and clauses == [[1, -2], [3], [-1, 2]]
assert origins == [('cnf', 1), ('cnf', 2), ('conflict', 1)]
p = problem('false', '(clause true) (clause false)')
assert abstraction(p)[1:] == ([[1, -1], [], [1, -1]], [('cnf', 1), ('cnf', 2), ('conflict', 1)], 1)

# Quoted names/comments parse consistently, including syntax-like spellings.
quoted = problem('(not (= |odd name| |odd name|))', signature='(declare-sort U 0) (declare-const |odd name| U)')
assert verify(quoted) and term_text(quoted, 0) == '|odd name|'
for broken in (
    '(primo-conflicts (version 2))',
    '(primo-conflicts (version 1) (logic QF_UF) (signature (declare-sort U 0) (declare-fun p () Bool)) (cnf))',
    '(primo-conflicts (version 1) (logic QF_UF) (signature (declare-sort U 0)) (cnf) (conflicts (clause false)))',
    '(primo-conflicts (version 1) (logic QF_UF) (signature (declare-sort U 0)) (cnf) (conflicts (conflict unknown)))',
    '(primo-conflicts (version 1) (logic QF_UF) (signature (declare-sort U 0)) (cnf) (conflicts (conflict "false")))',
    '(primo-conflicts (version 1) (logic QF_UF) (signature (declare-sort U 0)) (cnf) (conflicts (conflict false))',
):
    try:
        Parser(broken, 'bad').problem()
    except Error:
        pass
    else:
        raise AssertionError(broken)
for flag in ('-h', '--help'):
    assert subprocess.run(['./smt/check-conflicts', flag], capture_output=True).returncode == 0
p = subprocess.run(['./smt/check-conflicts', 'smt/example.primo'], capture_output=True)
assert p.returncode == 0 and p.stdout == b'checked 1 conflicts\n'

# The larger bundled example needs propositional reasoning before any unit
# propagation can begin. Every helper (and every original clause) matters.
p = load('smt/branching.primo')
assert len(p.conflicts) == 4 and len(verify(p)) == 4
_, clauses, _, variables = abstraction(p)
assert variables == 6 and len(clauses) == 8 and all(len(c) >= 2 for c in clauses)


def satisfiable(clauses):
    return any(all(any(values[abs(lit)-1] == (lit > 0) for lit in clause) for clause in clauses)
               for values in product((False, True), repeat=variables))


assert not satisfiable(clauses)
for i in range(len(clauses)):
    assert satisfiable(clauses[:i] + clauses[i+1:]), i
print('C congruence closure: theory cases and 300 differential cases passed; Python reference also checked 2000 nested applications.')
