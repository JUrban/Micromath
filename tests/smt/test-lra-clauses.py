"""Replay all Boolean clause obligations, independently of LRA witnesses."""
from pathlib import Path
import os
import random
import subprocess
import tempfile

def run(*args):
    p = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert p.returncode == 0, (args, p.stdout, p.stderr)
    return p.stdout + p.stderr

with tempfile.TemporaryDirectory(prefix='micromath-lra-clauses-') as directory:
    d = Path(directory)
    base = d/'base.umd'
    run('./build-axioms', '--fragment', 'finitary', str(base))
    sources = list(sorted(Path('smt/lra-starter/inputs').glob('*.smt2')))
    gates = d/'gates.smt2'
    gates.write_text('''(set-logic QF_LRA)
(declare-const p Bool) (declare-const q Bool) (declare-const x Real)
(assert (and (= p q) (ite p (< x 0) (not q)) (=> p q) (xor p q) true false))
(check-sat)
''')
    sources += [gates]
    # A gate operand can contain another operand. Splitting the smaller
    # operand first must not leave the changed larger operand unassigned.
    overlapping = d/'overlapping.smt2'
    overlapping.write_text('''(set-logic QF_LRA)
(declare-const p Bool) (declare-const q Bool) (declare-const r Bool)
(assert (or p (and p q)))
(assert (or (and p q) p))
(assert (and p (or p q)))
(assert (=> p (and p q)))
(assert (= p (and p q)))
(assert (xor (and p q) p))
(assert (ite p (and p q) (or p r)))
(assert (ite (or p r) (and p q) p))
(assert (or (not p) (and (not p) q)))
(assert (or p (and p (or p q))))
(check-sat)
''')
    sources += [overlapping]
    wide = d/'wide.smt2'
    names = [f'p{i}' for i in range(65)]
    chain = names[-1]
    for name in reversed(names[:-1]):
        chain = f'(or {name} {chain})'
    conjunction = chain.replace('(or ', '(and ')
    wide.write_text('(set-logic QF_LRA)' + ''.join(f'(declare-const {n} Bool)' for n in names) +
        f'(assert {chain})(assert (= {chain} p0))(assert (or {conjunction} (not p0)))' +
        f'(assert (= (and (not p0) (not p1) p2 p3 p4) p5))' +
        f'(assert (= (or (not p0) (not p1) p2 p3 p4) p5))')
    sources += [wide]
    random_gates = d/'random-gates.smt2'
    rng = random.Random(4751)
    def expression(depth):
        if not depth or rng.randrange(4) == 0:
            return rng.choice(['p', 'q', 'r', 'true', 'false'])
        op = rng.choice(['and', 'or', 'not', '=>', '=', 'xor', 'ite'])
        n = 1 if op == 'not' else 3 if op == 'ite' else rng.randrange(2, 6) if op in ('and', 'or') else 2
        return '(' + op + ' ' + ' '.join(expression(depth-1) for _ in range(n)) + ')'
    random_gates.write_text('(set-logic QF_LRA)' + ''.join(f'(declare-const {n} Bool)' for n in 'pqr') +
        ''.join(f'(assert {expression(4)})' for _ in range(40)))
    sources += [random_gates]
    for i, source in enumerate(sources):
        problem, obligations, proof = (d/f'{i}.{ext}' for ext in ('umd', 'obligations.umd', 'ump'))
        run('./smt/build-lra-challenge', str(base), str(source), str(problem))
        run('./build/tests/smt/test-lra-clauses', str(problem), str(obligations), str(proof))
        assert 'challenge proven' in run('./check-solution', str(obligations), str(proof))
        if source == overlapping:
            # Retained gate templates still work when the recipe cache is full.
            os.environ['LRA_TEST_TINY_CACHE'] = '1'
            run('./build/tests/smt/test-lra-clauses', str(problem), str(obligations), str(proof))
            del os.environ['LRA_TEST_TINY_CACHE']
            assert 'challenge proven' in run('./check-solution', str(obligations), str(proof))
print('LRA Boolean clause obligations: standalone replay passed')
