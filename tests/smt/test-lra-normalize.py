"""Kernel replay for linear collection, including balanced sparse stress cases."""
from pathlib import Path
import random
import subprocess
import tempfile

def run(*args):
    p = subprocess.run([str(a) for a in args], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert p.returncode == 0, (args, p.stdout, p.stderr)
    return p.stdout + p.stderr

def balanced(parts):
    if len(parts) == 1:
        return parts[0]
    mid = len(parts)//2
    return f'(+ {balanced(parts[:mid])} {balanced(parts[mid:])})'

with tempfile.TemporaryDirectory(prefix='micromath-lra-normalize-') as directory:
    d = Path(directory)
    run('./build-axioms', '--fragment', 'finitary', d/'base.umd')
    (d/'variables.smt2').write_text('(set-logic QF_LRA)\n'+''.join(f'(declare-const x{i} Real)\n' for i in range(32))+'(check-sat)\n')
    run('./smt/build-lra-challenge', d/'base.umd', d/'variables.smt2', d/'variables.umd')
    forms = '''
((+ (+ x0 (/ 1 3)) (+ (- x0) (/ 1 6)) (- (/ 1 2))) 0)
((+ (+ x0 (/ 1 3)) (+ (- x0) (/ 1 6)) (- (/ 1 2)) 7) 7)
((- x0 x0) 0)
((+ x0 (* (- 1) x0)) 0)
((+ x0 x1 (- x0) (- x1)) 0)
((+ (* 2 x0) (* 3 x0) (* (- 5) x0) 1) 1)
((+ (* (/ 1 2) x0) (* (/ 1 3) x0) (* (/ (- 5) 6) x0)) 0)
((+ (* 2 (+ x0 x1)) (* (- 2) (+ x1 x0)) 3) 3)
((+ (- x0 x0) (- x1 x1)) 0)
((+ (- 0 (+ x0 x1)) x0 x1) 0)
((+ (* (/ 1 3) (+ x0 x1)) (* (/ 2 3) (+ x1 x0)) (- x0) (- x1)) 0)
'''
    # Changing an inner sum's children must not make distribution/negation
    # reread the old kernel definition of its retained output node.
    forms += """
((+ (* 3 (+ (+ x1 x0) (+ (- x1) x2))) (* (- 3) (+ x0 x2))) 0)
((+ (- (+ (+ x1 x0) (+ (- x1) x2))) x0 x2) 0)
((+ (* 2 (+ x0 (- x0) 7)) (- 14)) 0)
"""
    rng = random.Random(1729)
    for rounds in (1, 4):
        terms = []
        for _ in range(rounds):
            for i in range(32):
                a = rng.randrange(1, 8)
                terms += [f'(* {a} x{i})', f'(* (- {a}) x{i})']
        rng.shuffle(terms)
        forms += f'({balanced(terms)} 0)\n'
    forms += '''
((+ (* (- 2) x0) (* 2 x0)) 0)
((+ (* 3 (- (* 2 x0))) (* 6 x0)) 0)
((+ (* (- 3) (- (* 2 x0))) (* (- 6) x0)) 0)
((+ (- (* (/ 2 3) x0)) (* (/ 2 3) x0)) 0)
((+ (- (* (/ (- 2) 3) x0)) (* (/ (- 2) 3) x0)) 0)
((+ (- (- x0)) (- x0)) 0)
'''
    (d/'expressions.sexp').write_text(forms)
    report = run('./build/tests/smt/test-lra-normalize', d/'variables.umd', d/'expressions.sexp', d/'challenge.umd', d/'solution.ump')
    assert 'challenge proven' in run('./check-solution', d/'challenge.umd', d/'solution.ump')
    print(report.strip())
print('LRA linear normalization: fractional coefficients, cancellation and 32-variable stress proofs replayed')
