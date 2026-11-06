"""Replay all Boolean clause obligations, independently of LRA witnesses."""
from pathlib import Path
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
    for i, source in enumerate(sources):
        problem, obligations, proof = (d/f'{i}.{ext}' for ext in ('umd', 'obligations.umd', 'ump'))
        run('./smt/build-lra-challenge', str(base), str(source), str(problem))
        run('./build/tests/smt/test-lra-clauses', str(problem), str(obligations), str(proof))
        assert 'challenge proven' in run('./check-solution', str(obligations), str(proof))
print('LRA Boolean clause obligations: standalone replay passed')
