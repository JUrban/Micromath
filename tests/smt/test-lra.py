"""Complete QF_LRA proofs, independent replay, theory reuse and bad witnesses."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
os.chdir(root)
solver = root/'sat/cadical/build/cadical'
if not solver.is_file():
    solver = shutil.which('cadical')
if not solver:
    print('LRA end-to-end tests skipped: CaDiCaL is unavailable')
    raise SystemExit(0)

def run(*args, ok=True):
    p = subprocess.run([str(a) for a in args], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert (p.returncode == 0) == ok, (args, p.returncode, p.stdout, p.stderr)
    return p.stdout + p.stderr

with tempfile.TemporaryDirectory(prefix='micromath-lra-') as directory:
    d = Path(directory)
    base = d/'base.umd'
    run('./build-axioms', '--fragment', 'finitary', base)
    serial = 0
    def prove(source, cert, theory=base, save=None, options=()):
        global serial
        serial += 1
        challenge = d/f'challenge-{serial}.umd'
        proof = d/f'solution-{serial}.ump'
        run('./smt/build-lra-challenge', theory, source, challenge)
        args = ['./smt/prove-lra', challenge, cert, proof, '--cadical', solver, *options]
        if save:
            args += ['--save', save]
        report = run(*args)
        assert 'challenge proven' in run('./check-solution', challenge, proof)
        pieces = [int(n) for n in re.findall(r'^(?:Library preparation|Source conversion|LRA checking|SAT checking): (\d+)', report, re.M)]
        generated = int(re.search(r'/ (\d+) generated steps', report)[1])
        assert sum(pieces) == generated, report
        return challenge, proof, report

    saved = d/'developed.umd'
    _, _, fresh = prove('smt/examples/lra.smt2', 'smt/examples/lra.sexp', save=saved)
    challenge, _, reused = prove('smt/examples/lra.smt2', 'smt/examples/lra.sexp', theory=saved)
    fresh_steps = int(re.search(r'Proof: (\d+) exported', fresh)[1])
    reused_steps = int(re.search(r'Proof: (\d+) exported', reused)[1])
    assert reused_steps < fresh_steps // 5, (fresh, reused)
    print(f'LRA theory reuse: {fresh_steps} -> {reused_steps} exported steps')

    # Streaming and compressed export use exactly the same proof/checker path.
    if shutil.which('zstd'):
        compressed = d/'stream.ump.zst'
        run('./smt/prove-lra', challenge, 'smt/examples/lra.sexp', compressed,
            '--cadical', solver, '--raw', '--zstd-level', '1')
        assert 'challenge proven' in run('./check-solution', challenge, compressed)

    inputs = Path('smt/lra-starter/inputs')
    for source in sorted(inputs.glob('*.smt2')):
        prove(source, Path('smt/lra-starter/certificates')/(source.stem+'.sexp'), theory=saved)

    def fixture(name, declarations, assertions, conflicts):
        source, cert = d/(name+'.smt2'), d/(name+'.sexp')
        source.write_text('(set-logic QF_LRA)\n'+declarations+'\n'+assertions+'\n(check-sat)\n')
        signature = declarations.replace('declare-const', 'declare-fun')
        signature = re.sub(r'\(declare-fun ([^ ]+) (Real|Bool)\)', r'(declare-fun \1 () \2)', signature)
        cert.write_text('(primo-conflicts (version 2) (logic QF_LRA) (signature '+signature+') (cnf) (conflicts '+conflicts+'))\n')
        return source, cert

    source, cert = fixture('zero-weight', '(declare-const x Real) (declare-const y Real)',
        '(assert (<= x 0)) (assert (>= x 1))',
        '(conflict-lra ((<= x 0) 1) ((<= 1 x) 1) ((<= y 10) 0))')
    prove(source, cert, theory=saved)
    source, cert = fixture('nested-ite', '(declare-const x Real) (declare-const p Bool)',
        '(assert (<= (+ x (ite (not p) 1 2)) 0)) (assert (>= x 0))',
        '(conflict-lra ((<= (+ x 1) 0) 1) ((<= 0 x) 1))\n'
        '(conflict-lra ((<= (+ x 2) 0) 1) ((<= 0 x) 1))')
    prove(source, cert, theory=saved)
    source, cert = fixture('negative-divisor', '(declare-const x Real)',
        '(assert (>= (/ x (- 2)) 0)) (assert (>= x 1))',
        '(conflict-lra ((<= 0 (/ x (- 2))) 2) ((<= 1 x) 1))')
    prove(source, cert, theory=saved)

    # This one-premise conflict also exercises a global unit clause.
    source, cert = fixture('strict-unit', '(declare-const x Real)',
        '(assert (< x x))', '(conflict-lra ((< x x) 1))')
    prove(source, cert, theory=saved)

    # Producer CNF cannot replace the source statement or add axioms.
    source, cert = fixture('unrelated-cnf', '(declare-const p Bool)', '(assert p)', '')
    cert.write_text(cert.read_text().replace('(cnf)', '(cnf (clause false))'))
    bad = d/'bad.umd'
    run('./smt/build-lra-challenge', saved, source, bad)
    text = run('./smt/prove-lra', bad, cert, d/'bad.ump', '--cadical', solver, ok=False)
    assert 'do not yield a propositional refutation' in text

    source, cert = fixture('bad-weight', '(declare-const x Real)',
        '(assert (<= x 0)) (assert (>= x 1))',
        '(conflict-lra ((<= x 0) 0) ((<= 1 x) 1))')
    run('./smt/build-lra-challenge', saved, source, bad)
    text = run('./smt/prove-lra', bad, cert, d/'bad.ump', '--cadical', solver, ok=False)
    assert 'do not cancel' in text
    cert.write_text(cert.read_text().replace('((<= x 0) 0)', '((<= x 0) (/ 1 0))'))
    assert 'positive denominator' in run('./smt/prove-lra', bad, cert, d/'bad.ump', ok=False)
    source, cert = fixture('lost-strictness', '(declare-const x Real)',
        '(assert (<= x 0)) (assert (> x 0))',
        '(conflict-lra ((<= x 0) 1) ((<= 0 x) 1))')
    run('./smt/build-lra-challenge', saved, source, bad)
    assert 'not a contradiction' in run('./smt/prove-lra', bad, cert, d/'bad.ump', ok=False)
print('LRA: source challenges, kernel conflict proofs, LRAT replay, saved theories and rejection tests passed')
