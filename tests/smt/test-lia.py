"""Integer cuts, original-source challenges, saved theory reuse and replay."""
from pathlib import Path
import re
import shutil
import subprocess
import struct
import tempfile

root = Path(__file__).resolve().parents[2]
solver = root/'sat/cadical/build/cadical'
if not solver.is_file():
    solver = shutil.which('cadical')
if not solver:
    print('LIA end-to-end tests skipped: CaDiCaL is unavailable')
    raise SystemExit(0)

def run(*args, ok=True):
    p = subprocess.run([str(a) for a in args], cwd=root, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert (p.returncode == 0) == ok, (args, p.returncode, p.stdout, p.stderr)
    return p.stdout + p.stderr

def exported(report):
    return int(re.search(r'Proof: (\d+) exported', report)[1])

with tempfile.TemporaryDirectory(prefix='micromath-lia-') as directory:
    d = Path(directory)
    base = d/'base.umd'
    run('./build-axioms', '--fragment', 'finitary', base)
    # Prove the universally quantified helper laws, not just numeric examples.
    for name in ('discrete', 'cut', 'eq', 'add'):
        challenge, proof = d/(name+'.umd'), d/(name+'.ump')
        run('./build/tests/test-lia-laws', base, name, challenge, proof)
        assert 'challenge proven' in run('./check-solution', challenge, proof)

    serial = 0
    def prove(source, cert, theory=base, save=None):
        global serial
        serial += 1
        challenge, proof = d/f'challenge-{serial}.umd', d/f'solution-{serial}.ump'
        run('./smt/build-lia-challenge', theory, source, challenge)
        # No rational definitions or theorems are loaded, even after saving.
        assert b'definition.rational.' not in challenge.read_bytes()
        assert b'theorem.rational.' not in challenge.read_bytes()
        args = ['./smt/prove-lia', challenge, cert, proof, '--cadical', solver]
        if save:
            args += ['--save', save]
        report = run(*args)
        assert 'challenge proven' in run('./check-solution', challenge, proof)
        pieces = [int(n) for n in re.findall(r'^(?:Library preparation|Source conversion|LIA checking|SAT checking): (\d+)', report, re.M)]
        generated = int(re.search(r'/ (\d+) generated steps', report)[1])
        assert sum(pieces) == generated, report
        return challenge, proof, report

    saved = d/'developed.umd'
    challenge, proof, fresh = prove('smt/examples/lia.smt2', 'smt/examples/lia.sexp', save=saved)
    presentation = run('./print-dump', '--math', challenge)
    assert 'ratAdd' not in presentation and 'ratMul' not in presentation
    assert '(3 * (x X Y))' in presentation
    assert '<=' in presentation and ' + ' in presentation
    challenge2, proof2, reused = prove('smt/examples/lia.smt2', 'smt/examples/lia.sexp', theory=saved)
    assert exported(reused) < exported(fresh)//10, (fresh, reused)
    print(f'LIA example: {exported(fresh)} steps / {proof.stat().st_size} bytes; '
          f'saved integer theory: {exported(reused)} steps / {proof2.stat().st_size} bytes')
    # Building a challenge only appends definitions, preserving all axioms.
    original, built = base.read_bytes(), challenge.read_bytes()
    last, count = struct.unpack_from('<QQ', original, 8)
    newlast, newcount = struct.unpack_from('<QQ', built, 8)
    assert original[24:24+32*count] == built[24:24+32*count]
    assert newcount-count == newlast-last
    for i in range(newcount-count):
        out, f, x, y = struct.unpack_from('<4Q', built, 24+32*(count+i))
        assert out == last+i+1 and max(f, x, y) < out
    # Deterministic problem construction, and integer library precedes inputs.
    copy = d/'copy.umd'
    run('./smt/build-lia-challenge', base, 'smt/examples/lia.smt2', copy)
    assert copy.read_bytes() == challenge.read_bytes()
    named = run('./print-dump', '--named', copy)
    assert named.index('def intLe') < named.index('def x ')
    if shutil.which('zstd'):
        compressed = d/'stream.ump.zst'
        run('./smt/prove-lia', challenge2, 'smt/examples/lia.sexp', compressed,
            '--cadical', solver, '--raw', '--zstd-level', '1')
        assert 'challenge proven' in run('./check-solution', challenge2, compressed)

    def fixture(name, declarations, assertions, conflicts):
        source, cert = d/(name+'.smt2'), d/(name+'.sexp')
        source.write_text('(set-logic QF_LIA)\n'+declarations+'\n'+assertions+'\n(check-sat)\n')
        signature = re.sub(r'\(declare-const ([^ ]+) (Int|Bool)\)', r'(declare-fun \1 () \2)', declarations)
        cert.write_text('(primo-conflicts (version 2) (logic QF_LIA) (signature '+signature+') (cnf) (conflicts '+conflicts+'))\n')
        return source, cert

    def conflict(premises, refs, divisor=1):
        return '(conflict-lia (premises '+premises+') (proof (cut bad '+str(divisor)+' '+refs+') (contradiction bad)))'

    source, cert = fixture('unused-inputs',
        '(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const x Int)',
        '(assert p)(assert (not p))(assert (or q (and q r)))',
        conflict('(a (<= x 0)) (b (<= 1 x))', '(a 1) (b 1)'))
    _, _, report = prove(source, cert)
    assert '2/3 source clauses, 0/3 gate clauses, 0/1 theory conflicts' in report, report
    assert 'LIA checking: 0 kernel steps' in report, report

    cases = [
        ('strict', '(declare-const x Int)', '(assert (< x x))',
         '(conflict-lia (premises (a (< x x))) (proof (contradiction a)))'),
        ('signed', '(declare-const x Int)', '(assert (not (< x 1))) (assert (not (<= 1 x)))',
         conflict('(a (not (< x 1))) (b (not (<= 1 x)))', '(a 1) (b 1)')),
        ('equal', '(declare-const x Int)', '(assert (= x 1)) (assert (< x 1))',
         conflict('(a (<= 1 x)) (b (< x 1))', '(a 1) (b 1)')),
        ('ite', '(declare-const x Int) (declare-const p Bool)',
         '(assert (<= (+ x (ite p 1 2)) 0)) (assert (>= x 0))',
         ' '.join(conflict(f'(a (<= (+ x {n}) 0)) (b (<= 0 x))', '(a 1) (b 1)') for n in (1, 2))),
        ('negative-floor', '(declare-const x Int)', '(assert (<= (* 5 x) (- 17))) (assert (<= (- 3) x))',
         '(conflict-lia (premises (a (<= (* 5 x) (- 17))) (b (<= (- 3) x))) '
         '(proof (cut rounded 5 (a 1)) (cut bad 1 (rounded 1) (b 1)) (contradiction bad)))'),
        ('propositional', '(declare-const p Bool)', '(assert p) (assert (not p))', ''),
        ('overlapping-gates', '(declare-const p Bool) (declare-const q Bool)',
         '(assert (or p (and p q))) (assert (not p))', ''),
        ('constant-false', '', '(assert false)', ''),
    ]
    for args in cases:
        source, cert = fixture(*args)
        prove(source, cert, theory=saved)

    # Balanced many-variable cancellation, repeated small coefficients, and
    # source Boolean gates rather than an already clausal input.
    n = 32
    declarations = ' '.join(f'(declare-const v{i} Int)' for i in range(n))
    weights = [i % 15 + 1 for i in range(n)]
    total = '(+ '+' '.join(f'(* {w} v{i})' for i, w in enumerate(weights))+')'
    premises = ' '.join(f'(a{i} (<= 0 v{i}))' for i in range(n)) + f' (sum (<= {total} (- 1)))'
    refs = ' '.join(f'(a{i} {w})' for i, w in enumerate(weights))+' (sum 1)'
    assertions = '(assert (and '+' '.join(f'(<= 0 v{i})' for i in range(n))+f' (<= {total} (- 1))))'
    source, cert = fixture('stress', declarations, assertions, conflict(premises, refs))
    _, proof, report = prove(source, cert, theory=saved)
    print(f'LIA 32-variable cancellation: {exported(report)} steps / {proof.stat().st_size} bytes')

    chained = '(conflict-lia (premises (a (<= 1 0))) (proof '
    previous = 'a'
    for i in range(128):
        chained += f'(cut step{i} 1 ({previous} 1)) '
        previous = f'step{i}'
    chained += f'(contradiction {previous})))'
    source, cert = fixture('long-chain', '', '(assert (<= 1 0))', chained)
    prove(source, cert, theory=saved)

    source, good = fixture('invalid', '(declare-const x Int)', '(assert (<= (* 2 x) 0)) (assert (<= 1 x))',
                           conflict('(a (<= (* 2 x) 0)) (b (<= 1 x))', '(a 1) (b 2)'))
    dump = d/'invalid.umd'
    run('./smt/build-lia-challenge', saved, source, dump)
    text = good.read_text()
    mutations = [
        text.replace('(cut bad 1', '(cut bad 0'),
        text.replace('(a 1)', '(a -1)'),
        text.replace('(a 1)', '(missing 1)'),
        text.replace('(cut bad 1', '(cut a 1'),
        text.replace('(a 1)', '(bad 1)'),
        text.replace('(a 1) (b 2)', '(a 0) (b 0)'),
        text.replace('(contradiction bad)', '(contradiction a)'),
        text.replace('(cut bad 1 (a 1) (b 2))', '(cut bad 3 (a 1))'),
    ]
    for i, text in enumerate(mutations):
        bad = d/f'bad-{i}.sexp'
        bad.write_text(text)
        run('./smt/prove-lia', dump, bad, d/'bad.ump', '--cadical', solver, ok=False)
    # A producer CNF is never an alternative source or an axiom.
    source, cert = fixture('unrelated', '(declare-const p Bool)', '(assert p)', '')
    cert.write_text(cert.read_text().replace('(cnf)', '(cnf (clause false))'))
    run('./smt/build-lia-challenge', saved, source, dump)
    assert 'do not yield a propositional refutation' in run('./smt/prove-lia', dump, cert, d/'bad.ump', '--cadical', solver, ok=False)
    for i, expression in enumerate(('(* x x)', '(/ x 2)', '(div x 2)', '(mod x 2)', '0.5')):
        source = d/f'unsupported-{i}.smt2'
        source.write_text('(set-logic QF_LIA) (declare-const x Int) (assert (= x '+expression+'))')
        run('./smt/build-lia-challenge', base, source, dump, ok=False)
print('LIA: universal cut laws, strict/negative comparisons, equality/ite, saved theories, stress and rejection tests passed')
