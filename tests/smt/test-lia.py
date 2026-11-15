"""Integer cuts, original-source challenges, saved theory reuse and replay."""
from pathlib import Path
import os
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

def run(*args, ok=True, env=None):
    p = subprocess.run([str(a) for a in args], cwd=root, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
    assert (p.returncode == 0) == ok, (args, p.returncode, p.stdout, p.stderr)
    return p.stdout + p.stderr

def exported(report):
    return int(re.search(r'Proof: (\d+) exported', report)[1])

with tempfile.TemporaryDirectory(prefix='micromath-lia-') as directory:
    d = Path(directory)
    base = d/'base.umd'
    run('./build-axioms', '--fragment', 'finitary', base)
    # Prove the universally quantified helper laws, not just numeric examples.
    for name in ('discrete', 'discrete-eq', 'cut', 'eq', 'add'):
        challenge, proof = d/(name+'.umd'), d/(name+'.ump')
        run('./build/tests/test-lia-laws', base, name, challenge, proof)
        assert 'challenge proven' in run('./check-solution', challenge, proof)

    serial = 0
    def prove(source, cert, theory=base, save=None, env=None, raw=False):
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
        if raw:
            args += ['--raw']
        report = run(*args, env=env)
        assert 'challenge proven' in run('./check-solution', challenge, proof)
        pieces = [int(n) for n in re.findall(r'^(?:Library preparation|Source conversion|LIA checking|SAT checking): (\d+)', report, re.M)]
        generated = int(re.search(r'/ (\d+) generated steps', report)[1])
        assert sum(pieces) == generated, report
        return challenge, proof, report

    saved = d/'developed.umd'
    challenge, proof, fresh = prove('smt/examples/lia.smt2', 'smt/examples/lia.sexp', save=saved)
    cache_challenge, cache_proof = d/'cache.umd', d/'cache.ump'
    cache_env = dict(os.environ, MICROMATH_LIA_NORMALIZATION_CACHE='1')
    print(run('./build/tests/test-lia-normalize-cache', challenge, cache_challenge, cache_proof, env=cache_env).strip())
    assert 'challenge proven' in run('./check-solution', cache_challenge, cache_proof)
    rejected = run('./build/tests/test-lia-normalize-cache', challenge, cache_challenge, cache_proof, 'bad', ok=False, env=cache_env)
    assert 'integer linear identity residual is zero' in rejected, rejected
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

    # Different guards, the same unconditional arithmetic identity. Every
    # disjunct needs its own clause, so replay must actually reuse the result.
    branches, witnesses = [], []
    for i in range(12):
        extra = f'(<= y {i})'
        branches.append(f'(and (<= x 0) (<= 1 x) {extra})')
        witnesses.append(conflict(f'(a (<= x 0)) (b (<= 1 x)) (unused {extra})', '(a 1) (b 1)'))
    source, cert = fixture('normalization-reuse', '(declare-const x Int)(declare-const y Int)',
        '(assert (or '+' '.join(branches)+'))', ' '.join(witnesses))
    _, _, uncached = prove(source, cert, env=dict(os.environ, MICROMATH_LIA_NORMALIZATION_CACHE='0'), raw=True)
    _, _, cached = prove(source, cert, env=cache_env, raw=True)
    assert '12/12 theory conflicts' in cached, cached
    assert int(re.search(r'LIA normalization cache: (\d+) hits', cached)[1]) >= 11, cached
    assert int(re.search(r'LIA checking: (\d+)', cached)[1]) < int(re.search(r'LIA checking: (\d+)', uncached)[1])
    assert exported(cached) < exported(uncached), (cached, uncached)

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

    def chain_case(label, atoms, declarations, weights=None, proof_body=None, expected=True):
        weights = weights or [1]*len(atoms)
        premises = ' '.join(f'(a{i} {atom})' for i, atom in enumerate(atoms))
        refs = ' '.join(f'(a{i} {weight})' for i, weight in enumerate(weights))
        witness = (f'(conflict-lia (premises {premises}) (proof {proof_body}))'
                   if proof_body else conflict(premises, refs))
        source, cert = fixture(label, declarations,
            ' '.join(f'(assert {atom})' for atom in atoms), witness)
        _, _, report = prove(source, cert, theory=saved)
        assert ('LIA chains:' in report) == expected, report
        return source, cert, report

    # A long zero-offset run exercises the variable-arity schema, independently
    # of the short lengths used by wisa5. Compare the same checked certificate.
    n = 64
    declarations = ' '.join(f'(declare-const x{i} Int)' for i in range(n))
    source, cert, report = chain_case('bulk-transitivity',
        [f'(<= x{i} x{i+1})' for i in range(n-1)]+[f'(<= x{n-1} 0)', '(<= 1 x0)'], declarations)
    _, _, original = prove(source, cert, theory=saved, env=dict(os.environ, MICROMATH_LIA_CHAINS='0'))
    arithmetic = lambda r: int(re.search(r'LIA checking: (\d+)', r)[1])
    # Raw application normalization can now beat the bulk schema in executed
    # steps. The bulk schema still produces the smaller compact certificate.
    assert exported(report) < exported(original), (report, original)
    print(f'LIA 64-edge transitivity: {arithmetic(original)} -> {arithmetic(report)} arithmetic steps')
    declarations = '(declare-const x Int)(declare-const y Int)(declare-const z Int)'
    # Both signed offsets and general offsets; strict/negated comparisons are
    # first converted to integer difference bounds by proved equalities.
    chain_case('shifted-transitivity', ['(<= x (+ y 3))', '(<= y (- z 1))',
        '(<= z 2)', '(<= 5 x)'], declarations)
    chain_case('strict-transitivity', ['(< x y)', '(not (<= z y))',
        '(<= z 2)', '(<= 1 x)'], declarations)
    chain_case('weighted-transitivity', ['(<= x y)', '(<= y 0)', '(<= 1 x)'],
        declarations, [4,4,4])
    chain_case('different-weights', ['(<= x y)', '(<= y 0)', '(<= y 0)', '(<= 1 x)', '(<= 1 x)'],
        declarations, [2,1,1,1,1], expected=False)
    # A cycle and a branch remain with the general normalizer.
    chain_case('cyclic-bounds', ['(< x y)', '(<= y x)'], declarations, expected=False)
    chain_case('branched-bounds', ['(<= x y)', '(<= x z)', '(<= y 0)',
        '(<= z 0)', '(<= 1 x)'], declarations, [1,1,1,1,2])
    chain_case('symbolic-chain-end', ['(<= 3 x)', '(<= x (+ y 3))', '(<= y (- z 1))',
        '(<= z u)', '(<= z v)', '(<= u 0)', '(<= v 0)', '(<= 0 z)'],
        declarations+'(declare-const u Int)(declare-const v Int)')
    # A previously rounded cut may itself be a difference-bound edge.
    chain_case('cut-transitivity', ['(<= (* 2 x) (* 2 y))', '(<= y z)',
        '(<= z 0)', '(<= 1 x)'], declarations, proof_body=
        '(cut edge 2 (a0 1)) (cut bad 1 (edge 1) (a1 1) (a2 1) (a3 1)) (contradiction bad)')

    # Every disjunct needs a different arithmetic certificate. Collection
    # after an earlier conflict must preserve later witnesses that have not
    # yet appeared in any theorem, as well as the source/gate clause terms.
    branches, witnesses = [], []
    for i in range(8):
        divisor, weight = 17+2*i, 5+2*i
        a, b = f'(<= (* {divisor} x{i}) {divisor-1})', f'(<= 1 x{i})'
        branches.append(f'(and {a} {b})')
        witnesses.append(f'(conflict-lia (premises (a {a}) (b {b})) '
                         f'(proof (cut rounded {divisor*weight} (a {weight})) '
                         '(cut bad 1 (rounded 1) (b 1)) (contradiction bad)))')
    source, cert = fixture('collection-witnesses',
        ' '.join(f'(declare-const x{i} Int)' for i in range(8)),
        '(assert (or '+' '.join(branches)+'))', ' '.join(witnesses))
    _, _, report = prove(source, cert)
    assert '8/8 theory conflicts' in report, report

    # A coarse lower divisor proves the same floor without evaluating the
    # full threshold product. Near the upper boundary it must fall back.
    for label,bits,tight,shortcut in [('small-floor',1024,False,False),
                                      ('coarse-floor',4096,False,True),
                                      ('tight-floor',4096,True,False)]:
        divisor=2**bits+2**(bits-4)-1
        bound=5*divisor-1 if tight else 4*divisor+1
        source,cert=fixture(label,'(declare-const x Int)',
            f'(assert (<= (* {divisor} x) {bound}))(assert (<= 5 x))',
            f'(conflict-lia (premises (a (<= (* {divisor} x) {bound})) (b (<= 5 x))) '
            f'(proof (cut rounded {divisor} (a 1)) (cut bad 1 (rounded 1) (b 1)) (contradiction bad)))')
        _,_,exact=prove(source,cert,env=dict(os.environ,MICROMATH_LIA_ROUNDING='0'))
        _,_,bounded=prove(source,cert,env=dict(os.environ,MICROMATH_LIA_ROUNDING='auto'))
        arithmetic=lambda report:int(re.search(r'LIA checking: (\d+)',report)[1])
        assert arithmetic(bounded)<arithmetic(exact) if shortcut else arithmetic(bounded)==arithmetic(exact)
        print(f'LIA {label}: {arithmetic(exact)} -> {arithmetic(bounded)} arithmetic steps')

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
