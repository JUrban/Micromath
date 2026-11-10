"""Complete QF_LRA proofs, independent replay, theory reuse and bad witnesses."""
from pathlib import Path
from snapshot import Snapshot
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

def run(*args, ok=True, environment=None):
    p = subprocess.run([str(a) for a in args], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                       env={**os.environ, **(environment or {})})
    assert (p.returncode == 0) == ok, (args, p.returncode, p.stdout, p.stderr)
    return p.stdout + p.stderr

with tempfile.TemporaryDirectory(prefix='micromath-lra-') as directory:
    d = Path(directory)
    base = d/'base.umd'
    run('./build-axioms', '--fragment', 'finitary', base)
    serial = 0
    def prove(source, cert, theory=base, save=None, options=(), environment=None):
        global serial
        serial += 1
        challenge = d/f'challenge-{serial}.umd'
        proof = d/f'solution-{serial}.ump'
        run('./smt/build-lra-challenge', theory, source, challenge)
        args = ['./smt/prove-lra', challenge, cert, proof, '--cadical', solver, *options]
        if save:
            args += ['--save', save]
        report = run(*args, environment=environment)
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

    # A Boolean contradiction leaves unrelated gate clauses and an arithmetic
    # witness unused. Parsing still validates all supplied witnesses.
    source, cert = fixture('unused-inputs',
        '(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const x Real)',
        '(assert p)(assert (not p))(assert (or q (and q r)))',
        '(conflict-lra ((<= x 0) 1) ((<= 1 x) 1))')
    for raw in (False, True):
        _, _, report = prove(source, cert, options=('--raw',) if raw else ())
        assert '2/3 source clauses, 0/3 gate clauses, 0/1 theory conflicts' in report, report
        assert 'LRA checking: 0 kernel steps' in report, report

    source, cert = fixture('zero-weight', '(declare-const x Real) (declare-const y Real)',
        '(assert (<= x 0)) (assert (>= x 1))',
        '(conflict-lra ((<= x 0) 1) ((<= 1 x) 1) ((<= y 10) 0))')
    prove(source, cert, theory=saved)
    source, cert = fixture('overlapping-gates', '(declare-const p Bool) (declare-const q Bool)',
        '(assert (or p (and p q))) (assert (not p))', '')
    prove(source, cert)
    source, cert = fixture('packed-gate-reuse', ''.join(f'(declare-const {n} Bool)' for n in 'pqrs'),
        '(assert (= (or p q r s) (and p q r s))) (assert p) (assert (not q))', '')
    boolean_theory = d/'boolean-theory.umd'
    prove(source, cert, save=boolean_theory)
    prove(source, cert, theory=boolean_theory)
    source, cert = fixture('nested-ite', '(declare-const x Real) (declare-const p Bool)',
        '(assert (<= (+ x (ite (not p) 1 2)) 0)) (assert (>= x 0))',
        '(conflict-lra ((<= (+ x 1) 0) 1) ((<= 0 x) 1))\n'
        '(conflict-lra ((<= (+ x 2) 0) 1) ((<= 0 x) 1))')
    prove(source, cert, theory=saved)
    # The negated compound condition appears only inside a numeric ite.
    # Its SAT definition must survive pruning and signed-literal renumbering.
    source, cert = fixture('ite-condition', '(declare-const p Bool) (declare-const q Bool)',
        '(assert p) (assert (<= (ite (not (or p q)) 0 1) 0))',
        '(conflict-lra ((<= 1 0) 1))')
    prove(source, cert, theory=saved)
    source, cert = fixture('ite-true-condition', '',
        '(assert (<= (ite true 1 0) 0))', '(conflict-lra ((<= 1 0) 1))')
    prove(source, cert, theory=saved)
    # LRAT consumes the source tree directly, including odd widths and
    # explicitly nested chains with a different shape from learned clauses.
    names = [f'b{i}' for i in range(33)]
    source, cert = fixture('wide-clause', ''.join(f'(declare-const {n} Bool)' for n in names),
        '(assert (or ' + ' '.join(names) + '))' + ''.join(f'(assert (not {n}))' for n in names), '')
    wide_saved = d/'wide-theory.umd'
    wide_challenge, _, _ = prove(source, cert, save=wide_saved)
    initial, developed = (Snapshot(p.read_bytes()) for p in (wide_challenge, wide_saved))
    for snapshot in (initial, developed):
        assert all('.input.' in k or '.challenge.' in k for k in snapshot.ids if k.startswith('smt.'))
        assert all('.encoding-format.' in k for k in snapshot.properties if k.startswith('smt.'))
    # No ceil-balanced copy of the floor-balanced source clause is needed,
    # either during construction or in the saved theory.
    inputs = [initial.ids['smt.lra.1.input.' + n] for n in names]
    or_symbol = initial.ids['bool.Or']
    def balanced_clause(values):
        if len(values)==1: return values[0]
        mid=(len(values)+1)//2
        return balanced_clause(values[:mid]), balanced_clause(values[mid:])
    target = balanced_clause(inputs)
    def expand_or(snapshot, symbol):
        h=snapshot.defs.get(symbol)
        if h and h[0]==or_symbol:
            return expand_or(snapshot,h[1]), expand_or(snapshot,h[2])
        return symbol
    for snapshot in (initial, developed):
        assert not any(expand_or(snapshot,s)==target for s in snapshot.defs)
    left, right = names[0], names[-1]
    for name in names[1:]:
        left = f'(or {left} {name})'
    for name in reversed(names[:-1]):
        right = f'(or {name} {right})'
    for direction, tree in (('left', left), ('right', right)):
        source, cert = fixture(f'{direction}-nested-clause',
            ''.join(f'(declare-const {n} Bool)' for n in names),
            f'(assert {tree})'+''.join(f'(assert (not {n}))' for n in names), '')
        for options in ((), ('--raw',)):
            prove(source, cert, options=options)
    # A shared OR remains one SAT atom inside the outer clause. Import must
    # stop at that literal instead of descending into its definition.
    source, cert = fixture('or-defined-atom', ''.join(f'(declare-const {n} Bool)' for n in 'pqr'),
        '(assert (or (or p q) r))(assert (not (or p q)))(assert (not r))', '')
    prove(source, cert)
    source, cert = fixture('negative-divisor', '(declare-const x Real)',
        '(assert (>= (/ x (- 2)) 0)) (assert (>= x 1))',
        '(conflict-lra ((<= 0 (/ x (- 2))) 2) ((<= 1 x) 1))')
    prove(source, cert, theory=saved)

    # This one-premise conflict also exercises a global unit clause.
    source, cert = fixture('strict-unit', '(declare-const x Real)',
        '(assert (< x x))', '(conflict-lra ((< x x) 1))')
    prove(source, cert, theory=saved)

    # Coarse sign proofs, adaptive dyadic refinement, and exact boundary
    # cancellation all produce ordinary independently replayed proofs.
    big = 2**40 + 7
    calculations = {
        'positive-sum': (f'(+ (* {big} (/ 1001 999)) (* {big} (/ 1501 1000)))', '<=', 'structural positivity'),
        'mixed-dyadic': (f'(+ (* {big} (/ 2335 666)) (- (* {big} (/ 1001 1000))) (- (* {big} (/ 1001 1000))))', '<=', 'dyadic precision'),
        'fraction-scale': (f'(+ (* (/ {big} 999) (/ 1501 1000)) (- (/ {big} 1000)))', '<=', 'dyadic precision'),
        'negative-scaled': (f'(+ {big} (* (/ {big} 999) (- (/ 1501 1000))))', '<=', 'dyadic precision'),
        'negative-numerator': (f'(+ (/ (- {big}) 999) (/ {big} 998))', '<=', 'dyadic precision'),
        'fine-dyadic': (f'(- (/ {big+1} {big}) (/ {big} {big+1}))', '<=', 'dyadic precision 64'),
        'exact-boundary': ('(+ (/ 1 3) (/ 1 6) (- (/ 1 2)))', '<', None),
    }
    for name, (expression, relation, method) in calculations.items():
        atom = f'({relation} {expression} 0)'
        source, cert = fixture(name, '', f'(assert {atom})', f'(conflict-lra ({atom} 1))')
        for mode in ('0', '1'):
            interval_saved = d/'interval-theory.umd' if name == 'mixed-dyadic' and mode == '1' else None
            _, _, report = prove(source, cert, theory=saved, options=('--raw',), save=interval_saved,
                environment={'MICROMATH_LRA_DYADIC': mode, 'MICROMATH_LRA_DYADIC_TRACE': '1'})
            if mode == '1' and method:
                assert method in report, (name, report)
            if mode == '0' or not method:
                assert 'Constant sign:' not in report, (name, report)
            if interval_saved:
                _, _, warm = prove(source, cert, theory=interval_saved, options=('--raw',),
                    environment={'MICROMATH_LRA_DYADIC': '1'})
                assert int(re.search(r'/ (\d+) generated steps', warm)[1]) < int(re.search(r'/ (\d+) generated steps', report)[1])

    source, cert = fixture('small-exact-default', '',
        '(assert (<= (+ (/ 1 3) (/ 1 7) (- (/ 1 5))) 0))',
        '(conflict-lra ((<= (+ (/ 1 3) (/ 1 7) (- (/ 1 5))) 0) 1))')
    _, _, report = prove(source, cert, theory=saved,
        environment={'MICROMATH_LRA_DYADIC': 'auto', 'MICROMATH_LRA_DYADIC_TRACE': '1'})
    assert 'Constant sign:' not in report, report

    # Group large weights through their small source cofactors. The third
    # weight is one, so primitive-weight reduction cannot remove their factor.
    k = 329335332003
    grouped_saved = d/'grouped-theory.umd'
    for strict in (False, True):
        a = f'({"<" if strict else "<="} (+ (* 1001 x) y) 0)'
        b = '(<= (* (- 1000) x) 0)'
        c = f'(<= {0 if strict else 1} (* {1000*k} y))'
        source, cert = fixture('factor-group-'+str(strict),
            '(declare-const x Real)(declare-const y Real)(declare-const z Real)',
            f'(assert {a})(assert {b})(assert {c})',
            f'(conflict-lra ({a} {1000*k}) ((<= z 7) 0) ({b} {1001*k}) ({c} 1))')
        reports = {}
        for mode in ('0', '1'):
            _, _, reports[mode] = prove(source, cert, theory=saved, options=('--raw',),
                save=grouped_saved if mode == '1' else None,
                environment={'MICROMATH_LRA_FACTORS': mode, 'MICROMATH_LRA_FACTORS_TRACE': '1'})
        assert 'Factor group' not in reports['0']
        assert f'2 premises, factor {k}' in reports['1'], reports['1']
        exact, grouped = [int(re.search(r'LRA checking: (\d+)', reports[m])[1]) for m in ('0', '1')]
        assert grouped < exact, (strict, exact, grouped)
        print(f'LRA factor groups (strict={strict}): {exact} -> {grouped} arithmetic steps')
        _, _, warm = prove(source, cert, theory=grouped_saved,
            environment={'MICROMATH_LRA_FACTORS': '1'})
        assert int(re.search(r'/ (\d+) generated steps', warm)[1]) < int(re.search(r'/ (\d+) generated steps', reports['1'])[1])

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
