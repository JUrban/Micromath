"""Check original SMT challenges using one CC + LRAT kernel certificate."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from workloads import problem


def run(*args, code=0, data=None):
    p = subprocess.run(list(map(str, args)), input=data, capture_output=True)
    assert p.returncode == code, (args, p.stdout, p.stderr)
    return p


sig = '(declare-const a U) (declare-const b U) (declare-fun f (U) U)'
cases = [
    ('example', Path('smt/example.primo').read_text()),
    ('branching', Path('smt/branching.primo').read_text()),
    ('cejtin', Path('smt/cejtin.primo').read_text()),
    ('cycle', problem(sig, ['(= a (f a)) (not (= (f (f (f a))) a))'],
                      '(clause (= a (f a))) (clause (not (= (f (f (f a))) a)))')),
    ('reflexivity', problem(sig, ['(not (= a a))'], '(clause (not (= a a)))')),
    ('empty', problem('', [], '(clause)')),
    ('false', problem('', [], '(clause false)')),
    ('many-false', problem('', [], '(clause false false false)')),
    ('constants', problem(sig, ['false', '(= a b) (not (= (f a) (f b)))'],
                         '(clause true (= a b)) (clause false (= a b) false) '
                         '(clause (not (= (f a) (f b))) false)')),
    ('quoted-boolean', problem('(declare-const |odd name| Bool) (declare-const clover U)', [],
                              '(clause |odd name|) (clause (not |odd name|))')),
    ('tautology', problem(sig, ['true (= a b) (not (= (f a) (f b)))'],
                         '(clause (= a b) (not (= a b))) (clause (= a b)) '
                         '(clause (not (= (f a) (f b))))')),
]
# A wider global clause exercises balanced OR collapse and tuple congruence.
n = 17
signature = ' '.join(f'(declare-const a{i} U) (declare-const b{i} U)' for i in range(n))
signature += ' (declare-fun h (' + ' '.join(['U']*n) + ') U)'
left = '(h ' + ' '.join(f'a{i}' for i in range(n)) + ')'
right = '(h ' + ' '.join(f'b{i}' for i in range(n)) + ')'
assumptions = [f'(= a{i} b{i})' for i in range(n)] + [f'(not (= {left} {right}))']
cases.append(('wide', problem(signature, [' '.join(assumptions)],
                             ' '.join(f'(clause {a})' for a in assumptions))))

local = Path('sat/cadical/build/cadical').resolve()
solver = str(local) if local.is_file() else shutil.which('cadical')
with tempfile.TemporaryDirectory(prefix='micromath-smt-full-') as tmp:
    root = Path(tmp)
    axioms, source, goal, cnf, lrat, proof = [root/name for name in
        ('axioms.umd','input.primo','goal.umd','input.cnf','input.lrat','solution.ump')]
    run('./build-axioms', '--fragment', 'equality', axioms)
    assert b'Usage:' in run('./smt/prove-lrat', '--help').stdout
    tested = 0
    for name, text in cases:
        source.write_text(text)
        run('./smt/build-challenge', axioms, source, goal)
        if solver:
            run('./smt/prove-cnf', source, cnf, lrat, '--cadical', solver)
        elif name == 'example':
            lrat.write_bytes(Path('smt/example.lrat').read_bytes())
        elif name == 'branching':
            lrat.write_bytes(Path('smt/branching.lrat').read_bytes())
        else:
            continue
        for flags in ([], ['--raw']):
            output = run('./smt/prove-lrat', goal, source, lrat, proof, *flags)
            assert run('./check-solution', goal, proof).stdout == b'challenge proven\n'
            tested += 1
            if name in ('branching','cejtin','reflexivity'):
                assert int(re.search(rb'global clause hints (\d+)', output.stderr)[1]) > 0
        # Removing the theory clauses must leave ordinary propositional inputs
        # insufficient; a valid SAT proof cannot smuggle them in as assumptions.
        if name == 'cejtin':
            partial = root/'no-conflicts.primo'
            partial.write_text(text[:text.index('  (conflicts')] + ')')
            run('./smt/prove-lrat', goal, partial, lrat, proof, code=1)

    # Explicit RUP hint uses a global theory clause to infer a unit, then
    # uses an original clause for the final conflict (instead of global units).
    source.write_text(problem(sig, ['(= a b) (not (= (f a) (f b)))'],
        '(clause (= a b) (= a b)) (clause (not (= (f a) (f b))) (not (= (f a) (f b))))'))
    run('./smt/build-challenge', axioms, source, goal)
    lrat.write_text('4 0 1 3 2 0\n')
    result = run('./smt/prove-lrat', goal, source, lrat, proof)
    assert b'unit hints 2' in result.stderr and b'global clause hints 1' in result.stderr
    assert run('./check-solution', goal, proof).stdout == b'challenge proven\n'
    tested += 1
    if shutil.which('zstd'):
        zipped = root/'solution.ump.zst'
        run('./smt/prove-lrat', goal, source, lrat, zipped)
        assert run('./check-solution', goal, zipped).stdout == b'challenge proven\n'
        tested += 1

    for bad in ('', '4 0 1 2 0\n', '4 0 1 -3 2 0\n', '4 0 1 99 2 0\n',
                '4 d 3 0\n5 0 1 3 2 0\n', '4 0 4 0\n'):
        lrat.write_text(bad)
        run('./smt/prove-lrat', goal, source, lrat, proof, code=1)
    # Different source clause bodies or invalid theory conflicts are rejected.
    lrat.write_text('4 0 1 3 2 0\n')
    altered = root/'altered.primo'
    altered.write_text(problem(sig, ['(= a b) (not (= (f a) (f b)))'],
        '(clause (not (= a b)) (not (= a b))) (clause (= (f a) (f b)) (= (f a) (f b)))'))
    run('./smt/prove-lrat', goal, altered, lrat, proof, code=1)
    altered.write_text(problem(sig, ['(= (f a) (f b)) (not (= a b))']))
    assert b'is consistent' in run('./smt/prove-lrat', goal, altered, lrat, proof, code=1).stderr
    assert b'No such file' in run('./smt/prove-lrat', root/'missing.umd', source, lrat, proof, code=1).stderr
    assert b'No such file' in run('./smt/prove-lrat', goal, source, root/'missing.lrat', proof, code=1).stderr
    for target in (goal, source, lrat):
        assert b'differ' in run('./smt/prove-lrat', goal, source, lrat, target, code=1).stderr

    missing_metadata = root/'old.umd'
    missing_metadata.write_bytes(goal.read_bytes().replace(b'smt.declarations', b'smt.xeclarations'))
    assert b'rebuild' in run('./smt/prove-lrat', missing_metadata, source, lrat, proof, code=1).stderr
    bad_metadata = root/'bad-metadata.umd'
    data = bytearray(goal.read_bytes())
    key = data.index(b'smt.declaration.1')
    data[key-16:key-8] = bytes([255])*8
    bad_metadata.write_bytes(data)
    assert b'declaration symbol' in run('./smt/prove-lrat', bad_metadata, source, lrat, proof, code=1).stderr
    source.write_bytes(Path('smt/example.primo').read_bytes())
    lrat.write_bytes(Path('smt/example.lrat').read_bytes())
    run('./build-axioms', '--fragment', 'finitary', axioms)
    run('./smt/build-challenge', axioms, source, goal)
    streamed = run('./smt/prove-lrat', goal, source, lrat, '-')
    proof.write_bytes(streamed.stdout)
    assert run('./check-solution', goal, proof).stdout == b'challenge proven\n'
    tested += 1
print(f'Full SMT proof: {tested} original-challenge certificates replayed; global hints, constants, cycles and invalid inputs checked.')
