"""Check original SMT challenges using one CC + LRAT kernel certificate."""
from pathlib import Path
import re
import os
import shutil
import subprocess
import tempfile
from workloads import problem


def run(*args, code=0, data=None):
    p = subprocess.run(list(map(str, args)), input=data, capture_output=True)
    assert p.returncode == code, (args, p.stdout, p.stderr)
    return p


def report(output):
    # Successful runs have just the ordered, non-overlapping work categories
    # and the proof-size summary. Lazy library work must not be counted twice.
    lines = output.stderr.splitlines()
    assert len(lines) == 4, lines
    library = re.fullmatch(rb'Library preparation: (\d+) kernel steps', lines[0])
    cc = re.fullmatch(rb'CC checking: (\d+) kernel steps \((\d+) conflicts\)', lines[1])
    sat = re.fullmatch(rb'SAT checking: (\d+) kernel steps \((\d+) RUP clause additions, (\d+) unit hints, (\d+) contradiction hints, (\d+) unused additions skipped\)', lines[2])
    proof = re.fullmatch(rb'Proof: (\d+) exported steps / (\d+) executed kernel steps', lines[3])
    assert library and cc and sat and proof, lines
    counts = tuple(map(int, (library[1], cc[1], sat[1])))
    assert sum(counts) == int(proof[2]) and int(proof[1]) <= int(proof[2])
    return counts, int(cc[2]), int(sat[2]) + int(sat[5])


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
            counts, conflicts, additions = report(output)
            if name in ('empty', 'false', 'many-false'):
                assert b'0 unit hints, 0 contradiction hints,' in output.stderr
            assert conflicts == len(re.findall(r'\(conflict(?=\s|\))', text))
            assert additions == sum(bool(line.split()) and line.split()[1] != 'd'
                                    for line in lrat.read_text().splitlines())
        # Removing the theory clauses must leave ordinary propositional inputs
        # insufficient; a valid SAT proof cannot smuggle them in as assumptions.
        if name == 'cejtin':
            partial = root/'no-conflicts.primo'
            partial.write_text(text[:text.index('  (conflicts')] + ')')
            run('./smt/prove-lrat', goal, partial, lrat, proof, code=1)

    # Fixed cejtin trace: guard against rebuilding already available global
    # units or hiding per-instance savings in extra library preparation.
    source.write_text(Path('smt/cejtin.primo').read_text())
    run('./smt/build-challenge', axioms, source, goal)
    lrat.write_text('9 -4 0 5 7 0\n9 d 7 0\n10 1 0 9 4 0\n'
                    '11 2 0 10 1 0\n12 3 0 10 2 0\n13 0 12 11 6 8 0\n')
    for flags in ([], ['--raw']):
        result = run('./smt/prove-lrat', goal, source, lrat, proof, *flags)
        costs, conflicts, additions = report(result)
        assert conflicts == 2 and additions == 5
        # Signed templates prepare every polarity once. Importing alternate
        # clause bodies adds a small fixed cost on this tiny problem.
        if os.environ.get("MICROMATH_SAT_FILTERS") == "0":
            assert all(cost <= limit for cost, limit in zip(costs, (9551, 288, 240))), costs
        if os.environ.get('MICROMATH_SAT_FILTERS') == '0':
            assert b'4 unit hints, 1 contradiction hints,' in result.stderr
        assert run('./check-solution', goal, proof).stdout == b'challenge proven\n'
        tested += 1
    # Even once the contradiction is known, every later hint ID is checked.
    valid = lrat.read_text()
    # Direct binary learning must also validate later hints on that same line.
    for trailing in ('999', '-7', '9'):
        lrat.write_text(valid.replace('9 -4 0 5 7 0', f'9 -4 0 5 7 {trailing} 0', 1))
        run('./smt/prove-lrat', goal, source, lrat, proof, code=1)
    for extra in ('14 1 0 999 0\n', '14 0 -1 0\n', '14 1 0 14 0\n'):
        lrat.write_text(valid + extra)
        run('./smt/prove-lrat', goal, source, lrat, proof, code=1)

    # Explicit RUP hint uses a global theory clause to infer a unit, then
    # uses an original clause for the final conflict (instead of global units).
    source.write_text(problem(sig, ['(= a b) (not (= (f a) (f b)))'],
        '(clause (= a b) (= a b)) (clause (not (= (f a) (f b))) (not (= (f a) (f b))))'))
    run('./smt/build-challenge', axioms, source, goal)
    lrat.write_text('4 0 1 3 2 0\n')
    result = run('./smt/prove-lrat', goal, source, lrat, proof)
    assert report(result)[1:] == (1, 1)
    assert b'2 unit hints, 1 contradiction hints,' in result.stderr
    assert run('./check-solution', goal, proof).stdout == b'challenge proven\n'
    tested += 1
    if shutil.which('zstd'):
        zipped = root/'solution.ump.zst'
        for flags in ([], ['--zstd-level', '1'], ['--zstd-level', '1', '--raw']):
            run('./smt/prove-lrat', goal, source, lrat, zipped, *flags)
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
    # Adding repeated conflicts and another source function must not charge
    # source-specific function lemmas to the problem-independent library.
    signature = sig + ' (declare-fun g (U) U)'
    f_conflict = '(= a b) (not (= (f a) (f b)))'
    g_conflict = '(= a b) (not (= (g a) (g b)))'
    comparisons = []
    for conflicts in ([f_conflict], [f_conflict, f_conflict, g_conflict]):
        source.write_text(problem(signature, conflicts,
            '(clause (= a b)) (clause (not (= (f a) (f b))))'))
        run('./smt/build-challenge', axioms, source, goal)
        lrat.write_text(f'{3+len(conflicts)} 0 1 2 3 0\n')
        result = run('./smt/prove-lrat', goal, source, lrat, proof)
        counts, checked, additions = report(result)
        assert checked == len(conflicts) and additions == 1
        comparisons.append(counts)
        assert run('./check-solution', goal, proof).stdout == b'challenge proven\n'
        tested += 1
    # The experimental filter backend builds additional small Boolean schemas
    # lazily; their cache-miss mix can differ with the imported clause shapes.
    if os.environ.get('MICROMATH_SAT_FILTERS') == '0':
        assert comparisons[0][0] == comparisons[1][0], comparisons
    assert comparisons[1][1] > comparisons[0][1], comparisons

    # Descend through a globally true ternary theory clause, converting to
    # masked absorption when its selected child is itself an OR. Place the
    # inferred equality at every leaf of the unbalanced three-leaf tree.
    signature='(declare-const a U) (declare-const b U) (declare-const c U) (declare-const p Bool)'
    literals=['(= a b)','(= b c)','(not (= a c))']
    for order in ((0,1,2),(0,2,1),(2,0,1)):
        source.write_text(problem(signature,[' '.join(literals[i] for i in order)],
            '(clause (= a b)) (clause (= b c)) '
            '(clause (not (= a c)) p) (clause (not p))'))
        run('./smt/build-challenge',axioms,source,goal)
        lrat.write_text('6 4 0 5 3 0\n7 0 6 4 0\n')
        for flags in ([],['--raw']):
            result=run('./smt/prove-lrat',goal,source,lrat,proof,*flags)
            assert report(result)[1:] == (1,2)
            assert b'1 unit hints, 1 contradiction hints,' in result.stderr
            assert run('./check-solution',goal,proof).stdout == b'challenge proven\n'
            tested+=1

    source.write_bytes(Path('smt/example.primo').read_bytes())
    lrat.write_bytes(Path('smt/example.lrat').read_bytes())
    run('./build-axioms', '--fragment', 'finitary', axioms)
    run('./smt/build-challenge', axioms, source, goal)
    streamed = run('./smt/prove-lrat', goal, source, lrat, '-')
    proof.write_bytes(streamed.stdout)
    assert run('./check-solution', goal, proof).stdout == b'challenge proven\n'
    tested += 1
print(f'Full SMT proof: {tested} original-challenge certificates replayed; global hints, constants, cycles and invalid inputs checked.')
