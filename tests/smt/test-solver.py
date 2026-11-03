"""Exercise the standalone solver pipeline and independently replay its LRAT."""
from pathlib import Path
import shutil
import subprocess
import tempfile


def run(*args, code=0, data=None):
    p = subprocess.run(list(map(str, args)), input=data, capture_output=True)
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    return p


def replay(cnf, lrat):
    clauses, literals = {}, []
    variables = count = None
    for line in cnf.read_text().splitlines():
        if line.startswith('c'):
            continue
        if line.startswith('p'):
            _, _, variables, count = line.split()
            variables, count = int(variables), int(count)
            continue
        for item in map(int, line.split()):
            if item:
                assert abs(item) <= variables
                literals.append(item)
            else:
                clauses[len(clauses)+1] = literals
                literals = []
    assert not literals and len(clauses) == count
    contradiction = [] in clauses.values()
    last = count
    for line in lrat.read_text().splitlines():
        words = line.split()
        if not words:
            continue
        if words[1] == 'd':
            assert words[-1] == '0'
            for item in words[2:-1]:
                clauses.pop(int(item), None)
            continue
        values = list(map(int, words))
        identifier = values[0]
        split = values.index(0, 1)
        clause, hints = values[1:split], values[split+1:-1]
        assert identifier > last and values[-1] == 0 and all(h > 0 for h in hints)
        assert all(0 < abs(lit) <= variables for lit in clause)
        assignments, conflict = {}, False
        for lit in clause:
            truth = lit < 0  # negate the candidate clause
            if abs(lit) in assignments and assignments[abs(lit)] != truth:
                conflict = True
            assignments[abs(lit)] = truth
        for hint in hints:
            assert hint in clauses
            if conflict:
                break
            open_literals = set()
            for lit in clauses[hint]:
                if abs(lit) not in assignments:
                    open_literals.add(lit)
                else:
                    assert assignments[abs(lit)] != (lit > 0), 'satisfied LRAT hint'
            assert len(open_literals) <= 1, 'non-unit LRAT hint'
            if not open_literals:
                conflict = True
            else:
                lit = open_literals.pop()
                assignments[abs(lit)] = lit > 0
        assert conflict, 'RUP chain did not conflict'
        clauses[identifier] = clause
        contradiction |= not clause
        last = identifier
    assert contradiction, 'LRAT did not establish the empty clause'


def problem(cnf, conflicts=''):
    return ('(primo-conflicts (version 1) (logic QF_UF) '
            '(signature (declare-sort U 0) (declare-const a U) (declare-const b U) '
            '(declare-fun f (U) U)) (cnf ' + cnf + ') ' + conflicts + ')')


with tempfile.TemporaryDirectory(prefix='primo-solver-') as directory:
    root = Path(directory)
    source, cnf, lrat = root/'input.primo', root/'problem.cnf', root/'proof.lrat'
    source.write_bytes(Path('smt/example.primo').read_bytes())
    for program in ('./smt/check-conflicts', './smt/prove-cnf'):
        assert b'usage:' in run(program, '--help').stdout
    missing = run('./smt/prove-cnf', root/'missing.primo', cnf, lrat, code=1)
    assert b'missing.primo' in missing.stderr and b'No such file' in missing.stderr
    bad_solver = run('./smt/prove-cnf', source, cnf, lrat, '--cadical', root/'missing-solver', code=1)
    assert b'missing-solver' in bad_solver.stderr and not lrat.exists()
    assert not list(root.glob('.primo-*'))
    for outputs in ((source, lrat), (cnf, source), (cnf, cnf)):
        assert b'distinct' in run('./smt/prove-cnf', source, *outputs, code=1).stderr
    assert b'file paths' in run('./smt/prove-cnf', source, '-', lrat, code=1).stderr

    # Invalid conflicts cannot be turned into Boolean axioms, and neither
    # output may be overwritten before conflict verification succeeds.
    source.write_text(problem('(clause false)', '(conflicts (conflict (= a b)))'))
    cnf.write_text('preserved cnf'); lrat.write_text('preserved proof')
    bad = run('./smt/prove-cnf', source, cnf, lrat, code=1)
    assert b'conflict 1 is consistent' in bad.stderr
    assert cnf.read_text() == 'preserved cnf' and lrat.read_text() == 'preserved proof'
    assert run('./smt/check-conflicts', '-', data=source.read_bytes(), code=1).stderr

    # Solver failure/unknown/SAT must never replace an existing proof. This
    # also tests paths with spaces without invoking any shell interpretation.
    source.write_bytes(Path('smt/example.primo').read_bytes())
    fake = root/'fake solver'
    for script, code, message in (
        ('print("s UNKNOWN"); raise SystemExit(0)', 1, b'did not produce UNSAT'),
        ('print("s UNSATISFIABLE"); raise SystemExit(20)', 1, b'without producing an LRAT'),
        ('print("s SATISFIABLE"); raise SystemExit(10)', 2, b'do not establish UNSAT'),
        ('import sys; print("bad option", file=sys.stderr); raise SystemExit(1)', 1, b'bad option'),
    ):
        fake.write_text('#!/usr/bin/env python3\nimport sys\n'
                        'assert "--no-factor" in sys.argv\n' + script + '\n'); fake.chmod(0o755)
        result = run('./smt/prove-cnf', source, cnf, lrat, '--cadical', fake, code=code)
        assert message in result.stdout + result.stderr
        assert lrat.read_text() == 'preserved proof' and not list(root.glob('.primo-*'))

    # Boolean variables are genuine SAT atoms, distinct from equality atoms.
    # Check the complete mapping even when a real solver is unavailable.
    source.write_bytes(Path('smt/cejtin.primo').read_bytes())
    fake.write_text('#!/usr/bin/env python3\nprint("s SATISFIABLE"); raise SystemExit(10)\n')
    run('./smt/prove-cnf', source, cnf, lrat, '--cadical', fake, code=2)
    assert cnf.read_text() == (
        'p cnf 6 8\n'
        'c atom 1 "primo_cnf_0"\nc atom 2 "(= a x)"\nc atom 3 "(= x c)"\n'
        'c atom 4 "(= a b)"\nc atom 5 "(= (f a) (f b))"\nc atom 6 "(= (f a) (f c))"\n'
        'c clause 1 cnf 1\n-1 2 0\nc clause 2 cnf 2\n-1 3 0\n'
        'c clause 3 cnf 3\n1 -2 -3 0\nc clause 4 cnf 4\n1 4 0\n'
        'c clause 5 cnf 5\n-5 0\nc clause 6 cnf 6\n-6 0\n'
        'c clause 7 conflict 1\n-4 5 0\nc clause 8 conflict 2\n-3 -2 6 0\n')

    def bool_problem(clauses, conflicts=''):
        return problem(clauses, conflicts).replace('(declare-sort U 0)',
            '(declare-sort U 0) (declare-const flag Bool) (declare-fun other () Bool)')

    # Names requiring quoting still denote one atom, and negations cancel.
    quoted = bool_problem('(clause (not (not |odd name|))) (clause (not (|odd name|)))').replace(
        '(declare-const flag Bool)', '(declare-const |odd name| Bool)')
    source.write_text(quoted)
    run('./smt/prove-cnf', source, cnf, lrat, '--cadical', fake, code=2)
    assert cnf.read_text() == ('p cnf 1 2\nc atom 1 "|odd name|"\n'
                               'c clause 1 cnf 1\n1 0\nc clause 2 cnf 2\n-1 0\n')
    # The current conflict language remains object equality only. Reject
    # Boolean premises explicitly instead of misinterpreting their term IDs.
    source.write_text(bool_problem('', '(conflicts (conflict flag (not flag)))'))
    previous = cnf.read_bytes(), lrat.read_bytes()
    assert b'Boolean variables' in run('./smt/check-conflicts', source, code=1).stderr
    assert b'Boolean variables' in run('./smt/prove-cnf', source, cnf, lrat, code=1).stderr
    assert (cnf.read_bytes(), lrat.read_bytes()) == previous

    local = Path('sat/cadical/build/cadical').resolve()
    solver = str(local) if local.is_file() else shutil.which('cadical')
    if solver:
        cases = [
            ('supplied', Path('smt/example.primo').read_text()),
            ('multi-function', Path('smt/branching.primo').read_text()),
            ('cejtin', Path('smt/cejtin.primo').read_text()),
            ('boolean', bool_problem('(clause flag) (clause (not flag))')),
            ('boolean-resolution', bool_problem('(clause flag other) (clause flag (not other)) '
                                                '(clause (not flag) other) (clause (not flag) (not other))')),
            ('quoted-boolean', quoted),
            ('reflexivity', problem('(clause (not (= a a)))', '(conflicts (conflict (not (= a a))))')),
            ('symmetry', problem('(clause (= a b)) (clause (not (= b a)))',
                                 '(conflicts (conflict (= a b) (not (= b a))))')),
            ('explicit-false', problem('(clause false)')),
            ('empty-clause', problem('(clause)')),
            ('tautology-and-false', problem('(clause true) (clause false)', '(conflicts (conflict false))')),
            ('propositional', problem('(clause (= a b)) (clause (not (= a b)))')),
            ('branching', problem('(clause (= a b) (= (f a) (f b))) '
                                   '(clause (= a b) (not (= (f a) (f b)))) '
                                   '(clause (not (= a b)) (= (f a) (f b))) '
                                   '(clause (not (= a b)) (not (= (f a) (f b))))')),
        ]
        for name, text in cases:
            source.write_text(text)
            result = run('./smt/prove-cnf', source, cnf, lrat, '--cadical', solver)
            assert result.stdout.startswith(b'UNSAT:'), (name, result.stdout)
            replay(cnf, lrat)
            assert not list(root.glob('.primo-*'))
        source.write_bytes(Path('smt/example.primo').read_bytes())
        run('./smt/prove-cnf', '-', cnf, lrat, '--cadical', solver, data=source.read_bytes())
        assert cnf.read_text() == ('p cnf 2 3\n'
                                   'c atom 1 "(= a b)"\nc atom 2 "(= (f a) (f b))"\n'
                                   'c clause 1 cnf 1\n1 0\nc clause 2 cnf 2\n-2 0\n'
                                   'c clause 3 conflict 1\n-1 2 0\n')
        replay(cnf, lrat)
        for text in (problem(''), problem('(clause true)'),
                     problem('(clause (= a b)) (clause (not (= (f a) (f b))))'),
                     bool_problem('(clause flag)'), bool_problem('(clause (not flag))'),
                     bool_problem('(clause flag (not flag)) (clause true)')):
            source.write_text(text)
            previous = lrat.read_bytes()
            result = run('./smt/prove-cnf', source, cnf, lrat, '--cadical', solver, code=2)
            assert b'does not establish satisfiability' in result.stdout
            assert lrat.read_bytes() == previous
        print(f'Standalone solver: {len(cases)+1} CaDiCaL LRAT proofs independently replayed; incomplete conflicts and SAT handled.')
    else:
        print('CaDiCaL is absent; standalone solver error paths passed, real LRAT generation skipped.')
