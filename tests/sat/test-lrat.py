"""RUP translation fixtures checked by the independent, unchanged kernel checker."""
from pathlib import Path
import os
import re
import struct
import subprocess
import tempfile


def run(*args):
    result = subprocess.run(args, capture_output=True)
    assert result.returncode == 0, (args, result.stdout.decode(), result.stderr.decode())
    return result


def instructions(data):
    assert data[:8] == b'MiPROOF\1'
    i = 8
    while data[i]:
        op = data[i]
        i += 1
        args = []
        for _ in range({1: 1, 2: 5, 3: 3, 4: 3, 5: 2, 6: 5, 7: 5}[op]):
            value = shift = 0
            while True:
                byte = data[i]
                i += 1
                value |= (byte & 127) << shift
                if byte < 128:
                    break
                shift += 7
            args.append(value)
        yield op, args
    assert i + 1 == len(data)


with tempfile.TemporaryDirectory(prefix='sat-rup-') as directory:
    root = Path(directory)
    axioms, cnf, dump, lrat, proof = [root / name for name in
                                    ('axioms.dump', 'input.cnf', 'challenge.dump', 'input.lrat', 'solution.proof')]
    run('./build-axioms', '--boolean', str(axioms))
    passed = rejected = 0

    def setup(n, clauses):
        cnf.write_text(f'p cnf {n} {len(clauses)}\n' + ''.join(
            ' '.join(map(str, c + [0])) + '\n' for c in clauses))
        run('./sat/build-challenge', str(axioms), str(cnf), str(dump))
        cnf.unlink()  # No CNF needed by the translator.

    def translate(text, raw=False):
        lrat.write_text(text)
        result = run('./sat/prove-lrat', str(dump), str(lrat), str(proof),
                     *(['--raw'] if raw else []))
        assert run('./check-solution', str(dump), str(proof)).stdout == b'challenge proven\n'
        return result.stderr.decode(), proof.read_bytes()

    def check(n, clauses, text):
        global passed
        setup(n, clauses)
        compact, data = translate(text)
        raw, trace = translate(text, True)
        assert int(re.search(r'exported (\d+)', compact)[1]) <= int(re.search(r'exported (\d+)', raw)[1])
        joins, calls = map(int, re.search(r'Fused OR nodes (\d+): (\d+) calls', raw).groups())
        assert calls <= 14 * joins, raw
        # Decode the ORIGINAL snapshot, then watch only the concrete RUP
        # phase for forbidden Boolean-predicate transport and
        # syntactic double negation. The shared preparation is separate.
        snapshot = dump.read_bytes()
        _, count = struct.unpack_from('<2Q', snapshot, 8)
        defs = {s: (f, a, b) for s, f, a, b in
                (struct.unpack_from('<4Q', snapshot, 24 + 32 * i) for i in range(count))}
        offset = 16 + 32 * count + 8
        roles = struct.unpack_from("<3Q", snapshot, offset)
        offset += 32
        names = {name: s for name, s in zip(("true", "false", "challenge"), roles) if s}
        nn, = struct.unpack_from('<Q', snapshot, offset)
        offset += 8
        for _ in range(nn):
            s, length = struct.unpack_from('<2Q', snapshot, offset)
            offset += 16
            names[snapshot[offset:offset + length].decode()] = s
            offset += length
        phases = re.search(r'Preparation (\d+), initial clause proofs (\d+), initial clause import/global facts (\d+)', raw)
        start = sum(map(int, phases.groups()))
        for i, (op, args) in enumerate(instructions(trace), 1):
            if op != 2:
                continue
            s, f, a, b, _ = args
            # These syntax constraints describe the signed backend. Filters
            # prepare local complement schemas during lazy orientation setup.
            if i > start and os.environ.get("MICROMATH_SAT_FILTERS") == "0":
                assert f != names.get('eq'), (i, args)
                if f == names['not']:
                    assert a != names['not'] and not (a in defs and defs[a][0] == names['not']), (i, args, defs.get(a))
            defs[s] = (f, a, b)
        passed += 1
        return compact, len(data)

    xor = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
    xor_proof = '5 2 0 1 2 0\n6 -2 0 3 4 0\n7 0 5 6 0\n'
    # A global contradiction may precede further needed learned clauses.
    # Both unit polarities and a nonunit still need ordinary kernel proofs.
    check(3, [[1], [-1]], '3 -2 0 0\n4 2 3 0 3 0\n5 0 4 0\n')
    # Two dead nonunit additions form their own dependency chain. Hint lists
    # cross lines/comments to exercise the byte offsets in the reverse pass.
    trim_clauses=xor + [[3,4,5], [3,4,-5]]
    trim_prefix='7 3 4 0\nc wrapped hints\n5\n6 0\n8 3 4 6 0 7 0\n8 d 7 8 0\n'
    trim_suffix='9 2 0 1 2 0\n10 -2 0 3 4 0\n11 0 9 10 0\n'
    log,_=check(6,trim_clauses,trim_prefix+trim_suffix)
    assert 'RUP additions 3, unused additions skipped 2,' in log,log
    for raw in (False,True):
        _,trimmed=translate(trim_prefix+trim_suffix,raw)
        _,minimal=translate(trim_suffix,raw)
        assert trimmed==minimal, 'dead additions generate no terms or proof steps'
    # Nonseekable input uses the one-pass fallback and proves the same goal.
    fifo=root/'pipe.lrat'; os.mkfifo(fifo)
    for raw in (False,True):
        p=subprocess.Popen(['./sat/prove-lrat',str(dump),str(fifo),str(proof),
                            *(['--raw'] if raw else [])],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        with fifo.open('w') as f: f.write(trim_prefix+trim_suffix)
        stdout,stderr=p.communicate(timeout=20)
        assert p.returncode==0,(stdout,stderr)
        assert b'RUP additions 5, unused additions skipped 0,' in stderr
        assert run('./check-solution',str(dump),str(proof)).stdout==b'challenge proven\n'
    # Discarded additions still have their syntax and references checked.
    for bad in ('7 3 4 0 999 0\n', '7 3 4 0 7 0\n', '7 3 4 0 -5 0\n',
                '7 7 0 5 6 0\n', '7 d 5 0\n8 3 4 0 5 6 0\n'):
        lrat.write_text(bad+trim_suffix)
        p=subprocess.run(['./sat/prove-lrat',str(dump),str(lrat),str(proof)],capture_output=True)
        assert p.returncode and p.stderr,bad
        rejected+=1
    # Global learned units remain available implicitly, including after their
    # clause is deleted. No explicit empty clause retains the old behavior.
    check(1,[[1,1],[-1,-1]],'3 1 0 1 0\n3 d 3 0\n4 0 2 0\n')
    check(2,xor,'5 2 0 1 2 0\n6 -2 0 3 4 0\n')
    # Learn a genuinely new binary clause by resolving two ternary clauses.
    # Both literal assumptions are needed before either hint becomes unit.
    log, size = check(3, [[1, 2, 3], [1, 2, -3], [-1, 2], [1, -2], [-1, -2]],
                      '6 1 2 0 1 2 0\n7 2 0 6 3 0\n8 -2 0 4 5 0\n9 0 7 8 0\n')
    print(f'Learned binary: {size} bytes; {log.splitlines()[-1]}')
    # The same learned clause, using binary hints under its two assumptions.
    check(3, [[1, 3], [2, -3], [-1, 2], [1, -2], [-1, -2]],
          '6 1 2 0 1 2 0\n7 2 0 6 3 0\n8 -2 0 4 5 0\n9 0 7 8 0\n')
    # Deeper assumption trees: first learn a wide clause, then its prefixes,
    # using (x1 | !xi) to eliminate each last literal. Finish with !x1.
    for width in (4, 16):
        clause = list(range(1, width + 1))
        clauses = [clause + [width + 1], clause + [-width - 1]]
        clauses += [[1, -i] for i in range(2, width + 1)]
        clauses += [[-1, width + 2], [-1, -width - 2]]
        ident = len(clauses) + 1
        text = f'{ident} ' + ' '.join(map(str, clause)) + ' 0 1 2 0\n'
        for last in range(width, 1, -1):
            text += f'{ident+1} ' + ' '.join(map(str, range(1, last))) + f' 0 {ident} {last+1} 0\n'
            ident += 1
        text += f'{ident+1} -1 0 {width+2} {width+3} 0\n'
        text += f'{ident+2} 0 {ident} {ident+1} 0\n'
        log, size = check(width + 2, clauses, text)
        print(f'Learned width {width}: {size} bytes; {log.splitlines()[-1]}')
    check(2, xor, xor_proof)
    # Re-derive an already globally known unit, before any global
    # contradiction exists. Its negation is both the weakened literal and
    # the new RUP assumption; do not simplify that assumption mask to False.
    for lit in (1, -1):
        check(3, [[lit], [2, 3], [-2, 3], [2, -3], [-2, -3]],
              f'6 {lit} 0 1 0\n7 3 0 2 3 0\n8 -3 0 4 5 0\n9 0 7 8 0\n')
    # Binary terminal conflicts and duplicate units use their specialized paths.
    for positive in (True, False):
        lit = 1 if positive else -1
        check(1, [[lit, lit], [-lit, -lit]], f'3 {lit} 0 1 0\n4 0 2 0\n')
    check(2, [[1], [2], [-1, -2]], '4 0 3 0\n')
    check(2, [[1, 1, 2], [-1, -1, 2], [1, -2], [-1, -2]], xor_proof)
    check(2, xor, '5 1 -1 0 0\n6 2 0 1 2 0\n7 -2 0 3 4 0\n8 0 6 7 0\n')
    check(2, xor, '5 1 -1 2 -2 1 -1 2 -2 0 0\n6 2 0 1 2 0\n7 -2 0 3 4 0\n8 0 6 7 0\n')
    check(2, xor, '5 -1 -2 0 4 0\n6 2 0 1 2 0\n7 -2 0 3 5 0\n8 0 6 7 0\n')
    check(2, xor, '5 2 2 0 1 2 0\n6 -2 0 3 4 0\n7 0 5 6 0\n')
    check(2, xor, '5 2 0 1 2 0\n5 d 1 2 0\n1000000000 -2 0 3 4 0\n1000000001 0 5 1000000000 0\n')
    check(0, [[]], '')
    check(1, [[1], [-1]], '3 0 1 2 0\n')
    check(4, [[1, 2], [-1, 3], [-2, 3], [-3], [4, -4]], Path('sat/examples/unsat5.lrat').read_text())
    for n in (8, 32, 128):
        chain = [[1, 2]] + [[-i, i + 1] for i in range(2, n)] + [[-n, 1]]
        clauses = chain + [[-x for x in c] for c in chain]
        text = f'{2*n+1} 1 0 ' + ' '.join(map(str, range(1, n + 1))) + ' 0\n'
        text += f'{2*n+2} -1 0 ' + ' '.join(map(str, range(n + 1, 2*n + 1))) + ' 0\n'
        text += f'{2*n+3} 0 {2*n+1} {2*n+2} 0\n'
        log, size = check(n, clauses, text)
        print(f'Chain {n}: {size} bytes; {log.splitlines()[-1]}')
    for n in (16, 64, 256):
        clauses = [list(range(1, n + 1))] + [[-i] for i in range(1, n + 1)]
        text = f'{n+2} 1 0 1 0\n{n+3} 0 {n+2} 2 0\n'
        log, size = check(n, clauses, text)
        print(f'Wide {n}: {size} bytes; {log.splitlines()[-1]}')

    # A wide clause actually infers a fresh unit. Walk both sides of odd and
    # even OR trees, with positive/negative targets and repeated false leaves.
    for width in (3, 4, 9, 32):
        for position in (0, width//2, width-1):
            for sign in (1, -1):
                unit=sign*(position+1)
                wide=list(range(1,width+1)); wide[position]=unit
                clauses=[wide]+[[-i] for i in range(1,width+1) if i!=abs(unit)]
                clauses += [[-unit,width+1],[-width-1]]
                log,_=check(width+1,clauses,
                      f'{width+3} {width+1} 0 1 {width+1} 0\n'
                      f'{width+4} 0 {width+3} {width+2} 0\n')
                assert 'unit hints 1,' in log, log
    # Repeated inferred literals may lie in both branches: neither sibling
    # is false under M, so the general path must remain available.
    for wide in ([1,2,3,1], [1,2,1,3,1], [1,2,2,3,3]):
        log,_=check(4,[wide,[-2],[-3],[-1,4],[-4]],
                    '6 4 0 1 4 0\n7 0 6 5 0\n')
        assert 'unit hints 1,' in log, log

    setup(2, xor)
    for text in (
        '5 2 0 0\n',                     # Missing conflict.
        '5 0 1 0\n',                     # Nonunit hint.
        '5 2 0 999 0\n',                 # Unknown hint.
        '5 2 0 5 0\n',                   # Self reference.
        '5 2 0 -1 0\n',                  # RAT.
        '4 2 0 1 2 0\n',                 # Reused addition ID.
        '5 d 1 0\n6 2 0 1 2 0\n',       # Deleted hint.
        '5 d 999 0\n',                   # Invalid deletion.
        '5 3 0 1 2 0\n',                 # Variable bound.
        '5 2 0 1 2',                      # Missing terminator.
        '9223372036854775808 2 0 1 2 0\n',
        '5 2 0 1 2 0\n',                 # No empty clause/contradiction.
    ):
        lrat.write_text(text)
        result = subprocess.run(['./sat/prove-lrat', str(dump), str(lrat), str(proof)], capture_output=True)
        assert result.returncode and result.stderr, text
        if text == '5 3 0 1 2 0\n':
            assert b'fresh SAT variables' in result.stderr and b'--no-factor' in result.stderr
        rejected += 1
    setup(0, [])
    lrat.write_text('1 0 0\n')
    result = subprocess.run(['./sat/prove-lrat', str(dump), str(lrat), str(proof)], capture_output=True)
    assert result.returncode
    rejected += 1

print(f'Passed {passed} RUP fixtures in raw and compact modes; rejected {rejected} invalid inputs.')
