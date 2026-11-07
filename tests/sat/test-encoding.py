"""Check definition-only snapshots, tree shape, and independent CNF semantics."""
import itertools
from pathlib import Path
import random
import struct
import subprocess
import tempfile


def run(*args, data=None):
    return subprocess.run(args, input=data, capture_output=True, check=True)


def snapshot(data):
    last, count = struct.unpack_from('<2Q', data, 8)
    bodies = [struct.unpack_from('<4Q', data, 24 + 32 * i) for i in range(count)]
    offset = 16 + 32 * count
    assert data[:7] == b'MLMETA\0'
    version = data[7]
    assert version == 4
    offset += 8
    roles = struct.unpack_from("<3Q", data, offset)
    offset += 32
    tables = []
    for _ in range(2 + (version >= 2)):
        count, = struct.unpack_from('<Q', data, offset)
        offset += 8
        entries = []
        for _ in range(count):
            symbol, length = struct.unpack_from('<2Q', data, offset)
            offset += 16
            entries.append((symbol, data[offset:offset + length].decode()))
            offset += length
        tables.append(entries)
    if version >= 3:
        count, = struct.unpack_from('<Q', data, offset)
        offset += 8
        tables.append([struct.unpack_from('<QBB', data, offset + 10*i) for i in range(count)])
        offset += 10*count
    for _ in range(2):
        count, = struct.unpack_from('<Q', data, offset)
        offset += 8
        identifiers = []
        for _ in range(count):
            value, length = struct.unpack_from('<QQ', data, offset)
            offset += 16
            identifiers.append((value, data[offset:offset+length]))
            offset += length
        tables.append(identifiers)
    tables[0] = [(roles[i], name) for i, name in enumerate(('true', 'false', 'challenge')[:2]) if roles[i]] + tables[0]
    if roles[2]: tables[0].append((roles[2], ('true', 'false', 'challenge')[2]))
    assert offset == len(data)
    return last, bodies, tables


def pair_tree(values):
    if not values:
        return False
    if len(values) == 1:
        return values[0]
    left = (len(values) + 1) // 2
    return pair_tree(values[:left]), pair_tree(values[left:])


with tempfile.TemporaryDirectory(prefix='sat-encoding-') as directory:
    root = Path(directory)
    axioms, cnf_file, output = root / 'axioms.dump', root / 'input.cnf', root / 'challenge.dump'
    run('./build-axioms', '--boolean', str(axioms))
    original = snapshot(axioms.read_bytes())
    old_last, old_bodies, old_tables = original
    tests = evaluations = 0
    rng = random.Random(20261030)

    def check(n, clauses, source=None, exhaustive=True):
        global tests, evaluations
        if source is None:
            source = f'p cnf {n} {len(clauses)}\n' + ''.join(
                ' '.join(map(str, clause + [0])) + '\n' for clause in clauses)
        cnf_file.write_text(source)
        result = run('./sat/build-challenge', str(axioms), str(cnf_file), str(output))
        assert not result.stdout and not result.stderr
        data = output.read_bytes()
        last, bodies, tables = snapshot(data)
        assert tables[2] == [(n, "sat.variables")]
        assert bodies[:len(old_bodies)] == old_bodies
        assert tables[0][:len(old_tables[0])] == old_tables[0] and tables[1] == old_tables[1]
        added = bodies[len(old_bodies):]
        assert len(added) == last - old_last
        for expected, (s, f, x, y) in enumerate(added, old_last + 1):
            assert s == expected and max(f, x, y) < s
        assert len({s for s, _ in tables[0]}) == len(tables[0])
        names = {name: s for s, name in tables[0]}
        assert len(names) == len(tables[0])
        definitions = {s: (f, x, y) for s, f, x, y in added}
        paths = []

        def variable_paths(count, root_symbol, path=()):
            if not count:
                return
            if count == 1:
                paths.append((root_symbol, path))
                return
            left = (count + 1) // 2
            variable_paths(left, root_symbol, path + (0,))
            variable_paths(count - left, root_symbol, path + (1,))

        variable_paths((n + 1) // 2, 0)
        variable_paths(n // 2, 1)
        variables = []
        for i, (root_symbol, path) in enumerate(paths, 1):
            if not path:
                assert f'x{i}' not in names
                variables.append(root_symbol)
                continue
            s = names[f'x{i}']
            variables.append(s)
            for branch in reversed(path):
                f, x, y = definitions[s]
                assert f == names['p0' if branch == 0 else 'p1'] and x == y
                s = x
            assert s == root_symbol

        negations = {x: s for s, f, x, y in added if f == names['not'] and x == y}
        assert sum(f == names['not'] for _, f, _, _ in added) == (
            len({-lit for clause in clauses for lit in clause if lit < 0}) + 1)

        def tree(s, leaves, op, empty, named=True):
            if len(leaves) < 2:
                if named:
                    value = leaves[0] if leaves else empty
                    assert definitions[s] == (0, value, value)
                else:
                    assert s == leaves[0]
                return
            f, x, y = definitions[s]
            assert f == op
            mid = (len(leaves) + 1) // 2
            tree(x, leaves[:mid], op, empty, False)
            tree(y, leaves[mid:], op, empty, False)

        roots = []
        for i, clause in enumerate(clauses, 1):
            leaves = [variables[lit - 1] if lit > 0 else negations[variables[-lit - 1]]
                      for lit in clause]
            roots.append(names[f'cl{i}'])
            tree(roots[-1], leaves, names['or'], names['false'])
        assert len(set(roots)) == len(roots)
        tree(names['cnf'], roots, names['and'], names['true'])
        assert definitions[names['challenge']] == (names['not'], names['cnf'], names['cnf'])

        # Exact linear node budget: shared projection prefixes, one negation
        # per used negative variable, balanced binary nodes, named aliases.
        expected_nodes = max(0, 2 * n - 4) + len(negations) + sum(
            max(1, len(c) - 1) for c in clauses) + max(1, len(clauses) - 1)
        assert len(added) == expected_nodes

        def evaluate(s, x, y):
            if s == 0: return x
            if s == 1: return y
            if s == names['true']: return True
            if s == names['false']: return False
            if s == names['p0']: return x[0]
            if s == names['p1']: return x[1]
            if s == names['not']: return not x
            if s == names['and']: return x and y
            if s == names['or']: return x or y
            f, a, b = definitions[s]
            return evaluate(f, evaluate(a, x, y), evaluate(b, x, y))

        if exhaustive:
            assignments = itertools.product([False, True], repeat=n) if n <= 8 else (
                [bool(rng.randrange(2)) for _ in range(n)] for _ in range(32))
            for values in assignments:
                x, y = pair_tree(values[:(n + 1) // 2]), pair_tree(values[(n + 1) // 2:])
                wanted = not all(any(values[lit - 1] if lit > 0 else not values[-lit - 1]
                                     for lit in c) for c in clauses)
                assert evaluate(names['challenge'], x, y) == wanted
                evaluations += 1

        # Avoid the diagnostic printer's independent quadratic metadata
        # validation on the large storage test.
        if n < 100:
            for mode in ('infix', 'expanded', 'raw'):
                printed = run('./print-dump', str(output), *{'raw':['--named'], 'expanded':['--named','--terms','expanded'], 'infix':['--named','--terms','expanded','--names','infix']}[mode])
                assert not printed.stderr, printed.stderr
                assert b'challenge = not cnf' in printed.stdout
            assert run('./sat/build-challenge', str(axioms), '-', '-', data=source.encode()).stdout == data
            assert run('./sat/build-challenge', '-', str(cnf_file), '-', data=axioms.read_bytes()).stdout == data
            if n <= 1:
                assert not run('./sat/build-challenge', '-', str(cnf_file), str(output),
                               data=axioms.read_bytes()).stdout
                assert output.read_bytes() == data
                assert run('./sat/build-challenge', str(axioms), str(cnf_file), '-').stdout == data
                assert not run('./sat/build-challenge', str(axioms), '-', str(output),
                               data=source.encode()).stdout
                assert output.read_bytes() == data
        tests += 1

    for flag in ('-h', '--help'):
        help_text = run('./sat/build-challenge', flag)
        assert b'Usage: sat/build-challenge' in help_text.stdout and not help_text.stderr
    output.write_bytes(b'preserved output')
    for destination in (str(output), '-'):
        result = subprocess.run(['./sat/build-challenge', '-', '-', destination],
                                input=b'', capture_output=True)
        assert result.returncode and b'cannot both be -' in result.stderr and not result.stdout
        assert output.read_bytes() == b'preserved output'
    for bad in (b'', axioms.read_bytes()[:-1], axioms.read_bytes() + b'trailing'):
        result = subprocess.run(['./sat/build-challenge', '-', str(cnf_file), '-'],
                                input=bad, capture_output=True)
        assert result.returncode and result.stderr and not result.stdout

    check(0, [])
    check(0, [[], []])
    check(1, [[1], [-1]])
    check(2, [[1, -2], [], [2], [2]])
    check(3, [[1, 2, -3]])
    check(5, [[1, 1, -1, 2, -5], [-5], [], [4, 5]])
    check(4, [[1, 2], [-1, 3], [-2, 3], [-3], [4, -4]], Path('sat/examples/unsat5.cnf').read_text())
    check(3, [[1, -2, 3], [], [2]],
          '  c header comment\r\np cnf 3 3\r\n1 -2\n c middle comment\n+3 0 0\n2 0\nc eof')
    for n in range(17):
        clauses = [[rng.choice([-1, 1]) * rng.randint(1, n) for _ in range(rng.randrange(10))]
                   for _ in range(9)] if n else [[]]
        check(n, clauses)
    check(4097, [[i, -i, -i] for i in range(1, 4098)], exhaustive=False)

    bad_inputs = [
        '', '1 0', 'p dnf 1 0', 'p cnf', 'p cnf -1 0', 'p cnf 0 -1',
        'p cnf 1 1\n1', 'p cnf 1 1\n2 0', 'p cnf 1 1\n-2 0',
        'p cnf 1 2\n1 0', 'p cnf 1 0\n0', 'p cnf 0 1\n1 0',
        'p cnf 1 1\n1x 0', 'p cnf 1 1\n- 0', 'p cnf 1 1\n+ 0',
        'p cnf 1 1\n1\x00 0', 'p cnf 1 0\np cnf 1 0',
        'p cnf 18446744073709551616 0', 'p cnf 18446744073709551615 0',
        'p cnf 1 1\n' + '9' * 80 + ' 0',
    ]
    for source in bad_inputs:
        output.write_bytes(b'keep existing output')
        result = subprocess.run(['./sat/build-challenge', str(axioms), '-', str(output)],
                                input=source.encode(), capture_output=True)
        assert result.returncode and not result.stdout and result.stderr
        assert output.read_bytes() == b'keep existing output'
    # A challenge cannot silently become the axioms for another challenge.
    check(1, [[1]])
    result = subprocess.run(['./sat/build-challenge', str(output), str(cnf_file), '-'],
                            capture_output=True)
    assert result.returncode and not result.stdout

print(f'Passed {tests} SAT encodings, {evaluations} Boolean evaluations, '
      f'{len(bad_inputs)} malformed inputs, tree balance and linear storage checks.')
