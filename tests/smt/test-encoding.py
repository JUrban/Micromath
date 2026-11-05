"""Check statement-only construction and independently evaluate the encoding."""
from itertools import product
from pathlib import Path
import random
import struct
import subprocess
import tempfile


def run(*args, data=None, ok=True):
    p = subprocess.run(list(map(str, args)), input=data, capture_output=True)
    assert (p.returncode == 0) == ok, (args, p.stdout, p.stderr)
    return p


def snapshot(data):
    assert data[:8] == b'MLMETA\0\4'
    last, count = struct.unpack_from('<QQ', data, 8)
    bodies = [struct.unpack_from('<4Q', data, 24 + 32*i) for i in range(count)]
    offset = 24 + 32*count
    roles = struct.unpack_from("<3Q", data, offset)
    offset += 32

    def table():
        nonlocal offset
        count, = struct.unpack_from('<Q', data, offset)
        offset += 8
        result = []
        for _ in range(count):
            symbol, length = struct.unpack_from('<QQ', data, offset)
            offset += 16
            result.append((symbol, data[offset:offset+length].decode()))
            offset += length
        return result

    names = {name: symbol for symbol, name in table()}
    names.update({name: s for name, s in zip(("true", "false", "challenge"), roles) if s})
    table()  # infix
    table()  # properties have the same byte layout
    count, = struct.unpack_from('<Q', data, offset)
    offset += 8
    syntax = {}
    for _ in range(count):
        symbol, arity, mask = struct.unpack_from('<QBB', data, offset)
        offset += 10
        syntax[symbol] = arity, mask
    assert table()  # stable symbol identifiers
    assert table()  # stable axiom identifiers
    assert offset == len(data)
    definitions = {}
    for out, f, a, b in bodies:
        if out > max(f, a, b):
            definitions.setdefault(out, (f, a, b))
    return last, bodies, names, syntax, definitions


def problem(signature, clauses, conflicts=''):
    return (f'(primo-conflicts (version 1) (logic QF_UF)\n'
            f'(signature (declare-sort U 0) {signature})\n'
            f'(cnf {clauses}) {conflicts})').encode()


def pack(values):
    assert values
    if len(values) == 1:
        return values[0]
    left = (len(values)+1)//2
    return pack(values[:left]), pack(values[left:])


def unpack(value, count):
    if count == 1:
        return [value]
    left = (count+1)//2
    return unpack(value[0], left) + unpack(value[1], count-left)


def evaluate(dump, constants, functions):
    """Interpret the kernel definitions as operations on environment functions.

    A source function receives the packed head of the context extended by let.
    This checks the separation of X and Y, tuple order, and nested applications.
    """
    _, _, names, _, definitions = dump
    primitives = {names[name]: name for name in
                  ('true', 'false', 'not', 'and', 'or', 'eq', 'pair', 'p0', 'p1', 'let')}

    def value(symbol, x, y):
        if symbol == 0:
            return x
        if symbol == 1:
            return y
        if symbol in primitives:
            name = primitives[symbol]
            if name == 'true': return lambda env: True
            if name == 'false': return lambda env: False
            if name == 'not': return lambda env: not x(env)
            if name == 'and': return lambda env: x(env) and y(env)
            if name == 'or': return lambda env: x(env) or y(env)
            if name == 'eq': return lambda env: x(env) == y(env)
            if name == 'pair': return lambda env: (x(env), y(env))
            if name == 'p0': return lambda env: x(env)[0]
            if name == 'p1': return lambda env: x(env)[1]
            if name == 'let': return lambda env: y((x(env), env))
        f, a, b = definitions[symbol]
        return value(f, value(a, x, y), value(b, x, y))

    def total(f, argument):
        # The pointwise product evaluates all function bodies, including ones
        # of other arities. Extend each table arbitrarily outside its tuples.
        try:
            return f(argument)
        except (TypeError, IndexError):
            return 0

    x = lambda env: pack(constants) if constants else 0
    y = lambda env: pack([total(f, env[0]) for f in functions]) if functions else 0
    return value(names['cnf'], x, y)((0, None)), value(names['challenge'], x, y)((0, None))


with tempfile.TemporaryDirectory(prefix='micromath-smt-') as directory:
    root = Path(directory)
    axioms, full, boolean = (root/name for name in ('eq.umd', 'full.umd', 'bool.umd'))
    run('./build-axioms', '--fragment', 'equality', axioms)
    run('./build-axioms', full)
    run('./build-axioms', '--fragment', 'bool', boolean)
    base = snapshot(axioms.read_bytes())

    def encode(data, foundation=axioms):
        p = run('./smt/build-challenge', foundation, '-', '-', data=data)
        dump = snapshot(p.stdout)
        foundation_dump = snapshot(foundation.read_bytes())
        last, bodies, names, syntax, definitions = dump
        old_last, old_bodies, *_ = foundation_dump
        assert bodies[:len(old_bodies)] == old_bodies
        additions = bodies[len(old_bodies):]
        assert len(additions) == last-old_last  # no opaque allocations or admissions
        for i, (out, f, a, b) in enumerate(additions, old_last+1):
            assert out == i and out > max(f, a, b)
        assert all(s <= last for s in names.values())
        for name, symbol in names.items():
            if name in ('cnf', 'challenge') or (name.startswith('cl') and name[2:].isdigit()):
                assert syntax[symbol] == (2, 2)  # Y carries function bodies, including in clauses.
        printed = run('./print-dump', '-', data=p.stdout)
        assert not printed.stderr, printed.stderr
        return dump, printed.stdout.decode(), p

    sample = Path('smt/example.primo').read_bytes()
    dump, printed, p = encode(sample)
    assert 'def (a X) = X0\n' in printed
    assert 'def (b X) = X1\n' in printed
    assert 'def (f X (b0. Y b0)) = (Y X)\n' in printed
    for a, b, f0, f1 in product(range(2), repeat=4):
        assert evaluate(dump, [a, b], [lambda x, t=(f0, f1): t[x]]) == (False, True)
    signature = '(declare-fun a () U) (declare-fun b () U) (declare-fun f (U) U)'
    clauses = '(clause (= a b)) (clause (not (= (f a) (f b))))'
    plain = problem(signature, clauses)
    assert encode(plain)[2].stdout == p.stdout
    ignored = problem(signature, clauses, '(conflicts arbitrary (unknown "(ignored)" |)|))')
    assert encode(ignored)[2].stdout == p.stdout
    encode(sample, full)

    # Even a single constant/function is a fresh named definition, not X/let.
    single, text, _ = encode(problem('(declare-const a U) (declare-fun f (U) U)',
                                     '(clause (= a (f a)))'))
    _, _, names, syntax, defs = single
    assert defs[names['a']] == (0, 0, 0)
    assert defs[names['f']] == (names['let'], 0, 1)
    assert names['a'] != 0 and names['f'] != names['let']
    assert syntax[names['a']] == (1, 0) and syntax[names['f']] == (2, 2)
    assert 'def (a X) = X\n' in text
    assert 'def (cl1 X (b0. Y b0)) = ((a X) = (f (a X) (b0. Y b0)))\n' in text

    # Boolean helpers share the X selector tree with object constants and
    # retain their source names. They are used directly as Boolean leaves.
    bool_signature = ('(declare-const a U) (declare-const flag Bool) '
                      '(declare-fun b () U) (declare-fun flag2 () Bool) (declare-fun f (U) U)')
    bool_clauses = ('(clause flag (= (f a) b)) '
                    '(clause (not (flag)) (not (not flag2))) '
                    '(clause (not flag2) (not (= a b)))')
    mixed, text, _ = encode(problem(bool_signature, bool_clauses))
    assert 'def (flag X) = X01\n' in text and 'def (flag2 X) = X11\n' in text
    assert 'def (a X) = X00\n' in text and 'def (b X) = X10\n' in text
    assert 'def (cl1 X (b0. Y b0)) = ((flag X) || ((f (a X) (b0. Y b0)) = (b X)))\n' in text
    for a, flag, b, flag2, f0, f1 in product(range(2), repeat=6):
        f = lambda x, t=(f0, f1): t[x]
        expected = bool((flag or f(a) == b) and (not flag or flag2) and (not flag2 or a != b))
        assert evaluate(mixed, [a, bool(flag), b, bool(flag2)], [f]) == (expected, not expected)
    bool_only, text, _ = encode(problem('(declare-const flag Bool)', '(clause flag)'))
    assert 'def (flag X) = X\n' in text
    for flag in (False, True):
        assert evaluate(bool_only, [flag], []) == (flag, not flag)
    cejtin, text, _ = encode(Path('smt/cejtin.primo').read_bytes())
    assert 'def (primo_cnf_0 X) = X11\n' in text
    for a, b, c, x, flag, f0, f1 in product(range(2), repeat=7):
        assert evaluate(cejtin, [a, b, c, x, bool(flag)],
                        [lambda x, t=(f0, f1): t[x]]) == (False, True)

    # Distinct aliases for duplicates and empty/unit clause/cnf roots.
    edge, _, _ = encode(problem('', '(clause) (clause true) (clause false)'))
    assert evaluate(edge, [], []) == (False, True)
    empty, _, _ = encode(problem('', ''))
    assert evaluate(empty, [], []) == (True, False)
    shared, _, _ = encode(problem('(declare-const a U)',
                                  '(clause (= a a)) (clause (= a a)) (clause (not (not (= a a))))'))
    _, bodies, names, _, defs = shared
    roots = [names[f'cl{i}'] for i in range(1, 4)]
    assert len(set(roots)) == 3 and len({defs[s] for s in roots}) == 1
    assert sum(f == names['eq'] and a == b == names['a'] for _, f, a, b in bodies) == 1

    wide, _, _ = encode(problem('(declare-const a U)',
                                ' '.join('(clause ' + '(= a a) '*13 + ')' for _ in range(7))))
    _, _, names, _, defs = wide

    def tree(s, op):
        f, a, b = defs[s]
        if f != op:
            return [s], 0
        left, lh = tree(a, op)
        right, rh = tree(b, op)
        assert abs(lh-rh) <= 1
        return left+right, 1+max(lh, rh)

    leaves, height = tree(names['cnf'], names['and'])
    assert leaves == [names[f'cl{i}'] for i in range(1, 8)] and height == 3
    for s in leaves:
        literals, height = tree(s, names['or'])
        assert len(literals) == 13 and len(set(literals)) == 1 and height == 4

    # Multiple function selectors, arbitrary arities, and balanced data trees.
    signature = ' '.join(f'(declare-const c{i} U)' for i in range(7))
    signature += ' (declare-fun f (U) U) (declare-fun g (U U U) U) (declare-fun h (U U) U)'
    clauses = '(clause (= (f c0) (g c1 c2 c3)) (not (= (h c4 c5) c6)))'
    clauses += ' (clause (not (= (g c0 (f c1) c2) (h (f c3) c4))))'
    rich, _, _ = encode(problem(signature, clauses))
    _, _, names, _, defs = rich

    def projection(s, root):
        if s == root: return ''
        f, a, b = defs[s]
        assert a == b
        if f == 0: return projection(a, root)  # named alias
        assert f in (names['p0'], names['p1'])
        return projection(a, root) + ('1' if f == names['p1'] else '0')

    paths = [projection(names[f'c{i}'], 0) for i in range(7)]
    assert paths == ['000', '001', '010', '011', '100', '101', '11'], paths
    paths = []
    for name in ('f', 'g', 'h'):
        f, a, b = defs[names[name]]
        assert f == names['let'] and a == 0
        paths.append(projection(b, 1))
    assert paths == ['00', '01', '1'], paths
    rng = random.Random(1234)
    for _ in range(100):
        c = [rng.randrange(3) for _ in range(7)]
        ft = [rng.randrange(3) for _ in range(3)]
        gt = [rng.randrange(3) for _ in range(27)]
        ht = [rng.randrange(3) for _ in range(9)]
        f = lambda x: ft[x]
        g = lambda a, b, c: gt[9*a+3*b+c]
        h = lambda a, b: ht[3*a+b]
        expected = (f(c[0]) == g(c[1], c[2], c[3]) or h(c[4], c[5]) != c[6]) and g(c[0], f(c[1]), c[2]) != h(f(c[3]), c[4])
        assert evaluate(rich, c, [f, lambda x: g(*unpack(x, 3)), lambda x: h(*unpack(x, 2))]) == (expected, not expected)

    # Keep readable names; escape reserved, invalid and colliding names with
    # a deterministic hex spelling, including collisions with that spelling.
    odd = '(declare-const eq U) (declare-const smt_6571 U) (declare-const |odd name| U) (declare-const b42 U)'
    renamed, text, warning = encode(problem(odd, '(clause (= eq |odd name|) (= smt_6571 b42))'))
    assert 'renamed' in warning.stderr.decode() and 'smt_6571_1' in text
    assert 'smt_6f6464206e616d65' in text and 'smt_623432' in text

    # stdin/stdout, clear file errors, and no truncated output on parse failure.
    source, output = root/'problem.primo', root/'problem.umd'
    source.write_bytes(sample)
    run('./smt/build-challenge', axioms, source, output)
    assert output.read_bytes() == p.stdout
    assert run('./smt/build-challenge', '-', source, '-', data=axioms.read_bytes()).stdout == p.stdout
    assert run('./smt/build-challenge', axioms, '-', '-', data=sample).stdout == p.stdout
    assert b'stdin' in run('./smt/build-challenge', '-', '-', '-', ok=False).stderr
    assert b'No such file' in run('./smt/build-challenge', axioms, root/'missing', '-', ok=False).stderr
    assert b"'eq.Eq'" in run('./smt/build-challenge', boolean, source, '-', ok=False).stderr
    for flag in ('-h', '--help'):
        assert b'Usage:' in run('./smt/build-challenge', flag).stdout
    bad = [
        sample.replace(b'QF_UF', b'QF_LIA'), sample.replace(b'(version 1)', b'(version 2)'),
        problem('(declare-sort V 0)', ''), problem('(declare-fun p (U) Bool)', ''),
        problem('(declare-const a U) (declare-const a U)', ''),
        problem('(declare-fun f (U) U)', '(clause (= f f))'),
        problem('(declare-const a U)', '(clause (= a unknown))'),
        problem('(declare-const a U)', '(clause (= (a a) a))'),
        problem('(declare-const a U)', '(clause (or (= a a) (= a a)))'),
        problem('(declare-const a U)', '(clause (forall (x) (= a a)))'),
        problem('(declare-const a U)', '(clause (= a))'),
        problem('', '(clause (not))'), problem('', '(clause (not true false))'),
        problem('', '(clause "string")'), sample[:-1] + b' extra', sample + b'()',
        problem('', '', '(conflicts) (cnf)'), b'\0' + sample,
        sample[:-3], b'(primo-conflicts (version 1) (logic QF_UF) (signature (declare-sort U 0)))',
        problem('(declare-const |unclosed U)', ''),
        problem('(declare-const flag Bool) (declare-const a U)', '(clause (= flag a))'),
        problem('(declare-const flag Bool) (declare-fun f (U) U)', '(clause (= (f flag) (f flag)))'),
        problem('(declare-const a U)', '(clause a)'),
        problem('(declare-fun f (Bool) U)', ''),
        problem('(declare-const flag Bool)', '(clause (flag flag))'),
    ]
    for data in bad:
        source.write_bytes(data); output.write_bytes(b'preserved')
        failed = run('./smt/build-challenge', axioms, source, output, ok=False)
        assert str(source).encode() + b':' in failed.stderr, failed.stderr
        assert output.read_bytes() == b'preserved' and not failed.stdout
        rejected = run('./smt/check-conflicts', source, ok=False)
        assert str(source).encode() + b':' in rejected.stderr, rejected.stderr

print('SMT encoding: fresh definitions, balanced X/Y selectors, sharing, finite semantics, names, streams and input errors passed.')
