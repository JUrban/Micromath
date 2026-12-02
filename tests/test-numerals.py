"""Canonical numeral shape, large decimal conversion, sharing and printing."""
from pathlib import Path
from functools import cache
import random
import struct
import subprocess
import tempfile


def run(*args, ok=True):
    p = subprocess.run(list(map(str, args)), capture_output=True)
    assert (p.returncode == 0) == ok, (args, p.stderr)
    return p


def decode(path):
    data = path.read_bytes()
    assert data[:8] == b'MiMATH\0\4'
    last, count = struct.unpack_from('<QQ', data, 8)
    bodies = [struct.unpack_from('<4Q', data, 24+32*i) for i in range(count)]
    offset = 24+32*count+32  # role record and metadata length

    def table():
        nonlocal offset
        count, = struct.unpack_from('<Q', data, offset); offset += 8
        result = []
        for _ in range(count):
            value, size = struct.unpack_from('<QQ', data, offset); offset += 16
            text = data[offset:offset+size].decode(); offset += size
            result.append((text, value))
        return dict(result)

    names, infix, properties = table(), table(), table()
    count, = struct.unpack_from('<Q', data, offset); offset += 8+10*count
    ids = table()
    return last, bodies, names, ids


with tempfile.TemporaryDirectory(prefix='micromath-numerals-') as tmp:
    base, dump = Path(tmp)/'base.umd', Path(tmp)/'numerals.umd'
    run('./build-axioms', '--fragment', 'finitary', base)
    rng = random.Random(91)
    values = list(range(80)) + [2**k+d for k in (7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256, 1024, 8192) for d in (-1, 0, 1)]
    values += [rng.getrandbits(rng.randrange(2, 600)) for _ in range(35)]
    texts = list(map(str, values)) + ['0000', '0001', '00042']
    values += [0, 1, 42]
    run('./build/tests/test-numerals', base, dump, *texts)
    last, bodies, names, ids = decode(dump)
    base_last, axioms, _, _ = decode(base)
    assert bodies[:len(axioms)] == axioms
    # Every construction step before the final printer fixture is a definition.
    added = bodies[len(axioms):-1]
    assert len(added) == last-base_last
    assert all(out == base_last+i+1 and max(f, x, y) < out for i, (out, f, x, y) in enumerate(added))
    defs = {out: (f, x, y) for out, f, x, y in added}
    zero, one, two = [ids[k] for k in ('bool.False', 'bool.True', 'set.Two')]
    add, mul, square = [ids['definition.arithmetic.'+k+'.v1'] for k in ('intAdd', 'intMul', 'intSquare')]
    assert defs[square] == (mul, 0, 0)
    power = two
    for rank in range(4):
        constructor = names[f'digiCons{rank}']
        sf, product, y = defs[constructor]
        assert (sf, defs[product], y) == (add, (mul, 0, power), 1)
        power = next(s for s, body in defs.items() if body == (square, power, power))

    @cache
    def shape(n):
        if n < 3:
            return (zero, one, two)[n]
        k = 1 << ((n.bit_length()-1).bit_length()-1)
        power = two
        for _ in range(k.bit_length()-1):
            power = (square, power, power)
        a, b = n >> k, n % (1 << k)
        if a != 1 or b != 0:
            return 'digiCons', power, shape(a), shape(b)
        return power

    @cache
    def actual(s):
        if s in (zero, one, two):
            return s
        f, a, b = defs[s]
        if f not in (add, mul, square):
            sf, product, y = defs[f]
            mf, x, radix = defs[product]
            assert (sf, mf, x, y) == (add, mul, 0, 1)
            return 'digiCons', actual(radix), actual(a), actual(b)
        return f, actual(a), actual(b)

    for i, n in enumerate(values):
        assert actual(ids[f'test.numeral.{i}']) == shape(n), n
    low = run('./print-dump', '--math', '--no-numbers', '--no-omit-true', dump)
    high = run('./print-dump', dump)
    assert not low.stderr and not high.stderr, (low.stderr, high.stderr)
    assert high.stdout == run('./print-dump', '--math', dump).stdout
    raw = run('./print-dump', '--named', '--numbers', dump).stdout.decode()
    assert 'def 4 = intSquare 2 2\n' in raw
    assert 'def -9 = intNeg 9 9\n' in raw
    assert 'def negative_9 = X -9 -9\n' in raw
    infix_raw = run('./print-dump', '--named', '--names', 'infix', '--numbers', dump).stdout.decode()
    # The raw RHS remains structural even when its LHS is a numeral label.
    assert 'def 4 = intSquare 2 2\n' in infix_raw
    printed = high.stdout.decode()
    for i, n in enumerate(values):
        assert f'def number_{i} = {n}\n' in printed, n
        assert f'def negative_{i} = -{n}\n' in printed, n
    assert 'def negative_0 = (intNeg false)\n' in low.stdout.decode()
    for name, rhs in [('negativeVariable', 'intNeg X'),
                      ('doubleNegative', 'intNeg -9'),
                      ('negativeNoncanonical', 'intNeg (intAdd 1 1)'),
                      ('negativeSum', 'intAdd -9 1'),
                      ('negativeSquare', 'intSquare -9')]:
        assert f'def {name} = ({rhs})\n' in printed, name
    assert 'def (intSquare X) = intMul X X\n' in printed
    assert 'axiom (9 = 9)\n' in printed
    assert [line for line in printed.splitlines() if line.startswith('axiom 1 =')] == ['axiom 1 = singleton 0']
    assert 'axiom true = (9 = 9)' not in low.stdout.decode()  # numbers disabled retains the arithmetic terms
    for name, rhs in [('notCanonicalSum', 'intAdd 1 1'), ('notCanonicalZero', 'intAdd 2 0'),
                      ('notCanonicalOne', 'intMul 1 2'), ('notCanonicalProduct', 'intMul 2 2'),
                      ('notCanonicalSquare', 'intSquare 3'),
                      ('expandedEight', 'intMul 2 4'), ('expandedNine', 'intAdd (intMul 2 4) 1')]:
        assert f'def {name} = ({rhs})\n' in printed, (name, printed[-1000:])
    huge = next(line for line in printed.splitlines() if line.startswith('def hugePower = '))
    assert 'intSquare' in huge and len(huge) < 25000
    # Demo appends definitions, preserving the supplied foundation and names,
    # including the 0/1/2 cases whose value already has a library name.
    demo = Path(tmp)/'demo.umd'
    for value in ('0', '1', '2', '9', '00012345', str(2**128+1)):
        run('./definitions/number-demo', value, base, demo)
        _, demo_bodies, demo_names, _ = decode(demo)
        assert demo_bodies[:len(axioms)] == axioms
        assert all(max(f, x, y) < out for out, f, x, y in demo_bodies[len(axioms):])
        assert demo_names['my_number'] > base_last
        assert f'def my_number = {int(value)}\n' in run('./print-dump', demo).stdout.decode()
    saved = demo.read_bytes()
    assert b'already contains' in run('./definitions/number-demo', '3', demo, demo, ok=False).stderr
    assert demo.read_bytes() == saved
    pipe = subprocess.run(['./definitions/number-demo', '9', '-', '-'], input=base.read_bytes(), capture_output=True)
    assert pipe.returncode == 0 and not pipe.stderr
    demo.write_bytes(pipe.stdout)
    structure = run('./print-dump', '--smt', '--no-numbers', demo).stdout.decode()
    assert 'digiCons1' in structure
    steps = run('./print-dump', '--named', '--names', 'infix', '--numbers', demo).stdout.decode()
    assert b'Usage:' in run('./definitions/number-demo', '--help').stdout
    for bad in ('', '-1', '+1', '1x', ' 1', '1.0'):
        result = run('./build/tests/test-numerals', base, dump, bad, ok=False)
        assert b'decimal' in result.stderr
        assert b'decimal' in run('./definitions/number-demo', bad, base, demo, ok=False).stderr
print('Canonical numerals, arbitrary precision, definitions-only sharing, and numeral printing passed.')
