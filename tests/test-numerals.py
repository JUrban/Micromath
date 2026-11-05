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
    assert data[:8] == b'MLMETA\0\4'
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

    @cache
    def shape(n):
        if n < 3:
            return (zero, one, two)[n]
        k = 1 << ((n.bit_length()-1).bit_length()-1)
        power = two
        for _ in range(k.bit_length()-1):
            power = (square, power, power)
        a, b = n >> k, n % (1 << k)
        result = power if a == 1 else (mul, shape(a), power)
        return result if b == 0 else (add, result, shape(b))

    @cache
    def actual(s):
        if s in (zero, one, two):
            return s
        f, a, b = defs[s]
        return f, actual(a), actual(b)

    for i, n in enumerate(values):
        assert actual(ids[f'test.numeral.{i}']) == shape(n), n
    low = run('./print-dump', '-l', '8', dump)
    high = run('./print-dump', dump)
    assert not low.stderr and not high.stderr, (low.stderr, high.stderr)
    assert high.stdout == run('./print-dump', '-l', '9', dump).stdout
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
    assert '(9 = 9)\n' in printed and 'axiom 1 =' not in printed
    assert 'axiom true = (9 = 9)' not in low.stdout.decode()  # level 8 retains the arithmetic terms
    for name, rhs in [('notCanonicalSum', 'intAdd 1 1'), ('notCanonicalZero', 'intAdd 2 0'),
                      ('notCanonicalOne', 'intMul 1 2'), ('notCanonicalProduct', 'intMul 2 2'),
                      ('notCanonicalSquare', 'intSquare 3')]:
        assert f'def {name} = ({rhs})\n' in printed, (name, printed[-1000:])
    huge = next(line for line in printed.splitlines() if line.startswith('def hugePower = '))
    assert 'intSquare' in huge and len(huge) < 25000
    for bad in ('', '-1', '+1', '1x', ' 1', '1.0'):
        result = run('./build/tests/test-numerals', base, dump, bad, ok=False)
        assert b'decimal' in result.stderr
print('Canonical numerals, arbitrary precision, definitions-only sharing, and level 9 passed.')
