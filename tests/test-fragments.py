"""Cumulative declaration prefixes and default universe configuration."""
from pathlib import Path
import struct
import subprocess
import tempfile


def run(*args, ok=True):
    p = subprocess.run(list(map(str, args)), capture_output=True)
    assert (p.returncode == 0) == ok, (args, p.stdout, p.stderr)
    return p


def read(path):
    data = path.read_bytes()
    last, count = struct.unpack_from('<QQ', data, 8)
    bodies = [struct.unpack_from('<4Q', data, 24+32*i) for i in range(count)]
    offset = 16 + 32*count
    assert data[:8] == b'MiMATH\0\4'
    offset += 8
    roles = struct.unpack_from("<3Q", data, offset)
    offset += 32
    names = {name: s for name, s in zip(("true", "false", "challenge"), roles) if s}
    count, = struct.unpack_from('<Q', data, offset)
    offset += 8
    for _ in range(count):
        symbol, length = struct.unpack_from('<QQ', data, offset)
        offset += 16
        names[data[offset:offset+length].decode()] = symbol
        offset += length
    return last, bodies, names


stages = [
    ('bool', 10, {'X', 'Y', 'not', 'and', 'or', 'implies', 'true', 'false', 'pair', 'p0', 'p1'}),
    ('context', 20, {'ctxId', 'ctxComp', 'let', 'bvar0', 'ctxTail', 'ctxLift'}),
    ('equality', 29, {'ite', 'roundBool', 'eq'}),
    ('quantifiers', 32, {'choice', 'exists', 'all', 'existsAnd', 'allImpl'}),
    ('finitary', 43, {'in', 'upair', 'iunion', 'powerset', 'subset', 'disjoint', 'singleton', 'isTransitiveSet',
                       'bigunion', 'image', 'union2', 'two', 'cartProd'}),
    ('universes', 52, {'rawUniv', 'UBD0', 'UBD1', 'isUnivBase'}),
]
with tempfile.TemporaryDirectory(prefix='mini-logic-fragments-') as directory:
    root = Path(directory)
    expected_names, prior_names, prior_bodies, prior_last = set(), {}, [], 1
    for fragment, count, additions in stages:
        path = root / (fragment + '.dump')
        run('./build-axioms', '--fragment', fragment, path)
        last, bodies, names = read(path)
        if fragment in ('finitary', 'universes'):
            # The declaration uses the bare unary Lift and puts the conjunction
            # in extensionality's application fields, saving two definitions.
            assert not any(row[1:] == (names['ctxLift'], 0, 0) for row in bodies)
            swapped = next(out for out, f, a, b in bodies
                           if (f, a, b) == (names['subset'], 1, 0))
            assert (names['eq'], names['and'], names['subset'], swapped) in bodies
            assert not any(out != names['eq'] and (f, a, b) ==
                           (names['and'], names['subset'], swapped)
                           for out, f, a, b in bodies)
        expected_names |= additions
        assert set(names) == expected_names, (fragment, set(names) ^ expected_names)
        assert last > prior_last and bodies[:len(prior_bodies)] == prior_bodies
        assert all(names[name] == symbol for name, symbol in prior_names.items())
        for mode in ('raw', 'infix', 'expanded'):
            printed = run('./print-dump', path, '--named', '--terms', 'classified' if mode=='raw' else 'expanded', '--names', 'infix' if mode=='infix' else 'all')
            assert not printed.stderr, printed.stderr
            assert sum(line.startswith(b'axiom ') for line in printed.stdout.splitlines()) == count
        assert run('./build-axioms', '--fragment', fragment, '-').stdout == path.read_bytes()
        prior_names, prior_bodies, prior_last = names, bodies, last

    default, explicit = root/'default.dump', root/'explicit.dump'
    run('./build-axioms', default)
    assert default.read_bytes() == (root/'universes.dump').read_bytes()
    for options in (['--universes', '999999'],
                    ['--fragment', 'universes', '--universes', '999999'],
                    ['--universes', '999999', '--fragment', 'universes']):
        run('./build-axioms', *options, explicit)
        assert explicit.read_bytes() == default.read_bytes()
    # Verify the numeral itself, independently of default/explicit equality.
    _, bodies, names = read(default)
    definitions = {}
    for s, f, a, b in bodies:
        if s > max(f, a, b) and s not in definitions:
            definitions[s] = f, a, b
    _, _, node = definitions[names['isUnivBase']]
    value, place = 0, 1
    while node != names['false']:
        f, a, b = definitions[node]
        assert a == b and f in (names['UBD0'], names['UBD1'])
        value += place * (f == names['UBD1'])
        place *= 2
        node = a
    assert value == 999999
    run('./build-axioms', '--boolean', explicit)
    assert explicit.read_bytes() == (root/'bool.dump').read_bytes()
    run('./build-axioms', explicit, '--fragment', 'finitary')
    assert explicit.read_bytes() == (root/'finitary.dump').read_bytes()

    bad_options = [[], ['--fragment'], ['--fragment', 'unknown'], ['--fragment', 'BOOL'],
                   ['--fragment', 'bool', '--universes', '0'],
                   ['--universes', 'w', '--fragment', 'finitary'],
                   ['--boolean', '--fragment', 'bool'],
                   ['--fragment', 'context', '--fragment', 'equality'],
                   ['--universes', '1', '--universes', '2'], ['--unknown']]
    for options in bad_options:
        explicit.write_bytes(b'preserved output')
        if options:
            run('./build-axioms', *options, explicit, ok=False)
        else:
            run('./build-axioms', ok=False)
        assert explicit.read_bytes() == b'preserved output'

    # Both the finitary and default universe foundations support CB generation.
    challenge, proof = root/'challenge.dump', root/'solution.proof'
    for foundation in (root/'finitary.dump', default):
        run('./definitions/build-cantor-bernstein-challenge', foundation, challenge)
        run('./prover/prove-cantor-bernstein', challenge, proof)
        assert run('./check-solution', challenge, proof).stdout == b'challenge proven\n'

print('All six fragments are cumulative; default is 999999 universes; finitary/default CB proofs replay.')
