"""Check universe declarations, finite base cardinalities, and binder semantics.

The finite evaluator checks the specified constructions/individual formulas;
it is not a consistency model of the entire axiom system.
"""
from pathlib import Path
import struct
import subprocess
import tempfile


def run(*args, ok=True):
    p = subprocess.run(list(map(str, args)), capture_output=True)
    assert (p.returncode == 0) == ok, (args, p.stdout, p.stderr)
    return p


class Snapshot:
    def __init__(self, path):
        data = path.read_bytes()
        self.last, count = struct.unpack_from("<QQ", data, 8)
        self.bodies = [struct.unpack_from("<4Q", data, 24 + 32*i) for i in range(count)]
        self.defs = {}
        self.axioms = []
        for h in self.bodies[1:]:
            s, f, a, b = h
            if s > max(f, a, b) and s not in self.defs:
                self.defs[s] = (f, a, b)
            elif any(h):
                self.axioms.append(h)
        offset = 16 + 32*count + 8
        roles = struct.unpack_from("<3Q", data, offset)
        offset += 32
        self.names = {name: s for name, s in zip(("true", "false", "challenge"), roles) if s}
        count, = struct.unpack_from("<Q", data, offset)
        offset += 8
        for _ in range(count):
            symbol, length = struct.unpack_from("<QQ", data, offset)
            offset += 16
            self.names[data[offset:offset+length].decode()] = symbol
            offset += length

    def binary_digits(self):
        f, x, node = self.defs[self.names['isUnivBase']]
        assert f == self.names['in'] and x == 0
        bits = []
        while node != self.names['false']:
            f, a, b = self.defs[node]
            assert a == b and f in (self.names['UBD0'], self.names['UBD1'])
            bits.append(int(f == self.names['UBD1']))
            node = a
        return list(reversed(bits))


F = frozenset()
T = frozenset({F})
TWO = frozenset({F, T})


def pair(a, b):
    # An injective opaque ordered pair, kept distinct from unordered sets.
    return ('pair', a, b)


class Evaluator:
    def __init__(self, snapshot, universes=None, domain=()):
        self.s = snapshot
        self.role = {s: name for name, s in snapshot.names.items()}
        self.universes = universes or {}
        self.domain = domain

    def function(self, node, x, y):
        if node == 0:
            return x
        if node == 1:
            return y
        name = self.role.get(node)
        if name in ('false', 'true'):
            return lambda env: F if name == 'false' else T
        if name == 'ctxId':
            return lambda env: env
        if name == 'ctxComp':
            return lambda env: x(y(env))
        if name == 'ctxLift':
            return lambda env: x(env[2])
        if name == 'bvar0':
            return lambda env: env[1]
        if name == 'not':
            return lambda env: T if x(env) == F else F
        if name in ('and', 'or', 'implies'):
            def boolean(env):
                a, b = x(env) == T, y(env) == T
                v = a and b if name == 'and' else a or b if name == 'or' else not a or b
                return T if v else F
            return boolean
        if name == 'pair':
            return lambda env: pair(x(env), y(env))
        if name in ('p0', 'p1'):
            return lambda env: x(env)[1 if name == 'p0' else 2]
        if name == 'upair':
            return lambda env: frozenset({x(env), y(env)})
        if name == 'singleton':
            return lambda env: frozenset({x(env)})
        if name == 'union2':
            return lambda env: x(env) | y(env)
        if name == 'image':
            return lambda env: frozenset(y(pair(a, env)) for a in x(env))
        if name == 'iunion':
            return lambda env: frozenset().union(*(y(pair(a, env)) for a in x(env)))
        if name == 'powerset':
            def power(env):
                values = tuple(x(env))
                return frozenset(frozenset(v for i, v in enumerate(values) if mask & (1 << i))
                                 for mask in range(1 << len(values)))
            return power
        if name in ('in', 'eq', 'subset'):
            def predicate(env):
                a, b = x(env), y(env)
                v = a in b if name == 'in' else a == b if name == 'eq' else a <= b
                return T if v else F
            return predicate
        if name == 'allImpl':
            return lambda env: T if all(x(pair(a, env)) != T or y(pair(a, env)) == T
                                        for a in self.domain) else F
        if name == 'existsAnd':
            return lambda env: T if any(x(pair(a, env)) == T and y(pair(a, env)) == T
                                        for a in self.domain) else F
        if name == 'rawUniv':
            return lambda env: self.universes.get(x(env), F)
        f, a, b = self.s.defs[node]
        return self.function(f, self.function(a, x, y), self.function(b, x, y))

    def value(self, name, a=F, b=F):
        return self.function(self.s.names[name], lambda env: a, lambda env: b)(F)

    def implication(self, theorem, x, y, env):
        out, f, a, b = theorem
        assert out == self.s.names['true'] and f == self.s.names['implies']
        return (self.function(a, x, y)(env), self.function(b, x, y)(env))

    def equation(self, theorem, x, y, env):
        out, f, a, b = theorem
        return (self.function(out, x, y)(env),
                self.function(f, self.function(a, x, y), self.function(b, x, y))(env))


with tempfile.TemporaryDirectory(prefix='mini-logic-universes-') as directory:
    root = Path(directory)
    core, dump = root/'core.dump', root/'universes.dump'
    run('./build-axioms', '--fragment', 'finitary', core)
    original = Snapshot(core)
    assert {'two', 'cartProd'} <= original.names.keys()
    assert Evaluator(original).value('two') == TWO
    # Transitivity is union(A) subset A, and the cover axiom lifts its free
    # set across the existential binder. Test actual finite interpretations,
    # rather than only checking that the intended names occur in the dump.
    e = Evaluator(original, domain=(F, T, TWO, frozenset({T})))
    assert all(e.value('isTransitiveSet', a) == T for a in (F, T, TWO))
    assert e.value('isTransitiveSet', frozenset({T})) == F
    cover, = [h for h in original.axioms if h[0] == original.names['true']
              and h[1] == original.names['existsAnd']]
    ambient = pair('ambient', 'tail')
    source = lambda env: frozenset({T}) if env == ambient else frozenset({TWO})
    assert e.equation(cover, source, lambda env: F, ambient) == (T, T)
    assert e.equation(cover, lambda env: frozenset({TWO}), lambda env: F, ambient) == (T, F)
    printed = run('./print-dump', core, '--math', '--no-numbers', '--no-omit-true').stdout
    bigunion = printed.index(b'def (bigunion X)')
    transitive = printed.index(b'def (isTransitiveSet X)')
    containment = printed.index('axiom true = existsAnd (b0. X ⊆ b0) (b0. isTransitiveSet b0)'.encode())
    assert bigunion < transitive < containment < printed.index(b'def (singleton X)')
    checks = 0
    for spec in [str(i) for i in range(66)] + ['0000', '00013', str(2**64), '1'+'0'*1000, 'w', 'V']:
        run('./build-axioms', '--universes', spec, dump)
        s = Snapshot(dump)
        assert s.bodies[:len(original.bodies)] == original.bodies
        assert len(s.axioms) == len(original.axioms) + 9
        assert {'two', 'cartProd', 'rawUniv', 'UBD0', 'UBD1', 'isUnivBase'} <= s.names.keys()
        # Right-composition follows the unary law: rawUniv(X) * Y = rawUniv(X * Y).
        raw, comp = s.names['rawUniv'], s.names['ctxComp']
        assert s.axioms[len(original.axioms)] == (raw, raw, 0, 0)
        out, f, a, b = s.axioms[len(original.axioms) + 1]
        assert (f, a, b) == (raw, comp, comp)
        assert s.defs[out] == (comp, raw, 1)
        printed = run('./print-dump', dump, '--named', '--terms', 'expanded')
        assert not printed.stderr, printed.stderr
        assert b'def cartProd = iunion X (image (ctxLift Y) (pair (ctxLift bvar0) bvar0))' in printed.stdout
        assert b'def UBD1 = union2 UBD0 (singleton (pair two false))' in printed.stdout
        if spec not in ('w', 'V'):
            bits = s.binary_digits()
            size = 0
            for bit in bits:
                size = 2*size + bit
            assert size == int(spec)
            assert not bits or bits[0] == 1
            # Large finite parameters add one node per bit, not per universe.
            assert s.last - original.last <= 80 + len(bits)
            if size <= 65:
                e = Evaluator(s)
                _, _, base = s.defs[s.names['isUnivBase']]
                actual = e.function(base, lambda env: F, lambda env: F)(F)
                assert len(actual) == size
                assert all(e.value('isUnivBase', member) == T for member in actual)
                assert e.value('isUnivBase', pair(TWO, T)) == F
        elif spec == 'V':
            assert Evaluator(s).value('isUnivBase', TWO) == T
        else:
            # No requirement that rawUniv(false) be the smallest universe.
            e = Evaluator(s, {F: frozenset({T, TWO})})
            assert all(e.value('isUnivBase', x) == T for x in (F, T, TWO))
            assert e.value('isUnivBase', pair(T, T)) == F
        checks += 1

    # Check context lifting against environment-sensitive inputs, so missing
    # lifts cannot accidentally pass by testing constant functions only.
    e = Evaluator(original)
    ambient = pair('ambient', 'tail')
    a, b = frozenset({F, T}), frozenset({T, TWO})
    x = lambda env: a if env == ambient else F
    y = lambda env: b if env == ambient else F
    product_value = e.function(original.names['cartProd'], x, y)(ambient)
    assert product_value == frozenset(pair(i, j) for i in a for j in b)

    # The indexed-union axiom: X packs (I,F); Y selects the universe.
    # It must check both I in U and every F(b) in U, preserving the outer U.
    base, index = 'base', frozenset({F, T})
    universe = frozenset({index, F, T})
    e = Evaluator(s, {base: universe}, domain=(F, T, TWO))
    x = lambda env: pair(index if env == ambient else F, T if env[1] == F else F)
    y = lambda env: base if env == ambient else 'wrong'
    indexed = s.axioms[-3]
    assert e.implication(indexed, x, y, ambient) == (T, T)
    bad_family = lambda env: pair(index if env == ambient else F, frozenset({TWO}))
    assert e.implication(indexed, bad_family, y, ambient)[0] == F
    e.universes[base] = frozenset({F, T})  # I itself must belong to U.
    assert e.implication(indexed, x, y, ambient)[0] == F

    # The remaining closure formulas use the advertised free-variable packing.
    # Check their premises and conclusions separately, including a missing
    # closure result and a failure of transitivity.
    upair = frozenset({F, T})
    ordered = pair(F, T)
    e = Evaluator(s, {base: frozenset({F, T, upair, ordered})})
    packed = lambda env: pair(F, T)
    root_base = lambda env: base
    assert e.implication(s.axioms[-7], packed, root_base, ambient) == (T, T)
    assert e.implication(s.axioms[-6], packed, root_base, ambient) == (T, T)
    e.universes[base] = frozenset({F, T})
    assert e.implication(s.axioms[-7], packed, root_base, ambient) == (T, F)
    assert e.implication(s.axioms[-6], packed, root_base, ambient) == (T, F)
    e.universes[base] = frozenset({F, T, TWO})  # powerset(T) = TWO
    second = lambda env: T
    assert e.implication(s.axioms[-5], root_base, second, ambient) == (T, T)
    assert s.axioms[-4] == (s.names['true'], s.names['isTransitiveSet'],
                           s.names['rawUniv'], s.names['rawUniv'])
    assert e.equation(s.axioms[-4], root_base, second, ambient) == (T, T)
    e.universes[base] = frozenset({T})
    assert e.implication(s.axioms[-5], root_base, second, ambient) == (T, F)
    assert e.equation(s.axioms[-4], root_base, second, ambient) == (T, F)

    # With the unrestricted base predicate, nonemptiness and injectivity
    # impose exactly their advertised conditions, without X in rawUniv(X).
    e = Evaluator(s, {F: TWO, T: TWO})
    const = lambda value: lambda env: value
    assert e.implication(s.axioms[-1], const(F), const(T), ambient) == (T, F)
    e.universes[T] = frozenset({TWO})
    assert e.implication(s.axioms[-1], const(F), const(T), ambient)[0] == F
    assert e.implication(s.axioms[-2], const(T), const(F), ambient) == (T, T)
    assert e.implication(s.axioms[-2], const(TWO), const(F), ambient) == (T, F)

    for invalid in ('', '-1', '+1', '1.5', 'omega', 'W', 'v', '1w', ' 2'):
        dump.write_bytes(b'preserve existing output')
        run('./build-axioms', '--universes', invalid, dump, ok=False)
        assert dump.read_bytes() == b'preserve existing output'
    run('./build-axioms', '--boolean', '--universes', '1', dump, ok=False)
    run('./build-axioms', '--universes', ok=False)
    run('./build-axioms', '--universes', '1', ok=False)
    run('./build-axioms', '--universes', 'w', dump)
    assert run('./build-axioms', '--universes', 'w', '-').stdout == dump.read_bytes()

    # Existing proof generation/replay must continue to work with added opaque
    # universe symbols and assumptions in the input snapshot.
    challenge, proof = root/'challenge.dump', root/'solution.proof'
    run('./definitions/build-cantor-bernstein-challenge', dump, challenge)
    run('./prover/prove-cantor-bernstein', challenge, proof)
    assert run('./check-solution', challenge, proof).stdout == b'challenge proven\n'
    cnf, lrat = root/'input.cnf', root/'input.lrat'
    cnf.write_text('p cnf 1 2\n1 0\n-1 0\n')
    lrat.write_text('3 0 1 2 0\n')
    run('./sat/build-challenge', dump, cnf, challenge)
    run('./sat/prove-lrat', challenge, lrat, proof)
    assert run('./check-solution', challenge, proof).stdout == b'challenge proven\n'

print(f'Passed {checks} universe configurations, cardinality/binder checks, and CB/SAT replay with universes.')
