"""Independent finite evaluation of SMT2 translation and Tseitin clauses.

This does not prove arithmetic: rational library operations are interpreted by
Python Fraction, while ratLe/ratLess and every newly emitted definition are
actually evaluated. Source truth is computed independently for each fixture.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path
import struct
import subprocess
import tempfile


def run(*args, data=None, ok=True):
    p = subprocess.run(list(map(str, args)), input=data, capture_output=True)
    assert (p.returncode == 0) == ok, (args, p.stdout, p.stderr)
    return p


class Snapshot:
    def __init__(self, data):
        assert data[:8] == b'MLMETA\0\4'
        self.last, count = struct.unpack_from('<QQ', data, 8)
        self.bodies = [struct.unpack_from('<4Q', data, 24 + 32*i) for i in range(count)]
        offset = 24 + 32*count
        roles = struct.unpack_from('<3Q', data, offset)
        offset += 32

        def table():
            nonlocal offset
            count, = struct.unpack_from('<Q', data, offset)
            offset += 8
            result = {}
            for _ in range(count):
                symbol, size = struct.unpack_from('<QQ', data, offset)
                offset += 16
                result[data[offset:offset+size].decode()] = symbol
                offset += size
            return result

        self.names = table()
        self.names.update({k: s for k, s in zip(('true', 'false', 'challenge'), roles) if s})
        self.infix = table()
        table()
        count, = struct.unpack_from('<Q', data, offset)
        offset += 8 + 10*count
        self.ids = table()
        self.theorems = table()
        assert offset == len(data)
        self.defs = {}
        for out, f, a, b in self.bodies:
            if out > max(f, a, b):
                self.defs.setdefault(out, (f, a, b))


def pack(values):
    if not values:
        return Q(0)
    if len(values) == 1:
        return values[0]
    mid = len(values)//2
    return pack(values[:mid]), pack(values[mid:])


def evaluator(s):
    names = ('true false two not and or implies eq ite roundBool pair p0 p1 '
             'toRat ratAdd ratSub ratMul ratDiv ratNeg ratMin ratMax ratPos '
             'intNeg intAdd intMul intSquare').split()
    primitive = {s.names[n]: n for n in names if n in s.names}

    @cache
    def value(symbol, x, y):
        if symbol < 2:
            return (x, y)[symbol]
        name = primitive.get(symbol)
        if name == 'true': return Q(1)
        if name == 'false': return Q(0)
        if name == 'two': return Q(2)
        if name == 'not': return Q(not x)
        if name == 'and': return Q(bool(x) and bool(y))
        if name == 'or': return Q(bool(x) or bool(y))
        if name == 'implies': return Q(not x or bool(y))
        if name == 'eq': return Q(x == y)
        if name == 'ite': return y[0] if x else y[1]
        if name == 'roundBool': return Q(bool(x))
        if name == 'pair': return x, y
        if name == 'p0': return x[0] if isinstance(x, tuple) else Q(0)
        if name == 'p1': return x[1] if isinstance(x, tuple) else Q(0)
        if name == 'toRat': return x if isinstance(x, Q) else Q(0)
        if name in ('ratAdd', 'intAdd'): return x+y
        if name == 'ratSub': return x-y
        if name in ('ratMul', 'intMul'): return x*y
        if name == 'intSquare': return x*x
        if name == 'ratDiv': return x/y if y else Q(0)
        if name in ('ratNeg', 'intNeg'): return -x
        if name == 'ratPos': return max(Q(0), x)
        if name == 'ratMin': return min(x, y)
        if name == 'ratMax': return max(x, y)
        f, a, b = s.defs[symbol]
        return value(f, value(a, x, y), value(b, x, y))

    def evaluate(symbol, values):
        mid = (len(values)+1)//2
        return value(symbol, pack(values[:mid]), pack(values[mid:]))
    return evaluate


cases = [
    ('bb', '(assert (= (ite p p q) (or p q)))', lambda p,q: (p if p else q) == (p or q)),
    ('rr', '(assert (<= (+ x y 1 2) (- x y 3)))', lambda x,y: x+y+3 <= x-y-3),
    ('rr', '(assert (< x y 2))', lambda x,y: x<y<2),
    ('rr', '(assert (>= x y -1))', None),  # signed tokens are not SMT numerals
    ('rr', '(assert (distinct x y 2))', lambda x,y: len({x,y,Q(2)})==3),
    ('rb', '(assert (<= (/ (+ x 1) 2 3) (ite p 0 1)))', lambda x,p: (x+1)/6 <= (0 if p else 1)),
    ('rr', '(assert (= (* 2 3 x) (+ y (- x))))', lambda x,y: 6*x==y-x),
    ('rr', '(assert (<= (* (/ 2 3) x) (- 0.20)))', lambda x,y: Q(2,3)*x<=Q(-1,5)),
    ('bbb', '(assert (=> p q r)) (assert (xor p q r))', lambda p,q,r: (not p or not q or r) and bool(p)^bool(q)^bool(r)),
    ('bb', '(assert (let ((p q) (q p)) (=> p q)))', lambda p,q: not q or p),
    ('rr', '(assert (or (and (>= x 1) (<= x 0)) (and (>= y 1) (<= y 0))))', lambda x,y: (x>=1 and x<=0) or (y>=1 and y<=0)),
    ('', '', lambda: True),
]

with tempfile.TemporaryDirectory(prefix='micromath-lra-') as tmp:
    root = Path(tmp)
    base = root/'base.umd'
    run('./build-axioms', '--fragment', 'finitary', base)
    original = Snapshot(base.read_bytes())
    assert b'Usage:' in run('./smt/build-lra-challenge', '-h').stdout
    for index, (sorts, body, expected) in enumerate(cases):
        real = iter('xyz'); boolean = iter('pqr')
        names = [next(boolean if s=='b' else real) for s in sorts]
        declarations = ''.join(f'(declare-const {n} {"Bool" if s=="b" else "Real"})' for n,s in zip(names,sorts))
        source = f'(set-logic QF_LRA){declarations}{body}(check-sat)'.encode()
        path, cnf = root/'challenge.umd', root/'problem.cnf'
        result = run('./smt/build-lra-challenge', base, '-', path, '--cnf', cnf, data=source, ok=expected is not None)
        if expected is None: continue
        snap = Snapshot(path.read_bytes())
        assert snap.bodies[:len(original.bodies)] == original.bodies
        extra = snap.bodies[len(original.bodies):]
        assert len(extra) == snap.last-original.last
        assert all(out>max(f,a,b) for out,f,a,b in extra)
        evaluate = evaluator(snap)
        variables = [snap.ids[f'smt.lra.1.variable.{i+1}'] for i in range(len(sorts))]
        # Library definitions precede the first problem-specific input alias.
        # A projection or coercion can reuse a term already in the library.
        library_last = max(v for key, v in snap.ids.items() if key.startswith('definition.'))
        assert all(v > library_last for v in variables)
        assert all(snap.names[name] <= library_last for name in
                   ('toRat', 'ratNeg', 'ratAdd', 'ratSub', 'ratMul', 'ratInv',
                    'ratDiv', 'ratPos', 'ratMin', 'ratMax', 'ratLe', 'ratLess', 'intSquare'))
        # Fresh aliases and exactly one sort coercion at each input definition.
        for s, v in zip(sorts, variables):
            f, a, b = snap.defs[v]; assert f==0 and a==b
            f, _, _ = snap.defs[a]; assert f==snap.names['roundBool' if s=='b' else 'toRat']
        rows = [[int(lit) for lit in line.split()[:-1]] for line in cnf.read_text().splitlines() if line and line[0] not in 'cp']
        atoms = {int(k.rsplit('.',1)[1]): v for k,v in snap.ids.items() if k.startswith('smt.lra.1.atom.')}
        globals_ = [v for k,v in snap.ids.items() if k.startswith('smt.lra.1.global-clause.')]
        for values in product(*([Q(0),Q(1)] if s=='b' else [Q(-1),Q(0),Q(1,2),Q(2)] for s in sorts)):
            for v, want in zip(variables, values): assert evaluate(v, values)==want
            truth = bool(expected(*values))
            assert bool(evaluate(snap.names['assertions'], values))==truth
            assert bool(evaluate(snap.names['challenge'], values))!=truth
            assert all(evaluate(v, values) for v in globals_)
            assert bool(evaluate(snap.names['cnf'], values))==truth
            assignment = {i: bool(evaluate(v, values)) for i,v in atoms.items()}
            assert all(any(assignment[abs(lit)]==(lit>0) for lit in row) for row in rows)==truth
        shown = run('./print-dump', path)
        assert not shown.stderr, shown.stderr
        # Rebuilding from the same foundation is deterministic.
        assert run('./smt/build-lra-challenge', base, '-', '-', data=source).stdout == path.read_bytes()
        # Loading a developed definition library adds no duplicate dependencies.
        second = run('./smt/build-lra-challenge', path, '-', '-', data=source).stdout
        twice = Snapshot(second)
        for key,v in snap.ids.items():
            if key.startswith('definition.'): assert twice.ids[key]==v
        assert twice.bodies[:len(snap.bodies)]==snap.bodies
        if index==7:
            assert all(op in snap.infix for op in (' + ', ' * ', ' / ', ' <= '))
    for denominator in ('0', '0.0', '(- 0)', '(- 1 1)', 'x'):
        source = f'(set-logic QF_LRA)(declare-const x Real)(assert (= (/ 1 {denominator}) 1))'.encode()
        error = run('./smt/build-lra-challenge', base, '-', root/'bad.umd', data=source, ok=False).stderr
        assert b'division' in error
    for term in ('(* x x)', '(and x true)', '(< true 1)', '(+ 1)', '(foo x)'):
        source = f'(set-logic QF_LRA)(declare-const x Real)(assert {term})'.encode()
        run('./smt/build-lra-challenge', base, '-', root/'bad.umd', data=source, ok=False)
    for text in ('(assert p)(declare-const p Bool)', '(check-sat)(check-sat)', '(push 1)', '(declare-fun f (Real) Real)'):
        run('./smt/build-lra-challenge', base, '-', root/'bad.umd', data=f'(set-logic QF_LRA){text}'.encode(), ok=False)
    # Producer fixtures are optional local inputs, not a test dependency.
    for path in sorted(Path('smt/lra-starter/inputs').glob('*.smt2')):
        run('./smt/build-lra-challenge', base, path, root/'starter.umd')
print('LRA encoding: source semantics, sorted inputs, Tseitin clauses, snapshots, and rejection tests passed')
