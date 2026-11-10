"""Independent miniature dumps exercise presentation, including capture avoidance."""
import struct
import subprocess


def u64(n):
    return struct.pack('<Q', n)


def table(entries):
    return u64(len(entries)) + b''.join(u64(s) + u64(len(t)) + t for s, t in entries)


MODES = {
    'kernel': ['--kernel'],
    'checker': ['--checker'],
    'named': ['--named'],
    'expanded': ['--named', '--terms', 'expanded'],
    'infix': ['--named', '--names', 'infix', '--terms', 'expanded'],
    'projections': ['--sat', '--no-omit-true'],
    'arity': ['--sat', '--terms', 'arity', '--no-omit-true'],
    'context': ['--sat', '--terms', 'context', '--no-omit-true'],
    'fullcontext': ['--math', '--terms', 'fullcontext', '--no-numbers', '--no-omit-true'],
    'math': ['--math'],
}


class Dump:
    def __init__(self):
        self.names, self.syntax, self.infix, self.bodies = [], [], [], []
        self.last = 1

    def atom(self, name, arity=2, binds=0, op=None):
        self.last += 1
        s = self.last
        self.names.append((s, name.encode()))
        self.syntax.append((s, arity, binds))
        if op:
            self.infix.append((s, op.encode()))
        return s

    def term(self, f, x, y=None, name=None):
        self.last += 1
        s = self.last
        self.bodies.append((s, f, x, x if y is None else y))
        if name:
            self.names.append((s, name.encode()))
        return s

    def bytes(self):
        return (b'MiMATH\0\3' + u64(self.last) + u64(len(self.bodies))
                + b''.join(struct.pack('<4Q', *b) for b in self.bodies)
                + table(self.names) + table(self.infix) + u64(0)
                + u64(len(self.syntax)) + b''.join(struct.pack('<QBB', *a) for a in self.syntax))

    def print(self, mode="fullcontext", *overrides):
        p = subprocess.run(['./print-dump', *MODES[mode], *overrides, '-'], input=self.bytes(), capture_output=True)
        assert p.returncode == 0, p.stderr
        return p.stdout.decode(), p.stderr.decode()


d = Dump()
p0, p1 = d.atom('p0', 1), d.atom('p1', 1)
f = d.atom('f')
t = d.atom('true', 0)
d.term(f, 0, 1, 'challenge')
raw, warnings = d.print('kernel')
assert raw == f's{d.last} = s{f} X Y\nlast symbol: s{d.last}\n' and not warnings
assert d.print('checker')[0] == f'challenge = s{f} X Y\n'
assert d.print('named')[0] == 'declare f\ndef challenge = f X Y\n'
assert d.print('expanded')[0] == 'declare f\ndef challenge = f\n'
assert d.print('arity')[0] == 'declare (f X Y)\ndef (challenge X Y) = f X Y\n'
# Multiple IDs assigned a checker role must warn, not fail, outside the kernel preset.
d.atom('true', 0)
for mode in list(MODES)[1:9]:
    assert 'multiple symbols named true' in d.print(mode)[1]
assert not d.print('kernel')[1]
# A metadata-only future reference must also be checked, without inventing an allocation.
d.syntax.append((2**64-1, 0, 0))
assert 's18446744073709551615' in d.print('checker')[1]
assert not d.print('kernel')[1]


# All duplicate spellings warn once, regardless of checker role. The index
# sorts names and IDs without changing the supplied metadata or rendering.
d = Dump()
a = d.atom('same')
b = d.atom('true', 0)
c = d.atom('same')
e = d.atom('true', 0)
f = d.atom('same')
d.term(a, c, f, 'answer')
d.names.reverse()
for mode in list(MODES)[1:9]:
    printed, warnings = d.print(mode)
    assert warnings == (f'warning: reserved name true ignored for s{e}\n'
                        f'warning: reserved name true ignored for s{b}\n'
                        f'Warning: multiple symbols named same: s{a} s{c} s{f}\n'
                        f'Warning: multiple symbols named true: s{b} s{e}\n'), warnings
    assert printed
assert not d.print('kernel')[1]
assert 'def answer = same same same\n' in d.print('named')[0]


# Reserve all generated binder/projection names, not just particular examples.
for name in ('b0', 'b42', 'b007', 'bvar0_010', 'b2_010', 'b007_1', 'X0', 'X010', 'Y1', 'Y11001', 's123'):
    d = Dump()
    d.atom(name)
    for mode in ('checker', 'fullcontext'):
        p = subprocess.run(['./print-dump', *MODES[mode], '-'], input=d.bytes(), capture_output=True)
        assert p.returncode and not p.stdout and b'reserved' in p.stderr, (name, p.stderr)
    assert not d.print('kernel')[1]
for name in ('b', 'b42tail', 'X2', 'Y012', 'X010tail', 's123tail'):
    d = Dump()
    d.atom(name)
    assert not d.print()[1]

# Validate UTF-8 independently of the locale. Valid scalar boundaries and
# non-ASCII operators survive byte-for-byte; malformed sequences fail early.
valid_operators = [' ∈ ', ' ⊆ ', ' 😀 ', '\u0080', '\u07ff', '\u0800',
                   '\ud7ff', '\ue000', '\uffff', '\U00010000', '\U0010ffff']
invalid_operators = [b'\x80', b'\xc0\x80', b'\xc1\xbf', b'\xc2', b'\xc2A',
                     b'\xe0\x80\x80', b'\xe2\x88', b'\xed\xa0\x80', b'\xed\xbf\xbf',
                     b'\xf0\x80\x80\x80', b'\xf0\x90\x80', b'\xf4\x90\x80\x80',
                     b'\xf5\x80\x80\x80', b'\xf8', b'\xff']
for operator in [s.encode() for s in valid_operators] + invalid_operators:
    d = Dump()
    f = d.atom('f')
    d.infix.append((f, operator))
    d.term(f, 0, 1, 'answer')
    p = subprocess.run(['./print-dump', '--named', '--names', 'infix', '--terms', 'expanded', '-'], input=d.bytes(), capture_output=True)
    if operator in invalid_operators:
        assert p.returncode and not p.stdout and b'valid UTF-8' in p.stderr, (operator, p.stderr)
        assert not d.print('expanded')[1]  # Prefix printing does not use operator text.
    else:
        assert p.returncode == 0 and not p.stderr and operator in p.stdout, (operator, p.stderr)


def setup():
    d = Dump()
    p0, p1 = d.atom('p0', 1), d.atom('p1', 1)
    and_ = d.atom('and', op=' && ')
    not_ = d.atom('not', 1)
    false = d.atom('false', 0)
    all_ = d.atom('all', 1, 1)
    lift = d.atom('ctxLift', 1)
    bvar = d.atom('bvar0', 0)
    let = d.atom('let', 2, 2)
    u, v = d.atom('u', 0), d.atom('v', 0)
    return d, p0, p1, and_, not_, false, all_, lift, bvar, let, u, v


d, p0, p1, and_, not_, false, all_, lift, bvar, let, u, v = setup()
x10 = d.term(p0, p1)
y0, y1 = d.term(p0, 1), d.term(p1, 1)
d.term(and_, x10, d.term(and_, y0, y1), 'answer')
assert ' = (X10 && (Y0 && Y1))\n' in d.print('projections')[0]
# Binary repeated operands survive, unary second operands and constant operands disappear.
d.term(and_, 0, 0, 'repeated')
d.term(not_, 0, 1, 'unary')
d.term(false, 0, 1, 'constant')
d.bodies += [(not_, not_, 0, 0), (false, false, 1, 1)]
six = d.print('arity')[0]
assert ' = (X && X)\n' in six and ' = not X\n' in six and ' = false\n' in six
assert 'axiom (not X Y) doesn\'t depend on Y\n' in six
assert 'axiom (false X Y) doesn\'t depend on X\n' in six

# Binders reset their spelling for independent sibling arguments. Lifting
# removes exactly one context, and an empty context keeps ctxLift explicit.
d, p0, p1, and_, not_, false, all_, lift, bvar, let, u, v = setup()
d.term(all_, d.term(and_, bvar, d.term(lift, 0)), name='bound')
d.term(lift, 0, name='unboundLift')
s = d.print('context')[0]
assert ' = all (b0. b0 && X)\n' in s, s
assert ' = ctxLift X\n' in s

# Composition supplies a new environment on the left. Reset both binder
# depth and substituted values there, in prefix as well as infix notation.
for op in (None, ' ** '):
    d, p0, p1, and_, not_, false, all_, lift, bvar, let, u, v = setup()
    comp = d.atom('ctxComp', op=op)
    d.term(all_, d.term(comp, 0, 1), name='composed')
    d.term(all_, d.term(comp, d.term(lift, bvar), bvar), name='lifted')
    d.term(all_, d.term(comp, d.term(all_, 0), 1), name='nested')
    for mode in ('context', 'fullcontext'):
        printed = d.print(mode)[0]
        if op:
            assert ' = all (b0. X ** (Y b0))\n' in printed, printed
            assert ' = all (b0. (ctxLift bvar0) ** b0)\n' in printed, printed
            assert ' = all (b0. (all (b0. X b0)) ** (Y b0))\n' in printed, printed
        else:
            assert ' = all (b0. ctxComp X (Y b0))\n' in printed, printed
            assert ' = all (b0. ctxComp (ctxLift bvar0) b0)\n' in printed, printed
            assert ' = all (b0. ctxComp (all (b0. X b0)) (Y b0))\n' in printed, printed

# Consecutive let substitutions append their values to the free variable's
# current arguments, preserving the projection suffix and outer binder.
d, p0, p1, and_, not_, false, all_, lift, bvar, let, u, v = setup()
x10 = d.term(p0, p1)
inner = d.term(let, v, x10)
outer = d.term(let, u, inner)
d.term(all_, outer, name='substitution')
assert ' = all (b0. X10 b0 u v)\n' in d.print('fullcontext')[0], d.print('fullcontext')
assert 'let u (b1. let v (b2. X10 b0 b1 b2))' in d.print('context')[0], d.print('context')
# Values are interpreted in their original context, not the extended body.
d.term(all_, d.term(let, bvar, d.term(let, bvar, 0)), name='capture')
assert ' = all (b0. X b0 b0 b0)\n' in d.print('fullcontext')[0], d.print('fullcontext')
# A let with a non-variable body gets assignment notation.
d.term(all_, d.term(let, u, d.term(and_, bvar, d.term(lift, 0))), name='assignment')
assert ' = all (b0. let b1 := u; b1 && (X b0))\n' in d.print('fullcontext')[0], d.print('fullcontext')
# Function-position projection paths remain visibly separated from arguments.
d.term(x10, u, v, 'higherOrder')
assert ' = (X10) u v\n' in d.print('fullcontext')[0], d.print('fullcontext')
# A nested let value containing a quantifier must not inherit a substitution
# removed by ctxLift. An omitted outer substitution should stay omitted.
scoped_value = d.term(all_, 0)
spine = d.term(lift, d.term(let, scoped_value, 0))
d.term(let, u, spine, 'liftSubstitution')
assert ' = (X (all (b0. X b0)))\n' in d.print('fullcontext')[0], d.print('fullcontext')

# Declarations use standalone term rendering, and occur once, immediately
# before the equation that first exposes the name. Unused metadata is silent.
d, p0, p1, and_, not_, false, all_, lift, bvar, let, u, v = setup()
d.term(all_, d.term(and_, bvar, d.term(lift, 0)), name='bound')
assert d.print('context')[0] == (
    'declare (all (b0. X b0))\n'
    'declare (X && Y)\n'
    'def (bound X Y) = all (b0. b0 && X)\n')
d.term(not_, u, v, 'unary')
d.term(false, u, v, 'constant')
d.term(not_, u, v, 'again')
assert d.print('context')[0].splitlines()[3:] == [
    'declare (not X)', 'declare u', 'def (unary X Y) = not u',
    'declare false', 'def (constant X Y) = false',
    'def (again X Y) = not u']
assert 'declare v\n' in d.print('projections')[0]  # Visible before arity hints apply.

# A definition on a later line does not suppress a declaration at first use.
d = Dump()
f, g = d.atom('f'), d.atom('g')
d.bodies = [(f, g, 0, 1), (g, f, 0, 1), (f, g, 0, 1)]
assert d.print('expanded')[0] == (
    'declare f\ndeclare g\naxiom f = g\n'
    'def g = f\naxiom f = g\n')

# A rendered independence equation exposes its head; its declaration still
# follows ordinary arity rules rather than the special equation notation.
d = Dump()
f = d.atom('f', 1)
d.bodies = [(f, f, 0, 0)]
assert d.print('arity')[0] == "declare (f X)\naxiom (f X Y) doesn't depend on Y\n"

# Collapsed variable-body lets do not expose let or invent declarations for
# projected variables; an ordinary let does expose it, using standalone form.
d, p0, p1, and_, not_, false, all_, lift, bvar, let, u, v = setup()
d.term(let, u, 0, 'applied')
d.term(let, v, d.term(and_, bvar, 0), 'assigned')
assert d.print('fullcontext')[0] == (
    'declare u\ndef (applied X Y) = (X u)\n'
    'declare (Y X)\ndeclare v\ndeclare (X && Y)\n'
    'def (assigned X Y) = let b0 := v; b0 && (X b0)\n')

# Definition heads preserve let's name, using assignment notation in fullcontext mode
# while ordinary variable-body uses still collapse to application.
d = Dump()
f = d.atom('f')
let = d.term(f, 0, 1, 'let')
d.syntax.append((let, 2, 2))
d.term(let, 0, 1, 'use')
assert d.print('context')[0] == (
    'declare (f X Y)\ndef (let X (b0. Y b0)) = f X Y\n'
    'def (use X Y) = let X (b0. Y b0)\n')
assert d.print('fullcontext')[0] == (
    'declare (f X Y)\ndef (let b0 := X; Y b0) = f X Y\n'
    'def (use X Y) = (Y X)\n')

# Level 8 interprets only known context maps. Level 7 displays them explicitly.
d, p0, p1, and_, not_, false, all_, lift, bvar, let, u, v = setup()
comp = d.atom('ctxComp', op=' ** ')
identity, tail, keep = d.atom('ctxId', 0), d.atom('ctxTail', 0), d.atom('ctxKeep', 1)


def under(body, count):
    for _ in range(count):
        body = d.term(all_, body)
    return body


erase = d.term(keep, tail)
d.term(all_, under(d.term(comp, 0, erase), 1), name='eraseOlder')
assert ' = all (b0. all (b1. X b1))\n' in d.print('fullcontext')[0], d.print('fullcontext')
assert ' = all (b0. all (b1. X ** (ctxKeep ctxTail)))\n' in d.print('context')[0], d.print('context')
erase_two = d.term(keep, d.term(keep, d.term(comp, tail, tail)))
d.term(all_, under(d.term(comp, 0, erase_two), 3), name='eraseTwoOlder')
assert ' = all (b0. all (b1. all (b2. all (b3. X b2 b3))))\n' in d.print('fullcontext')[0], d.print('fullcontext')

# Exhaust all keep/drop patterns on four entries, preserving their original
# names and order. Each map contains just a linear number of constructions.
for mask in range(16):
    mapping = identity
    for i in range(4):
        mapping = d.term(keep, mapping) if mask & (1 << i) else d.term(comp, mapping, tail)
    d.term(all_, under(d.term(comp, 0, mapping), 3), name=f'selection{mask}')
    args = ''.join(f' b{i}' for i in range(4) if mask & (1 << i))
    expected = f'def (selection{mask} X Y) = all (b0. all (b1. all (b2. all (b3. X{args}))))\n'
    assert expected in d.print('fullcontext')[0], (mask, d.print('fullcontext'))

# Composition runs right-to-left; reversing these two maps changes the result.
d.term(all_, under(d.term(comp, 0, d.term(comp, erase, tail)), 2), name='rightFirst')
d.term(all_, under(d.term(comp, 0, d.term(comp, tail, erase)), 2), name='reverseOrder')
s = d.print('fullcontext')[0]
assert 'def (rightFirst X Y) = all (b0. all (b1. all (b2. X b1)))\n' in s, s
assert 'def (reverseOrder X Y) = all (b0. all (b1. all (b2. X b0)))\n' in s, s

# Non-variable bodies use the selected stack too. A new binder must not reuse
# b1 merely because erasure shortened the stack to one entry.
body = d.term(and_, bvar, d.term(lift, 0))
d.term(all_, under(d.term(comp, body, erase), 1), name='mappedBody')
d.term(all_, under(d.term(comp, d.term(all_, 0), erase), 1), name='freshBinder')
s = d.print('fullcontext')[0]
assert 'def (mappedBody X Y) = all (b0. all (b1. b1 && X))\n' in s, s
assert 'def (freshBinder X Y) = all (b0. all (b1. all (b2. X b1 b2)))\n' in s, s

# Explicit ctxKeep arguments describe the older environment, so they reset
# their context even in basic context mode (including nested binders in the argument).
d.term(all_, d.term(keep, 0), name='explicitKeep')
d.term(all_, d.term(keep, d.term(all_, 0)), name='explicitKeepBinder')
for mode in ('context', 'fullcontext'):
    s = d.print(mode)[0]
    assert 'def (explicitKeep X Y) = all (b0. ctxKeep X)\n' in s, s
    assert 'def (explicitKeepBinder X Y) = all (b0. ctxKeep (all (b0. X b0)))\n' in s, s

# Substitutions retain their original scopes, even when those entries are
# subsequently erased. Here u=b0 and v=b1, then both old entries are dropped.
x10 = d.term(p0, p1)
mapped = d.term(comp, x10, erase_two)
applied = d.term(let, d.term(lift, bvar), d.term(let, d.term(lift, bvar), mapped))
d.term(all_, under(applied, 1), name='eraseAfterLet')
s = d.print('fullcontext')[0]
assert 'def (eraseAfterLet X Y) = all (b0. all (b1. X10 b0 b1))\n' in s, s
assert 'let' in next(line for line in d.print('context')[0].splitlines() if line.startswith('def (eraseAfterLet'))
# Also handle ordinary values and a let introduced after erasure.
applied = d.term(let, u, d.term(let, v, d.term(comp, 0, erase_two)))
d.term(all_, under(applied, 1), name='valuesAfterErasure')
d.term(all_, under(d.term(comp, d.term(let, u, 0), erase), 1), name='letAfterErasure')
s = d.print('fullcontext')[0]
assert 'def (valuesAfterErasure X Y) = all (b0. all (b1. X u v))\n' in s, s
assert 'def (letAfterErasure X Y) = all (b0. all (b1. X b1 u))\n' in s, s

# Unknown maps, named definitions, and maps reaching below the known stack
# retain explicit composition. A failed dry run must not hide the outer let.
named_map = d.term(keep, tail, name='opaqueMap')
too_deep = d.term(comp, tail, tail)
bad_keep = d.term(keep, too_deep)
for name, mapping in [('unknownMap', u), ('namedMap', named_map),
                      ('tooDeep', too_deep), ('failedKeep', bad_keep)]:
    d.term(all_, d.term(comp, 0, mapping), name=name)
    line = next(line for line in d.print('fullcontext')[0].splitlines() if line.startswith(f'def ({name} '))
    assert ' ** ' in line and 'X ** ' in line, line
d.term(let, u, d.term(comp, 0, too_deep), name='failedLetMap')
assert 'def (failedLetMap X Y) = let b0 := u; X ** (ctxTail ** ctxTail)\n' in d.print('fullcontext')[0], d.print('fullcontext')
d.term(comp, 0, identity, name='identityMap')
assert 'def (identityMap X Y) = X\n' in d.print('fullcontext')[0], d.print('fullcontext')
# Low-level environment objects must not lose a composition merely because
# their standalone tokens do not show context arguments. No pair eta is used.
d.term(all_, d.term(comp, identity, tail), name='environmentObject')
d.term(all_, d.term(comp, d.term(and_, 0, identity), tail), name='environmentInBody')
d.term(comp, 0, d.term(keep, identity), name='unknownPair')
s = d.print('fullcontext')[0]
assert 'def (environmentObject X Y) = all (b0. ctxId ** ctxTail)\n' in s, s
assert 'def (environmentInBody X Y) = all (b0. (X && ctxId) ** ctxTail)\n' in s, s
assert 'def (unknownPair X Y) = (X ** (ctxKeep ctxId))\n' in s, s
# Conservatively explicit nested compositions must also keep their let.
nested = d.term(comp, d.term(comp, 0, identity), identity)
d.term(let, u, nested, name='explicitNested')
assert 'def (explicitNested X Y) = let b0 := u;' in d.print('fullcontext')[0], d.print('fullcontext')
# All symbol IDs, including the maximum future ID, remain genuine values.
d.term(let, 2**64-1, 0, name='futureValue')
printed, warnings = d.print('fullcontext')
assert ' = (X s18446744073709551615)\n' in printed, printed
assert 'symbols above kernel last_const' in warnings, warnings

# Missing truth metadata must not turn UINT64_MAX into the truth role with numeral interpretation.
extra = Dump()
f = extra.atom('f')
extra.bodies.append((2**64-1, 2**64-1, 0, 1))
printed, warnings = extra.print('math')
assert 'axiom s18446744073709551615 = s18446744073709551615 X Y\n' in printed, printed
assert 'symbols above kernel last_const' in warnings

# Independent options: metadata names remain expansion boundaries even when
# their labels are hidden, and presets cannot undo explicit settings.
d = Dump()
f = d.atom('f')
a = d.term(f, 0, 0, 'a')
d.term(f, a, a, 'answer')
hidden = d.print('expanded', '--names=none')[0]
assert f'declare s{f}\ndef s{a} = s{f} X\n' in hidden, hidden
assert f'= s{f} s{a}\n' in hidden, hidden
assert d.print('expanded', '--names=none', '--math')[0] == hidden
assert d.print('math', '--terms=expanded', '--names=none')[0] == hidden

# Suppressing true's left side does not require numerals and must not hide
# the defining equation of true itself.
d = Dump()
f = d.atom('f')
t = d.term(f, 0, 1, 'true')
d.bodies.append((t, f, 0, 0))
s = d.print('expanded', '--omit-true')[0]
assert 'def true = f\n' in s and s.endswith('axiom f X\n'), s
assert 'axiom true = f X\n' in d.print('expanded')[0]
assert 'def 1 = f\n' in d.print('expanded', '--numbers', '--omit-true')[0]

# Infix is independent of expansion, and raw calls always keep both operands.
d = Dump()
f = d.atom('f', op=' + ')
d.term(f, 0, 0, 'answer')
assert d.print('kernel', '--names=infix')[0] == 'answer = (X + X)\n'

# Local projection suffixes work without binders and preserve the actual
# binder identity or assigned value when context processing is enabled.
d, p0, p1, and_, not_, false, all_, lift, bvar, let, u, v = setup()
a = d.term(p0, d.term(p1, d.term(p0, bvar)))
d.term(not_, a, name='freeLocal')
d.term(all_, d.term(all_, d.term(all_, a)), name='boundLocal')
d.term(let, 0, a, name='assignedLocal')
d.term(let, d.term(and_, u, v), a, name='assignedCompound')
assert 'not bvar0_010\n' in d.print('projections')[0]
assert 'all (b0. all (b1. all (b2. b2_010)))\n' in d.print('context')[0]
s = d.print('fullcontext')[0]
assert 'def (assignedLocal X Y) = X010\n' in s, s
assert '= (p0 (p1 (p0 (u && v))))\n' in s, s
s = d.print('context', '--no-projections')[0]
assert 'b2_010' not in s and 'p0 (p1 (p0 b2))' in s, s

# Invalid combinations are rejected before opening the input.
for args in [('--names', 'bogus'), ('--terms', 'bogus'), ('--bogus',), ('--preset', 'math'),
             ('--terms', 'raw', '--omit-true')]:
    p = subprocess.run(['./print-dump', *args, 'does-not-exist'], capture_output=True)
    assert p.returncode and not p.stdout and b'does-not-exist' not in p.stderr

for program in ('./print-dump', './build-axioms'):
    a = subprocess.run([program, '-h'], capture_output=True)
    b = subprocess.run([program, '--help'], capture_output=True)
    assert a.returncode == b.returncode == 0 and a.stdout == b.stdout and not a.stderr
assert subprocess.run(['./build-axioms', '--fragment', 'bool', '-h'], capture_output=True).returncode == 0
for value in ('-1', '10', '1x', '01', ''):
    p = subprocess.run(['./print-dump', '-l', value, '-'], input=d.bytes(), capture_output=True)
    assert p.returncode and not p.stdout
print('Printer options, syntax metadata, warnings, binders, context erasures and let scopes passed.')

# Kernel mode lists all slots through the last nonempty slot, including slot 0.
d = Dump()
d.bodies = [(0, 0, 0, 0), (1, 1, 0, 1), (0, 0, 0, 0), (0, 0, 0, 1)]
assert d.print('kernel')[0] == 'X = X X X\nY = Y X Y\nX = X X X\nX = X X Y\nlast symbol: s1\n', repr(d.print('kernel')[0])
