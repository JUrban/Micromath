#!/usr/bin/python

import struct

last_const = -1
thms = []

appCache = dict()

class Term:
    def __init__(self, i = None):
        global last_const
        last_const += 1
        assert i in (None, last_const), "Term index mismatch"
        self.idx = last_const
    def __call__(self, x, y = None):
        if x.idx == 0 and (y is None or y.idx == 1): return self
        elif y is None: y = x
        res = appCache.get((self.idx, x.idx, y.idx))
        if res is None:
            res = Term()
            thms.append((res.idx, self.idx, x.idx, y.idx))
            appCache[self.idx, x.idx, y.idx] = res
        return res

    def __or__(self, other):
        return lor(self, other)
    def __and__(self, other):
        return land(self, other)
    def __rshift__(self, other):
        return impl(self, other)
    def __mul__(self, other):
        return ctxComp(self, other)
    def __eq__(self, other):
        return eq(self, other)

# kernel init
X = Term(0)
Y = Term(1)

# axiomatically assert that t1 == t2
def axiom(t1, t2):
    global last_const
    # if t2 was just defined, cancel the definition, and insert t1 as equal to t2's body
    if t1.idx != t2.idx and thms:
        out,f,x,y = thms[-1]
        if last_const == out and t2.idx == out and out not in (f,x,y) and all(
                out not in thm for thm in thms[:-1]):
            thms[-1] = (t1.idx, f,x,y)
            appCache[f,x,y] = t1
            t2.idx = t1.idx
            last_const -= 1
            return
    thms.append((t1.idx, t2.idx, X.idx, Y.idx))

def ax_unary(t):
    axiom(t(X,Y),t(X,X))
def ax_constant(t):
    ax_unary(t)
    axiom(t(X,Y),t(Y,Y))

# boolean axioms
lnot = Term()
land = Term() # X & Y
pair = Term()
p0 = Term()
p1 = Term()
axiom(X, lnot(lnot(X))) # double negation elimination
ax_unary(p0)
ax_unary(p1)
axiom(X, p0(pair(X,Y))) # pair elimination
axiom(Y, p1(pair(X,Y)))
false = (lnot(X) & X)
axiom(false(X,Y), false(Y,Y)) # false is a constant
true = lnot(false)
lor = lnot(lnot(X) & lnot(Y)) # X | Y
impl = (lnot(X) | Y)
axiom(X & Y, Y & X) # and commutativity
axiom(X, X & true)
axiom((p0 & p1) & Y, p0 & (p1 & Y)) # and associativity
axiom(p0 & (p1 | Y), (p0 & p1) | (p0 & Y)) # and / or distributivity

# context axioms
ctxId = Term()
ctxComp = Term() # X * Y
ax_constant(ctxId)
axiom(X, ctxId * X) # monoid laws for context
axiom(X, X * ctxId)
axiom((p0 * p1) * Y, p0 * (p1 * Y))

def ax_ctx_propagation_1(t): # context propagation for unary first-order functions
    axiom(t(X) * Y, t(X * Y))
def ax_ctx_propagation_2(t): # context propagation for binary first-order functions
    axiom(t(p0, p1) * Y, t(p0 * Y, p1 * Y))

ax_ctx_propagation_1(lnot)
ax_ctx_propagation_2(X & Y)
ax_ctx_propagation_2(pair)
ax_ctx_propagation_1(p0)
ax_ctx_propagation_1(p1)
bvar0 = p0(ctxId)
ctxTail = p1(ctxId)
ctxLift = X * ctxTail
let = (Y * pair(X, ctxId))

# ite & equality
ite = Term()
axiom(p0, ite(true, X)) # laws for ite & boolean operations
axiom(ite(lnot(X), Y), ite(X, pair(p1(Y),p0(Y))))
axiom(ite((p0 & p1), Y), ite(p0, pair(ite(p1, Y), p1(Y))))
roundBool = ite(X, pair(true, false))
def ax_prop(t): # given term is a proposition / predicate
    axiom(t, roundBool(t))
ax_ctx_propagation_2(ite)
axiom(let(ite(p0, p1),Y), ite(p0, pair(let(p0(p1), Y), let(p1(p1), Y)))) # ite congruence

eq = Term()  # X == Y
axiom(true, X == X)  # reflexivity / introduction
axiom(Y, ite(X == Y, pair(X,Y))) # equality elimination
ax_prop(X == Y)
ax_ctx_propagation_2(X == Y)

# quantifiers
choice = Term()
exists = roundBool(let(choice(X), X))
forall = lnot(exists(lnot(X)))
existsAnd = exists(X & Y)
allImpl = forall(X >> Y)
axiom(true, roundBool(let(X,Y)) >> exists(Y))  # exists introduction
axiom(choice(X) * Y, choice(X * pair(bvar0, ctxLift(Y)))) # higher-order context propagation
axiom(choice(X), choice(roundBool(X)))  # only depends on the truth value

# set theory
mem = Term() # X in Y
upair = Term()
iunion = Term()
powerset = Term()
ax_prop(mem)
ax_ctx_propagation_2(mem)
subset = allImpl(mem(bvar0, (ctxLift(X))), mem(bvar0, (ctxLift(Y))))
axiom(X == Y, subset(X,Y) & subset(Y,X)) # set extensionality
axiom(mem(Y, upair(p0,p1)), (Y == p0) | (Y == p1)) # upair definition
axiom(mem(Y, iunion(p0, p1)), existsAnd(mem(bvar0, ctxLift(p0)), mem(ctxLift(Y), p1))) # iunion definition
ax_unary(powerset)
axiom(subset, mem(X, powerset(Y))) # powerset definition
axiom(false, mem(X, false)) # emptyset (= false) definition
singleton = upair(X,X)
axiom(true, singleton(false)) # true = 1 = {0}, convenience
disjoint = lnot(existsAnd(mem(bvar0, ctxLift(X)), mem(bvar0, ctxLift(Y))))
# regularity
axiom(true, lnot(X == false) >> existsAnd(mem(bvar0, ctxLift(X)), disjoint(bvar0, ctxLift(X))))
bigunion = iunion(X, bvar0)
isTransitiveSet = subset(bigunion, X)
# every set is a subset of a transitive set, provable with infinity
axiom(true, existsAnd(subset(ctxLift(X), bvar0), isTransitiveSet(bvar0)))
image = iunion(X, singleton(Y))
union2 = bigunion(upair(X,Y))
two = upair(false, true)
cartProd = iunion(X, image(ctxLift(Y), pair(ctxLift(bvar0), bvar0)))

# universes
rawUniv = Term()
ax_unary(rawUniv)
ax_ctx_propagation_1(rawUniv)
UBD0 = cartProd(two, X)
UBD1 = union2(UBD0(X), singleton(pair(two, false)))
def encode_univ_num(n):
    if n == 0: return false
    base = encode_univ_num(n // 2)
    if n % 2 == 0: return UBD0(base)
    else: return UBD1(base)
isUnivBase = mem(X, encode_univ_num(999999))
axiom(true, isTransitiveSet(rawUniv(X)))
axiom(true, (mem(p0, rawUniv(Y)) & mem(p1, rawUniv(Y))) >> mem(pair(p0,p1), rawUniv(Y)))
axiom(true, (mem(p0, rawUniv(Y)) & mem(p1, rawUniv(Y))) >> mem(upair(p0,p1), rawUniv(Y)))
axiom(true, mem(Y, rawUniv(X)) >> mem(powerset(Y), rawUniv(X)))
axiom(true, (
    mem(p0, rawUniv(Y)) & allImpl(mem(bvar0, ctxLift(p0)), mem(p1, ctxLift(rawUniv(Y))))
) >> mem(iunion(p0, p1), rawUniv(Y)))

axiom(true, isUnivBase(X) >> lnot(rawUniv(X) == false))
axiom(true, ((isUnivBase(X) & isUnivBase(Y)) & (rawUniv(X) == rawUniv(Y))) >> (X == Y))

# Cantor-Bernstein challenge statement
relation = allImpl(mem(bvar0, ctxLift(X)), bvar0 == pair(p0(bvar0), p1(bvar0)))
function = relation(X) & allImpl(
    mem(p0(bvar0), ctxLift(X)) & mem(p1(bvar0), ctxLift(X)),
    (p0(p0(bvar0)) == p0(p1(bvar0))) >> (p1(p0(bvar0)) == p1(p1(bvar0)))
)
inverse = image(X, pair(p1(bvar0), p0(bvar0)))
injectiveFun = function(X) & function(inverse(X))
domain = image(X, p0(bvar0))
funImage = image(X, p1(bvar0))
challenge = (
    ( injectiveFun(X) & injectiveFun(Y) ) &
    ( subset(domain(X), funImage(Y)) & subset(domain(Y), funImage(X)) )
) >> existsAnd(
    injectiveFun(bvar0),
    (domain(bvar0) == ctxLift(domain(X))) &
    (funImage(bvar0) == ctxLift(domain(Y)))
)

def dump_challenge(bin_stream):
    header = b"MiMATH\x00\x04"
    bin_stream.write(header)
    bin_stream.write(struct.pack('<QQ', last_const, len(thms)))
    for thm in thms:
        bin_stream.write(struct.pack('<QQQQ', *thm))
    bin_stream.write(struct.pack('<QQQ', true.idx, false.idx, challenge.idx))
    bin_stream.write(struct.pack('<Q', 0))

if __name__ == "__main__":
    challenge_fname = "challenge.umd"
    with open(challenge_fname, 'wb') as bin_stream:
        dump_challenge(bin_stream)
    print(f"Saved to: {challenge_fname}")
