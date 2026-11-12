# Real and complex definitions and challenges

This contains the definitions, challenge catalogs and proof development. All
109 real and 48 complex challenges are proved and independently checked. The
detailed benchmark sections below record successive implementation milestones,
so earlier statements about unfinished work are historical.
The constructors add only kernel definitions. They do not load prover code,
introduce opaque symbols, or add axioms. Existing rational definitions remain
available without universes.

Build and inspect a challenge:

```sh
make build-axioms print-dump definitions/build-real-challenge definitions/build-complex-challenge
./build-axioms --universes 2 foundation.umd
./definitions/build-real-challenge --list
./definitions/build-real-challenge real-sup-least foundation.umd real-sup.umd
./print-dump --math real-sup.umd
./definitions/build-complex-challenge --list
./definitions/build-complex-challenge cpx-pair-roundtrip foundation.umd complex-pair.umd
./print-dump --math complex-pair.umd
```

Both builders accept `-` for either file. They also accept saved theories with
existing definitions and theorems; named definitions are reused on demand.
A positive finite universe count, `w`, or `V` is required. The public definition
getters check availability even on a metadata cache hit. Zero-universe and
finitary-only foundations fail before the output file is created.

## Cuts and the real representation

`rationalCut(q)` is `{r in rationals | ratLess(r,q)}`. The comparison uses
`toRat(q)`. A `dedekindCut` is a nonempty proper subset of `rationals`, closed
downwards and with no greatest member. `dedekindCuts` selects these from the
powerset of `rationals`.

`realEncode(D)` is:

* the unique rational `q` with `D = rationalCut(q)`, if one exists;
* `kuratowskiPair(rationals,D)` for a nonrational cut;
* zero if `D` is not a cut.

The first branch uses choice with a predicate specifying that unique rational.
There is no choice of representatives for irrational numbers. The general
challenge `set-tag-outside` states that `kuratowskiPair(A,x)` is not a member of
`A`; regularity will justify the separation from existing rational objects.

`real(X)` recognizes existing rationals and precisely those tagged nonrational
cuts. `toReal(X)` is `X` for reals and zero otherwise. `realCut(X)` decodes
`toReal(X)`, and `reals` is the image of `dedekindCuts` under `realEncode`.
Thus the intended inclusions preserve values literally, not through a separate
embedding function.

## Arithmetic and order

The approximation-set helpers name unions already used by the suprema:

* `realSumLowerSet(D,E)` is the union of the decoded rational sums over
  `D × E`.
* `realNegFamily(D)` is the image under rational negation of the rationals
  outside `D`. `realNegLowerSet(D)` is the union of their decoded cuts.
* `realProductLowerSet(D,E)` is the union of decoded cuts of zero and the
  positive rational products from `D × E`.
* `realInverseFamily(D)` consists of zero and the reciprocals of positive
  rational points outside `D`. `realInverseLowerSet(D)` is the union of
  their decoded cuts.

These are not separately selected arithmetic cuts. Their rational-witness
membership formulas are proved directly from their families and shared by
all arithmetic arguments.

Independent witnesses are quantified together using a logical pair. Nested
quantifiers remain only where one quantifier depends on another.

`realAdd(x,y)` is the indexed supremum of rational sums over
`cartProd(realCut(x),realCut(y))`.
`realNeg(x) = realSup(realNegFamily(realCut(x)))`.
`realMin(x,y) = realNeg(realMax(realNeg(x),realNeg(y)))`.
`realMax(x,y) = realSup(upair(toReal(x),toReal(y)))`. Maximum is established before minimum. Minimum inherits its
lattice laws by negation duality; the converse maximum/minimum duality is
also proved.
`realPos(x) = realMax(x,0)`. Multiplication uses positive parts:

```
x*y = x+*y+ + (-x)+*(-y)+ - (x+*(-y)+ + (-x)+*y+)
```

Here `realPositiveMul(x,y)` is the supremum of zero together with all
`ratMul(u,v)` where `u` and `v` are strictly positive members of
`realCut(realPos(x))` and `realCut(realPos(y))`, respectively. Zero is included
explicitly, so a factor with no positive lower approximation gives zero.
Inversion handles zero separately and uses
`realSup(realInverseFamily(realCut(x)))` on the positive branch, with
negation and the same construction applied to `-x` on the negative branch. `realSub` and `realDiv` use addition/negation and
multiplication/inversion. All these operations normalize inputs, with inverse
zero equal to zero.

`realLe(x,y) = eq(realMax(x,y),toReal(y))`; `realLess(x,y)` is
`not realLe(y,x)`. The equivalence with decoded-cut inclusion is proved once
and cached as a library recipe. Comparisons use normalized inputs.

`realUpperBound(S,y)` requires `S` to be a set of reals and each member to be at
most `toReal(y)`. `realSupDefined(S)` requires a nonempty set with an upper
bound. `realSup(S)` directly encodes the union of the normalized member cuts,
without consulting order or `realSupDefined`. An invalid union (empty or
unbounded) encodes as zero. Non-real members normalize to zero through
`realCut`; they are not rejected. The upper-bound and leastness laws retain
their nonempty, bounded real-set hypotheses.

The challenge catalog covers representation roundtrips, raw closure,
normalization, field laws, rational compatibility, lattice/order laws,
completeness, the Archimedean property, rational density, and universe bounds.
For example the additive identity is unconditional:

```
realAdd(X,0) = toReal(X)
```

Conditions remain where mathematically necessary, such as the least-upper-bound
law for nonempty bounded sets. These are challenges, not admitted facts.

## Complex interface

`cpxPair(a,b)` first normalizes both arguments with `toReal`. If the second
coordinate is zero, it returns the first; otherwise it returns

```
kuratowskiPair(reals, kuratowskiPair(a,b))
```

`complex` recognizes exactly the reals and these tagged nonzero-imaginary
pairs. `toCpx` is identity on complex values and zero outside them.
`realPart` and `imagPart` decode the normalized value; both return zero outside
complex numbers. `cpxPayload` is an internal raw decoder, not the public
projection interface.

The foundational challenges are:

```
realPart(cpxPair(X,Y)) = toReal(X)
imagPart(cpxPair(X,Y)) = toReal(Y)
cpxPair(realPart(X),imagPart(X)) = toCpx(X)
cpxPair(X,0) = toReal(X)
```

`complexes` is the image of `cartProd(reals,reals)` under `cpxPair`.
All remaining complex operations use only this pair/projection interface and
real arithmetic: `cpxAdd`, `cpxNeg`, `cpxSub`, `cpxMul`, `cpxInv`, `cpxDiv`,
`cpxConj`, and `cpxNormSquared`. The constant `imaginaryUnit` is `cpxPair(0,1)`.
Inversion divides `(a,-b)` by `a*a+b*b`, including inverse zero equal to zero.

Challenges cover the interface, normalization, field laws, compatibility with
real operations, conjugation, and squared norm. Square roots, modulus, and
polar form are deferred.

## Validation and next proofs

```sh
make check-real-complex-definitions
```

The test constructs every challenge from bare axioms and through a saved
catalog, checks byte-identical definition reuse, verifies that no axioms were
added, checks printed binder scopes, exercises stdin/stdout, and rejects
unsupported foundations. It does not prove the challenges.

The next proof stage is real encoding/decoding. Generic set tagging, number-set
membership, and rational-cut validity are proved. Then establish
raw cut closure and transport lemmas before proving public arithmetic, so that
every algebraic theorem does not repeat representation reasoning. Complex
arithmetic proofs should use the pair/projection laws rather than unfold tags.

## Full catalog dumps and arithmetic notation

Export all statements as named definitions in one dump with `--all`:

```sh
./definitions/build-real-challenge --all foundation.umd reals.umd
./definitions/build-complex-challenge --all reals.umd reals-complexes.umd
./print-dump --math reals-complexes.umd
```

These catalog dumps name statements `challenge_real_add_comm`, etc., and do
not select a single checker challenge. To prove one, select it with the usual
builder invocation using the catalog as input.

The real builder assigns infix metadata to existing real arithmetic symbols;
the complex builder assigns it to complex arithmetic instead. Lower-layer
arithmetic keeps its prefix names. This also applies to single-challenge
exports and to loaded theories that already have arithmetic infix metadata.
The operators are `+`, `-`, `*`, `/`, and, where present in that layer,
`<=`, `<`, `min`, and `max`. Unary negation retains its prefix name. Logical
and set-theoretic infix metadata is preserved. No definitions change.

## Initial real proof library

```sh
make prover/prove-reals
./prover/prove-reals --list
```

Use `--list` to distinguish implemented results from statements only. For a
currently implemented example:

```sh
./definitions/build-real-challenge real-normalize-idempotent foundation.umd normalize.umd
./prover/prove-reals normalize.umd normalize.ump --save-state real-theory.umd
./check-solution normalize.umd normalize.ump
make check-reals
```

The ordered test records the following exported kernel steps. These are
**increments in one saved-library chain**, not independent theorem costs:

| Stage | Exported steps |
|---|---:|
| Set tagging, including initial logic and three-cycle regularity preparation | 8,526 |
| Normalization fixes reals | 1,630 |
| Cut predicate context propagation and dependency context laws | 18,231 |
| Membership in the set of cuts | 1,732 |
| Real predicate context propagation | 661 |
| Normalization idempotence | 317 |
| Transitivity of real comparison | 981 |
| Existing rational library preparation (`to-rat-closed`) | 159,518 |
| Normalized rationals are reals | 93 |
| Normalization always returns a real | 880 |

The cut context stage includes the context laws of its named dependencies,
including rational predicates and the first-universe construction. It does not
prove cut arithmetic or rational-cut validity. The rational preparation stage
imports/proves the existing integer and rational results; it is not work on
real arithmetic. Other increments can include first-use generic helper lemmas.
This initial nine-result chain totals 192,569 exported steps and 1,879,171 certificate bytes.
Generated counts and fresh-from-axioms comparisons are recorded in
`build/reals/check/costs.json`.

The general `set_no_three_cycle` recipe lives in `prover/sets/regularity.c`.
Tagging uses it directly, without bringing in ranks or transitive closure.
`fol_prove_constant` proves and remembers both substitution-independence laws
for a defined constant. These laws are saved with theory state; context
independence is still established separately. This keeps named sets such as
`rationals` stable while deriving cached context laws.

Normalization idempotence uses exact ite propagation and diagonal laws. It does
not need the much larger rational proof that zero is real. Only the closure
statement needs that fact. Real order transitivity is a direct specialization
of subset transitivity, without unfolding the cuts.

All implemented challenges are tested by exported-proof replay and saved-state
reuse. The tests also build selected proofs from bare axioms and check cut-set
membership under `w` and `V`. No real arithmetic or completeness results are
claimed yet.

### Number-set foundations

The next ordered batch proves that the selected carriers are the complete
number classes, rather than just their intersections with `univ(0)`:

```
X in omega     = natural(X)
X in integers  = integer(X)
X in rationals = rational(X)
```

The reusable exact equations live in `prover/sets/number-sets.c`; the real
catalog challenges expose them as equality propositions. Their dependencies
are loaded once and retained in saved theory states.

| Additional stage after the initial chain | Exported steps |
|---|---:|
| Universe recursion specialization | 206 |
| Next-universe specification | 3,477 |
| Naturals belong to every nonempty raw universe | 3,155 |
| `univ(0)` is nonempty | 5,108 |
| Natural-set membership | 1,585 |
| Unordered-pair closure of indexed universes | 1,516 |
| Integer-set membership | 962 |
| Rational-set membership | 2,000 |

This batch adds 18,009 exported steps. The first-universe proof uses a concrete
base witness, found structurally from the finite binary base construction; it
does not compute the cardinality or numerically evaluate the configured count.
For `w` and `V`, zero is a base witness. Membership recursion and the choice of
the next selected universe then establish nonemptiness of `univ(0)`.

Natural containment specializes the existing induction theorem for nonempty
raw universes and transfers it to the first selected universe. Integer
containment uses the natural/singleton cases. Rational containment uses the
integer numerator, positive-natural denominator, and unordered-pair closure
for Kuratowski codes; no fraction arithmetic or normalization proof is needed.

The tests also check rational-set membership directly from bare one-universe
axioms, natural-set membership under `w` and `V`, and first-universe existence
for finite counts with both odd and even outer constructors. Zero-universe
foundations reject the first-universe challenge. The following batches build
on these carrier equations.

### Rational-cut membership, order, and injectivity

The rational embedding now has independently checked exact equations:

```
in(x, rationalCut(y)) = rational(x) && ratLess(x,y)
subset(rationalCut(x), rationalCut(y)) = ratLe(x,y)
eq(rationalCut(x), rationalCut(y)) = eq(toRat(x), toRat(y))
```

These are exposed as `rational-cut-membership`, `rational-cut-order`, and
`rational-cut-injective`. The order proof uses weak-order transitivity for
forward inclusion. If `x <= y` fails, `toRat(y)` belongs to the first cut and
not the second, contradicting inclusion. Set extensionality and the existing
rational mutual-order characterization then give injectivity. Neither proof
needs density or the full validity predicate for cuts.

The membership and order equations are shared proof recipes, preserving their
named operators when instantiated, including after loading saved theory.
Rational comparison normalization is also a reusable recipe, shared by weak
and strict comparison. Rational proofs now bridge definition aliases at three
places where prior unary registration could otherwise prevent saved-state
reuse.

Measured after the number-set chain above:

| Stage | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Rational-cut membership | 158 | 187 | 1,923 |
| Rational weak-order transitivity and its arithmetic dependencies | 100,729 | 184,950 | 1,326,224 |
| Rational min normalization (already prepared) | 4 | 6 | 40 |
| Rational equality as mutual comparison | 4,208 | 7,843 | 55,027 |
| Rational strict irreflexivity | 53 | 105 | 737 |
| Rational-cut order embedding | 1,022 | 1,248 | 13,661 |
| Rational-cut injectivity | 61 | 76 | 766 |

The new cut proofs therefore add 1,241 exported steps beyond reusable rational
preparation. Fresh injectivity from one-universe axioms takes 335,143 exported
steps including all dependencies. Tests independently replay both paths and
check that all three saved results are reusable with four exported steps.


### Rational-cut validity and density witnesses

`rational-cut-valid` now proves all five defining properties: containment in
`rationals`, nonemptiness, properness, downward closure, and absence of a
greatest member. A member witnessing nonemptiness is `ratSub(x,1)`; `toRat(x)`
witnesses properness. For any member `r`, `ratMidpoint(r,x)` is a larger member.
The lower-closure quantifier still uses a single pair of objects.

The rational library defines `ratMidpoint(x,y) = (x+y)*(1/2)` and proves its
closure, doubling equation, and strict bounds. The bounds use addition of
inequalities and `midpoint+midpoint=x+y`; there is no sign case split or
fraction expansion in that argument. The library also now exposes strict
transitivity and `ratSub(x,1) < x`.

The measured sequence prepares existing inverse, multiplication, addition-order,
translation, and strict-to-weak comparison facts separately. After that:

| Stage | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Midpoint doubling, including shared fraction calculation preparation | 8,661 | 14,660 | 114,388 |
| Midpoint strict bounds | 402 | 472 | 5,196 |
| Midpoint closure | 17 | 30 | 205 |
| Subtracting one decreases the value | 2,020 | 3,685 | 27,432 |
| Strict transitivity | 511 | 685 | 6,663 |
| Rational-cut validity | 3,208 | 3,986 | 41,418 |

Fresh cut validity from one-universe axioms exports 357,212 steps including
all prerequisites. Saved-state reuse again exports four steps. The exact
sequence and all preparation costs are recorded by `tests/test-reals.py` in
`build/reals/check/costs.json`.

Instantiating the already-proved implication body avoids reopening a challenge
at a large symbolic argument. For midpoint bounds this reduces generated work
from 19,506 to 472 steps (exported work from 408 to 402). The same approach
keeps cut-validity witnesses, which contain quantified choice expressions,
opaque to rational reasoning. A tested alternative manual calculation of
`1/2+1/2` enlarged the complete proof and was discarded.

The encoding results below build on these cut foundations.


### Encoding validity and the first roundtrip

Four further real challenges now have checked proofs:

```
realEncode(rationalCut(X)) = toRat(X)
real(realEncode(X))
dedekindCut(realCut(X))
realEncode(realCut(X)) = toReal(X)
```

For rational cuts, injectivity identifies the existentially chosen endpoint
with `toRat(X)`. Encoding validity then separates the rational-choice branch
from the Kuratowski-tag branch; invalid cuts encode as zero. Decoding validity
propagates `dedekindCut` through its defining `ite`, using cut validity on the
rational branch and the defining real predicate on the tagged branch.

The roundtrip treats a normalized real as either rational or tagged. The
regularity-based tag theorem proves that a tag is outside `rationals`, so the
decoder selects its payload. Validity and nonrationality of that payload then
select the same tag when it is encoded again. Conditional equalities travel
through named functions using their cached context laws.

In the continued sequence after cut validity:

| Challenge | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| `real-encode-rational` | 2,524 | 5,257 | 32,668 |
| `real-cut-valid` | 921 | 1,176 | 11,518 |
| `real-encode-valid` | 3,146 | 5,314 | 39,894 |
| `real-encode-cut` | 2,623 | 3,283 | 33,158 |

All four are also independently checked from bare one-universe axioms and
reused from saved theory with four exported steps each. Fresh encoding
validity needs only 201,184 exported steps: it deliberately does not load
rational-cut validity or density. Fresh roundtrip exports 384,337 steps,
including its rational-cut and arithmetic prerequisites.

The second roundtrip and its representation consequences are proved below;
arithmetic and completeness remain to prove.


### Representation equivalence and order antisymmetry

The representation layer now also proves:

```
dedekindCut(X) -> realCut(realEncode(X)) = X
eq(realCut(X),realCut(Y)) = eq(toReal(X),toReal(Y))
in(X,reals) = real(X)
(realLe(X,Y) && realLe(Y,X)) = eq(toReal(X),toReal(Y))
```

The second roundtrip uses the rational witness when the cut is rational and
Kuratowski projection otherwise. A shared decoder lemma first removes input
normalization under `real(x)`, keeping the rational and tagged branches named.
Its template uses a projected formal input so unary applications remain
explicit when instantiated; this costs 122 additional exported steps compared
with constructing the lemma only at the concrete input.

Decoding injectivity follows from the first roundtrip in one direction and
normalization idempotence in the other. Carrier membership uses `realCut(X)`
as the image witness; the forward direction only needs encoding validity.
Order antisymmetry is then set extensionality followed by decoding injectivity.
None of these three consequences repeats the representation case analysis.

| Challenge after the previous batch | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| `real-cut-encode` | 4,726 | 7,490 | 60,278 |
| `real-cut-injective` | 676 | 845 | 8,792 |
| `real-set-membership` | 933 | 1,192 | 11,981 |
| `real-le-antisymmetric` | 62 | 76 | 768 |

All four pass independent replay from bare axioms, incremental saved-state
construction, and saved-result reuse. Fresh second-roundtrip construction
exports 206,883 steps including dependencies; it does not need to establish
that rational cuts are valid, since its input is already assumed to be a cut.
The cut order/lattice results are described below. Raw-cut arithmetic and the
remaining completeness and Archimedean statements are still ahead.


### Linear order, lattice laws, and public type closure

`dedekind-cut-linear` proves that any two valid cuts are comparable by subset.
If neither inclusion held, the two counterexample elements would each be
outside the other's cut. Downward closure rules out both strict comparisons;
rational antisymmetry identifies the elements, contradicting membership.
Only containment in the rational carrier and downward closure are needed in
this argument. Real-order linearity then specializes this cut theorem.

Intersection and union of two cuts are cuts because comparability makes each
operation select one of its operands. General set lattice facts live in
`prover/sets/algebra.c`: membership in an intersection, commutativity,
associativity, idempotence, absorption, selection under subset, and
`subset(A,B) = eq(intersection(A,B),A)`. These are shared recipes proved through
membership and set extensionality, with the original operands kept opaque.

The real lattice laws transport these equations through encoding and the
checked cut/encoding roundtrip. A shared exact equation describes the cut of
min/max. This proves commutativity, idempotence, associativity, absorption, and
`realLe(X,Y) = eq(realMin(X,Y),toReal(X))`.

The costs below include preparation of the newly used set recipes, in the
order exercised by `tests/test-reals.py`:

| Stage | Exported steps |
|---|---:|
| Cut inclusion linearity | 3,250 |
| Real comparison linearity | 124 |
| Min / max commutativity | 569 / 881 |
| Min / max idempotence | 440 / 440 |
| Intersection / union cut validity | 1,003 / 1,170 |
| Min / max associativity | 1,254 / 702 |
| Min / max absorption | 861 / 865 |
| Order characterization by min | 399 |

Public type closure is separate from correctness of raw-cut operations. Since
encoding is total, min, max, and addition closure each add 11 steps after
encoding validity; negation adds 33, subtraction 8, multiplication 12,
division 8, and positive part 16. Reciprocal and supremum closure propagate
the real predicate through their conditional definitions, adding 237 and 145
steps. These results do not establish the field laws or supremum property.

There are now 100 implemented real challenges out of 100 statements (84 of the
original 84, plus reciprocal-cut involution, reciprocal-cut positivity,
real reciprocal positivity, rational-grid crossing, and the two positive-product
associativity statements, negation of a sum, negation of a product, and the
two cut-member arithmetic statements, directed maxima of cut members, and
strictly positive and nonnegative cut distributivity, and positive-real
distributivity). Every
implemented challenge is covered by the incremental test chain; all new
results in this batch also pass fresh one-universe construction and
saved-result reuse. The carrier-universe statement now uses the agreed valid-positive-index
premise and is proved, as described below.


### Cut addition

`prover/reals/cut-arithmetic.inc` prepares an exact membership equation for
`cutAdd`, with paired existential witnesses. Introduction, elimination, and
commutativity reuse that equation; the public commutativity proof just
transports the raw equation through encoding.

The closure proof establishes containment in the rational carrier,
nonemptiness, properness, downward closure, and absence of a greatest member.
For nonemptiness it takes a member from each input and subtracts one from
their sum. For properness it takes an exterior rational from each input:
their sum bounds every sum of members. Downward closure uses rational
transitivity; a midpoint supplies a larger member. Shared cut lemmas provide
an exterior rational and its upper-bound property. The set library now also
provides a nonempty-set witness without requiring regularity, and shares the
existing membership-implies-nonempty proof with recursion.

After the preceding incremental library chain:

| Result | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Real addition commutativity | 1,512 | 1,946 | 19,495 |
| Raw cut addition validity | 6,347 | 8,456 | 82,840 |

The exact byte counts are also recorded in `build/reals/check/costs.json`.
Closure initially exported 7,500 steps and generated 11,064. Keeping the
rational carrier folded during binder evaluation avoids unfolding it and
then reconstructing its membership expression. This eliminates 2,608
otherwise generated steps. An additional projected proof template was tested
and discarded: it increased proof size without addressing that unfolding.
Both challenges are tested from bare one-universe axioms and from saved
library state, with independent certificate replay and saved-result reuse.


### Rational addition compatibility and additive identity

Raw cut addition agrees with rational addition. For the difficult membership
direction, given `z < a+b`, choose `u` between `z-b` and `a`, then choose `v`
between `z-u` and `b`. These two midpoint witnesses give `u<a`, `v<b`, and
`z<u+v`. The rational library caches the exact subtraction transfer
`less(z-b,a) = less(z,a+b)`; the real proof does not unfold rational arithmetic.

A shared decoder law `realCut(toRat(x)) = rationalCut(x)` follows from the
existing encoding and decoding roundtrips. The public addition compatibility
then needs only this law, raw compatibility, and rational normalization.

For `realAdd(x,0) = toReal(x)`, the raw proof uses a valid cut's lack of a
greatest member. Above a given member `z`, take another member `a`, and choose
a midpoint between `z-a` and zero as the second summand. The reverse inclusion
uses downward closure and strict translation. The raw identity is cached for
reuse independently of the public encoding.

| Result | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Raw addition on rational cuts | 2,598 | 3,411 | 34,024 |
| Real addition agrees with rational addition | 290 | 353 | 3,698 |
| Real additive identity | 3,030 | 4,048 | 39,325 |

These are incremental costs in the tested library chain, including any new
shared helper preparation, not the cost of rebuilding the rational theory.
All three also pass independent checking from bare one-universe axioms and
saved-result reuse. Preparation happens before local folding scopes, so the
fresh path does not depend on a previously saved theory's build order.


### Associativity and rational negation/subtraction

Raw cut addition is associative even without validity assumptions on its
input sets. A single membership implication regroups `(A+B)+C` to `A+(B+C)`:
extract the two sum witnesses, combine their strict rational bounds, and
choose a midpoint as the new inner sum witness. The reverse implication
reuses the same checked recipe with reversed operands and commutativity.
A separate cached decoder law for real addition uses cut-addition validity;
it transports the raw associativity equation to the public operation.

Negation of a rational cut is the cut of the negated rational. An exterior
rational is at least the endpoint, so its negative bounds the constructed
cut. Conversely, the normalized endpoint itself is an exterior witness.
The rational library now exposes cached exact comparison laws for negating
both sides (with reversed order) and normalizing just the first argument.
Public negation compatibility uses the existing decoder/encoder bridge;
subtraction compatibility composes addition and negation compatibility.

| Result | Additional exported steps | Generated steps |
|---|---:|---:|
| Real addition associativity | 3,050 | 3,789 |
| Raw negation of rational cuts | 2,825 | 3,705 |
| Real negation agrees with rational negation | 137 | 195 |
| Real subtraction agrees with rational subtraction | 256 | 323 |

New shared helper preparation is included in these incremental costs. The
regression chain checks every result independently, repeats it from bare
axioms, and checks saved-theorem reuse.


### Cut negation and lattice duality

`prover/reals/cut-negation.inc` contains negation membership, closure,
order reversal, involution, and the transfer to public operations. Addition
remains in `cut-arithmetic.inc`.

Negation closure reuses rational predecessors and midpoints. An exterior
point of the input supplies a member of the negated cut. Conversely, the
negative of any input member is outside the negated cut; this fact is a shared
recipe, also used to prove double negation. Downward closure and absence of
a greatest member reuse the same exterior witness.

The new cached cut laws are:

- `subset(A,B) -> subset(cutNeg(B),cutNeg(A))`, without cut-validity premises;
- `dedekindCut(A) -> cutNeg(cutNeg(A)) = A`;
- for valid cuts, `union(A,B) = cutNeg(intersection(cutNeg(A),cutNeg(B)))`;
- `realCut(realNeg(x)) = cutNeg(realCut(x))`.

The lattice duality proof uses cut linearity, selects the appropriate
endpoint, and applies involution. It does not require additive inverses or
completeness. Public max/negation duality follows by exact equality transport
through the decoder and encoder.

| Result | Additional exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Cut negation validity | 5,042 | 6,389 | 66,118 |
| Real max/negation duality | 6,664 | 8,609 | 86,444 |

The combined certificate cost fell from 12,212 to 11,706 steps by sharing
the exterior-point argument between closure and involution. Duality's cost
includes preparation of the general order-reversal and involution recipes;
it is not just the cost of applying them. Both challenges pass the fresh,
incremental, independent-replay, and saved-result-reuse tests.


### Order compatibility and min translation

`prover/reals/order-compatibility.inc` transports the established order and
lattice laws instead of reopening set membership. Rational cut order and
linearity select the same endpoint for real and rational minima. Maximum
compatibility then follows from negation duality and minimum compatibility.
Positive-part compatibility uses a cached rational equation
`ratMax(x,0) = ratPos(x)` derived from the existing definitions and negation
laws, without repeating the fraction construction.

The raw monotonicity recipe
`subset(A,B) -> subset(cutAdd(A,C),cutAdd(B,C))` simply transfers the first
membership witness and keeps the second. Combining this with linearity of
valid cuts proves that cut addition preserves binary intersections. Decoding
and encoding then give the unconditional public min-translation equation.
No additive inverse, cancellation, or completeness result is used.

| Result | Additional exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Real/rational min compatibility | 1,015 | 1,391 | 13,011 |
| Real/rational max compatibility | 693 | 854 | 9,284 |
| Real/rational positive-part compatibility | 937 | 1,621 | 12,633 |
| Real min commutes with translation | 2,673 | 3,347 | 34,168 |

Costs include new helper preparation in the incremental chain. All four
results are independently checked from fresh axioms and saved library state,
and saved-theorem reuse is checked as well.


### Rational density and the supremum laws

`prover/reals/density.inc` proves rational density directly from cuts. Failure
of reverse inclusion gives a rational member of the larger cut outside the
smaller one. The larger cut's lack of a greatest member supplies a strictly
larger rational witness. The first point refutes inclusion of that rational's
cut in the smaller cut; the new point itself refutes reverse inclusion at the
upper endpoint. A shared set-library rule turns any explicit membership
counterexample into a failed subset relation.

`prover/reals/supremum.inc` prepares the union of all decoded cuts in a family.
Its membership, containment, and upper-bound recipes are shared. For a
nonempty bounded family, an inhabited member cut proves nonemptiness of the
union, and the upper-bound cut proves properness. Downward closure and absence
of a greatest member follow from the particular cut containing the point.
This yields a cached decoding theorem for the defined supremum.

The upper-bound theorem combines containment of every member cut with that
decoding theorem. Leastness uses the same decoding theorem and the generic
family upper-bound recipe. The real carrier is explicitly registered as a
constant during preparation, so these proofs also work from fresh axioms
without assuming that a previous carrier-membership proof was loaded.

| Result | Additional exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Rational density in the reals | 2,909 | 3,586 | 37,227 |
| Supremum is an upper bound | 10,074 | 12,785 | 130,343 |
| Supremum is least | 327 | 382 | 4,128 |

The upper-bound row includes the shared cut-family validity proof and first
preparation of its membership/context laws. It is not solely the final
upper-bound argument. The leastness row reuses that preparation. Tests check
both results separately from fresh axioms, as well as incremental library
loading, independent replay, and saved-theorem reuse.


### Singleton supremum and multiplication symmetry

Singleton supremum uses the general upper-bound and leastness results. A
cached lemma proves that a real bounds its singleton; nonemptiness then makes
the supremum defined. Antisymmetry identifies it with the normalized member.
This avoids a separate proof about the union of a singleton family of cuts.

`prover/reals/multiplication.inc` begins with the membership equation for
positive cut products. Swapping the two paired witnesses preserves membership
and positivity and uses rational multiplication commutativity for the bound.
A single implication recipe is instantiated in both directions. Encoding
transports this to positive real multiplication. Signed multiplication then
uses that symmetry and addition commutativity in its defining expression;
no product-validity or distributivity theorem is needed for this step.

The same shared witness-swap structure is now used for cut addition.
Addition commutativity fell from 2,304 exported / 3,155 generated steps to
1,512 / 1,946. Product commutativity fell from 4,272 / 5,643 to 2,741 / 3,472
on the same saved input; the complete updated chain shares two additional
steps, giving the figures below.

| Result | Additional exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Supremum of a normalized singleton | 1,900 | 2,401 | 24,371 |
| Real multiplication commutativity | 2,739 | 3,470 | 35,723 |
| Zero reciprocal is zero | 157 | 252 | 2,029 |

Zero reciprocal follows directly from normalization of zero and the outer
conditional in its definition. All new results and both optimized
commutativity paths pass fresh-axiom construction, independent checking,
incremental loading, and saved-result reuse.


### Positive cut-product closure

The cached validity lemma proves the stronger statement that the positive
product construction is a valid cut for any two valid cuts. Its explicit
negative branch supplies a member below zero. For properness, choose rational
upper bounds `a`, `b` outside the input cuts: `ratPos(a) * ratPos(b)` is
outside the product. Downward closure reuses the same positive witnesses;
a midpoint below their product supplies a strictly larger member.

`prover/rationals/bounds.inc` supplies reusable positive-part and product
bounds. In particular, `u <= a`, `v <= b`, and `0 <= v` imply
`u*v <= ratPos(a)*ratPos(b)`. The proof uses the existing scaling theorem,
without a new sign case split. All these recipes persist in saved theories.

The incremental test chain attributes existing rational prerequisites
separately, before proving cut-product closure:

| Result | Additional exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Rational minimum absorption | 3,190 | 6,106 | 42,272 |
| Rational nonnegative scaling (`rat-le-scale`) | 6,597 | 9,979 | 87,393 |
| Rational positive part is nonnegative | 1,109 | 1,805 | 14,535 |
| Rational multiplication by zero | 945 | 1,886 | 12,075 |
| Positive cut-product closure, including new bound recipes | 10,370 | 13,953 | 137,013 |

Within the last row, generated steps comprise 4,544 for reusable rational
bound preparation, 564 for containment and nonemptiness, 2,374 for properness,
3,076 for downward closure, and 3,150 for absence of a greatest member. The
remaining 245 steps perform setup, assembly, and challenge alignment. These
are generated counts, not separate exported-certificate sizes.

The new challenge passes incremental and fresh one-universe construction,
independent certificate checking, and four-step saved-theorem reuse.


### Multiplication by zero

The reusable raw product-zero equation needs no cut-validity premise. A
positive witness in the zero cut would satisfy both `0 < b` and `b < 0`;
weakening the first inequality immediately contradicts the second. The
remaining negative branch is exactly membership in the zero cut. The converse
uses that branch directly, without midpoint or bound construction.

Encoding gives `realPositiveMul(x,0)=0`. The signed product then reduces all
four positive products, followed by addition and subtraction of zero. Zero
normalization and negation reuse the rational bridge and numeral calculator.
The incremental certificate uses 2,290 exported steps (3,625 generated).
The raw product-zero recipe and its encoded counterpart are both retained in
saved theories. Fresh-axiom replay and four-step saved-result reuse also pass.


### Reciprocal cut closure

`prover/reals/reciprocal.inc` proves closure of the reciprocal cut for a
strictly positive input cut. It first finds a member outside the zero cut,
then uses the absence of a greatest member to obtain a strictly positive
member. Its reciprocal is an upper bound for the reciprocal cut. Every
exterior positive witness is at least the chosen input member, so reciprocal
order reversal gives the required bound. Downward closure keeps the exterior
witness; midpoint density establishes absence of a greatest member.

The rational library now includes `rat-inv-positive` and `rat-inv-antitone`.
These use ordered-field equations and nonnegative scaling, without reopening
fraction representations. The positive-nonzero helper is a shared recipe.
Existing multiplication associativity is attributed separately:

| Result | Additional exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Rational multiplication associativity | 2,423 | 3,624 | 31,963 |
| Positive rational reciprocal | 2,142 | 3,247 | 27,963 |
| Reciprocal reverses positive rational order | 1,743 | 2,117 | 23,242 |
| Positive reciprocal cut is valid | 8,275 | 10,370 | 108,682 |

Within the closure proof, generated counts are 863 for containment and
nonemptiness, 1,716 for obtaining a positive input member, 2,404 for properness,
2,564 for downward closure, and 2,635 for absence of a greatest member. The
remaining 188 steps assemble and align the result. Independent replay,
fresh-axiom construction, and saved-result reuse are tested.

The carrier theorem now states simply `reals in univ(1)` (challenge
version 4, with arity zero). Building this challenge or the full real
catalog requires at least two guaranteed universes: finite counts >= 2,
`w`, or `V`. The other real definitions and challenges still work with one
universe. The checked accessor `definition_universe_one` enforces this
requirement without changing the axioms.

The proof establishes `univDefined(1)` from the universe-domain theorem
and specializes the earlier positive-index argument. Finite counts use a
proved numeral comparison `1 < universeCount`; omega and V configurations
use naturality and ordinality of 1 respectively. The domain fact is a
reusable theorem (`univ-one-defined`), not an axiom or a C-side assumption.



### Reciprocal compatibility with rationals

For positive `a`, the raw reciprocal of `rationalCut(a)` is
`rationalCut(ratInv(a))`. The reverse inclusion uses `toRat(a)` itself as a
positive exterior witness. The forward inclusion uses reciprocal order
reversal and mixed strict/weak transitivity. This argument is cached as a
single guarded cut equation, then transported through encoding.

The signed real reciprocal is handled by its defining zero/positive/negative
branches. Its strict comparison on rational inputs is a shared exact equation.
The negative branch uses `ratInv(-a) = -ratInv(a)`, derived by factoring out
`-1` and reusing the inverse-of-product theorem. The rational library also
provides both mixed transitivity rules. No fraction-coordinate proof is
repeated in the real argument.

| Result | Additional exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Rational inverse of a product | 3,792 | 5,461 | 49,858 |
| Rational inverse commutes with negation | 2,511 | 4,617 | 33,867 |
| Strict then weak rational transitivity | 276 | 382 | 3,561 |
| Real reciprocal agrees with rational reciprocal | 5,086 | 7,122 | 66,805 |

The multiplication-totalization helper now aligns definition aliases before
its final equality composition. This fixes a mismatch exposed by loading a
partially developed saved theory. Full real and rational regression suites
pass, including fresh-axiom proofs and independent certificate checking;
the saved compatibility result reloads with four exported steps.

### Rational product approximation

`rat-product-dense` supplies paired positive rational witnesses `u<a`, `v<b`
with `z<u*v`, assuming `0<a`, `0<b`, and `z<a*b`. It is preparation for
multiplication compatibility, not yet the real compatibility theorem itself.

The shared one-factor recipe uses
`u = midpoint(ratPos(z * ratInv(b)), a)`. Positive scaling shows that the
lower endpoint is below `a`; midpoint density then gives `0<u<a` and
`z<u*b`. Applying the same recipe to `(b,u,z)` yields `v`. The existential
quantifier packs both witnesses into one logical pair.

Supporting recipes handle strict scaling by a positive value and the bound
`0<b && a<b -> ratPos(a)<b`. Maximum endpoint selection is proved from the
existing minimum endpoint theorem through negation duality. The proof keeps
midpoint, multiplication, reciprocal, and positive-part nodes shared during
quantifier instantiation. Rational fact templates now share the same direct
instantiation path as implication templates, avoiding expansion of large
arithmetic arguments.

| Preparation | Additional exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| `rat-less-scale` | 1,438 | 1,940 | 18,798 |
| `rat-max-cases` | 718 | 1,040 | 9,321 |
| `rat-le-less-transitive` | 275 | 368 | 3,549 |
| `rat-product-dense` | 4,833 | 6,563 | 62,658 |

The full real and rational regression suites pass, including the new
paired-witness proof from fresh finitary axioms and independent replay.
The real challenge count remains 72/84 at this preparatory milestone.


### Multiplication and division compatibility

`prover/reals/product-rational.inc` first proves the raw product equation for
two strictly positive rational endpoints. Forward membership uses a rational
product bound; reverse membership applies `rat-product-dense` directly to
obtain the paired witnesses. The positive-part endpoint equation adds only
zero cases, reusing raw product commutativity and the product-zero equation.
Encoding then gives positive real multiplication compatibility.

The signed real multiplication formula is rewritten using that one cached
compatibility equation for its four terms. Existing real addition and
subtraction compatibility reduce the result to `rat-signed-product`. This
rational theorem, in `prover/rationals/signed-product.inc`, uses distributivity,
negation, and additive rearrangements to reconstruct the original product.
It does not unfold fraction representations or split on signs.

Division is a direct corollary of reciprocal and multiplication compatibility.
The incremental test chain measures its reusable rational preparation
separately:

| Result | Additional exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Rational signed product identity | 3,124 | 4,253 | 43,049 |
| Positivity of a rational product | 58 | 180 | 762 |
| Nonnegative and nonzero implies positive | 380 | 511 | 5,011 |
| Real multiplication agrees with rationals | 8,927 | 11,791 | 116,590 |
| Real division agrees with rationals | 244 | 299 | 3,277 |

Both real results pass incremental construction, fresh one-universe proofs,
independent certificate checking, and four-step saved-theorem reuse.


### Positive-part decomposition without additive inverses

`prover/reals/positive-part.inc` proves
`realSub(realPos(x), realPos(realNeg(x))) = toReal(x)` by order linearity.
If `0 <= x`, maximum selection makes the two positive parts `toReal(x)` and
zero. If `x <= 0`, they become zero and `realNeg(x)`. The two branches finish
using zero addition, zero negation, and double negation. The general
additive-inverse theorem is not needed.

The proof prepares reusable recipes for maximum selection by order, reversal
of order under real negation, and real negation involution. These transport
the corresponding raw cut laws through the decoder and encoder. Binary
guarded equality propagation is shared in the common real-proof code.

The incremental result exports 2,375 steps and generates 3,534. Fresh
construction loads only the required negation prerequisites, avoiding the
unrelated maximum-duality proof. This reduces fresh generation from 769,169
to 743,514 steps, while export falls from 410,440 to 410,297 steps. These fresh
counts include all foundational and rational preparation.

The full real regression suite passes, including fresh-axiom proofs,
independent replay, and four-step saved-result reuse for the new result.


### Multiplication by one

`prover/reals/product-unit.inc` proves the unit-cut equation for a valid cut
containing the zero cut. Forward membership uses positive scaling to show
that multiplying a positive witness by a number below one makes it smaller.
For reverse membership, a nonnegative input member has a larger positive
member; `rat-product-dense` supplies witnesses below that member and below
one. Negative input members use the explicit negative branch directly.

The encoded unit law is `realPositiveMul(x,1)=realPos(x)`. A shared lattice
recipe proves that positive parts are nonnegative. The signed multiplication
formula then reduces to positive-part decomposition, using
`realPos(realNeg(1))=0` for its two vanishing terms.

The latter constant calculation uses rational positive-part decomposition
and additive cancellation, rather than preparing the general positive-part
disjointness theorem. On the same saved input, this reduced export from
9,816 to 7,261 steps and generation from 15,386 to 11,135 steps. The resulting
certificate has 95,442 bytes. The full real test suite passes, including
fresh-axiom proofs, independent checking, and four-step saved-result reuse.

### Archimedean bounds

`prover/reals/archimedean.inc` proves that every real has a strictly larger
natural number. Choose an exterior rational `w` of its cut, and use the
rational library's explicit natural bound `n > w`. Then `w` belongs to the
cut of `n` but not to the original cut. This directly proves strict real
order by refuting the reverse subset inclusion. No supremum argument or
real additive-inverse theorem is needed.

The reusable rational preparation is in `prover/rationals/archimedean.inc`.
For `q = toRat(x)`, it proves

```
q <= toNat(ratNumerator(q))
natural(ordSucc(toNat(ratNumerator(q))))
x < ordSucc(toNat(ratNumerator(q)))
```

Denominator clearing, `q * ratDenominator(q) = ratNumerator(q)`, belongs to
`fractions.inc`. It uses the already proved raw-product coordinates and
fraction equivalence; its only cross-product identity is associativity.
Integer order compatibility belongs to `integer-compatibility.inc` and
follows directly from minimum compatibility. The bound then uses positivity
of the denominator, nonnegative scaling, and strict scaling to reflect the
comparison. Fraction codes remain closed during this order argument.

The incremental test chain records preparation separately:

| Result | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Strict integer/rational order compatibility | 525 | 605 | 7,061 |
| Weak integer/rational order compatibility | 169 | 199 | 2,249 |
| Denominator clearing | 1,755 | 2,871 | 22,831 |
| Positive natural is at least one | 1,008 | 1,246 | 13,088 |
| Natural upper bound from the numerator | 1,517 | 2,264 | 20,006 |
| Strict natural bound, with naturalness evidence | 1,034 | 1,313 | 13,511 |
| Real Archimedean property | 1,083 | 1,498 | 13,943 |

The weak-order compatibility theorem is useful library preparation; the
Archimedean argument only needs the strict-order bridge. Fresh construction
of the real challenge uses 398,025 exported / 732,596 generated steps,
including its entire foundational and rational dependency chain. It passes
independent replay, and fetching it from a saved state exports four steps.
Both `make check-reals` and `make check-rational-proofs` pass.


### Positive reciprocal involution

`prover/reals/reciprocal-involution.inc` proves

```
dedekindCut(A) && p in A && 0 < p
  => cutPositiveInv(cutPositiveInv(A)) = A
```

The explicit positive member avoids repeated searches for a witness inside
this lemma. Forward inclusion handles negative members by downward closure.
For the other branch, assuming the candidate is outside A makes it positive;
strict rational reciprocal order then constructs a member of the first
reciprocal cut where the outer reciprocal witness says there is none.
Backward inclusion uses a larger member of A and its reciprocal as the
exterior witness. No Archimedean argument is necessary here.

The shared exterior-point recipe in `reciprocal.inc` says that a positive
member p of A gives a positive rational reciprocal outside
`cutPositiveInv(A)`. Reciprocal validity now uses this recipe as well.
Preparing and saving the more general recipe raises that validity proof from
8,275 exported / 10,370 generated steps to 9,986 / 13,684. Subsequent proofs
retrieve the recipe rather than repeat its derivation.

Strict reciprocal order is a separate rational theorem. It follows from
weak reciprocal antitonicity and involution, without fraction coordinates
or multiplication calculations.

| Result | Additional exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Rational strict reciprocal antitonicity | 1,523 | 2,128 | 20,187 |
| Positive cut reciprocal involution | 6,778 | 11,801 | 89,082 |

Fresh construction of cut involution, including all dependencies, uses
377,375 exported / 688,935 generated steps. The full real and rational suites
pass; the cut theorem passes independent checking and four-step reuse from
a saved theory. The real-level transport through the sign branches of `realInv` is completed
in the real reciprocal section below.


### Positivity of reciprocal cuts

The positive reciprocal cut is strictly above the zero cut whenever its input
is a valid cut with a positive member. The proof uses zero itself as the
counterexample to inclusion in the zero cut: an exterior rational w of the
input is above its positive member, hence positive, and 0 < inv(w) puts zero
in the reciprocal cut. No midpoint or second choice is required.

`cut_positive_member` in `reciprocal.inc` now saves the positive member and
both facts (membership and positivity) in one reusable proof recipe. Its
premise is that the input is a valid cut not contained in the zero cut.
The proof combines the chosen nonnegative member with the no-greatest-member
law and rational mixed-order transitivity. Reciprocal validity uses this
recipe instead of repeating the witness construction. The additional
preparation cost is 290 exported / 370 generated steps, bringing reciprocal
validity to 10,276 / 14,054 steps.

The new `cut-positive-inv-positive` theorem provides the sign fact needed
when applying real reciprocal twice. Transport through the real encoder and the negative/zero branches is
completed in the real reciprocal section below.

The incremental positivity proof exports 1,977 steps and generates
3,290, with a 25,594-byte certificate. Fresh construction uses
355,529 exported / 650,136 generated steps including all
preparation. `make check-reals` passes, including independent checking and
four-step saved-theorem reuse. Fresh testing also checks that unary metadata
is established before constructing the proof's guard.

### Real reciprocal signs and involution

`prover/reals/reciprocal-real.inc` proves strict positivity of real reciprocal
and the unconditional equation

```
realInv(realInv(x)) = toReal(x)
```

The positive-input recipe saves positivity of the reciprocal together with
its decoded cut. Applying that recipe twice reduces the positive involution
case to the already saved raw-cut involution theorem. The negative case uses
the positive case at `realNeg(x)` and a shared equation for the reciprocal
of the negative of a positive input. The zero case uses normalization and
the zero reciprocal law. Neither sign branch repeats the cut argument.

`prover/reals/order.inc` holds the reusable normalization and order recipes:
decoding ignores normalization, comparisons ignore normalization, negation
reverses order, strict order implies weak order, and a strictly positive or
negative real cannot normalize to zero. Reciprocal-specific code remains in
its own module.

Fresh construction exposed caller-dependent folding in the old cut-negation
helpers. Witness introduction/elimination now preserve the named rational
operations themselves, and cut-negation involution prepares its rational
prerequisites before opening its local folding scope. These helpers no
longer require prior maximum-duality or positive-part proofs to arrange the
same term shapes.

| Result | Additional exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Real reciprocal positivity | 2,748 | 3,672 | 35,619 |
| Real reciprocal involution | 5,444 | 7,906 | 70,598 |

Fresh reciprocal positivity uses 412,563 exported / 773,170 generated steps;
fresh involution uses 496,357 / 1,019,833, including all dependencies. The full
`make check-reals` suite passes with independent checking and four-step
saved-theorem reuse for both results.

### Rational grids and additive inverses

`prover/rationals/progressions.inc` connects natural successor to rational
addition and bounds a natural-indexed progression with any positive rational
step. Its bound uses the existing rational natural-bound theorem on
`(b-a)/e`; it does not expand fraction coordinates.

`cut-step-boundary`, in `prover/reals/cut-boundary.inc`, states

```
dedekindCut(D) && 0 < e -> exists u. u in D && u+e not in D
```

Choose an inside point `a` and an outside rational bound. The progression
bound supplies a natural index whose point lies outside. `membershipMinimum`
selects the least such index. It is nonzero, and its natural predecessor is
inside by minimality. This reuses membership well-foundedness rather than
proving another induction theorem for this particular progression.

`prover/reals/additive-inverse.inc` uses this boundary theorem to prove
`realAdd(x,realNeg(x)) = 0`. In one direction, any inside point is below any
outside point, so every sum witness is negative. In the other direction,
for a negative rational `z`, choose `z < t < 0` and apply the boundary theorem
with step `-t`. If `a` is inside and `a-t` outside, then
`a + -(a-t) = t > z`. A second midpoint supplies a strict witness in the
negative cut. Decoding and encoding then give the real equation.

The unconditional cancellation equation `a + -(a+b) = -b` is a saved rational
recipe, exposed by `rational_add_negative_sum`; the real proof does not
rederive that algebra for its chosen witnesses.

Measured incremental costs, with earlier library results loaded:

| Result | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Natural successor as rational addition | 902 | 1,123 | 11,872 |
| Rational progression successor | 343 | 431 | 4,438 |
| Rational progression bound | 1,259 | 1,704 | 16,321 |
| Cut crossing a positive rational step | 4,223 | 5,772 | 54,887 |
| Real additive inverse | 5,453 | 9,087 | 71,073 |

The additive-inverse proof exports 5,453 steps and generates 9,087 beyond
this preparation. Its two cut inclusions generate 4,352 and 4,314 steps;
these are generation counts, not exported-step attribution. The remaining
421 generated steps assemble the equation and perform setup. Fresh construction of the additive-inverse theorem, including all
dependencies, exports 423,757 steps and generates 767,747 (4,248,057 bytes).
The full `make check-reals` suite passes, including fresh-state construction,
independent replay, and four-step saved-theorem reuse. The rational proof
suite also passes with the three progression prerequisites.

### Positive product algebra and multiplication order

`prover/reals/product-associativity.inc` proves associativity of the raw
positive product **without cut-validity hypotheses**. A positive witness in
`(A*B)*C` expands to positive factors from all three sets. Rational scaling
and product density supply an intermediate rational in `B*C`. The reverse
inclusion reuses the same implication after commuting the operands. Negative
members are already included by the raw product definition.

`prover/reals/positive-product.inc` packages decoding, nonnegativity, and
stability under positive-part normalization. Consequently, associativity of
`realPositiveMul` adds only a small encoding argument to raw associativity.
This is not yet associativity of full signed `realMul`.

`prover/reals/product-order.inc` proves multiplication by a positive part is
monotone, then derives `real-min-mul-nonnegative`. For `p = realPos(c)`, the
signed definition simplifies to

```
realMul(x,p) = realPositiveMul(x,p) - realPositiveMul(realNeg(x),p).
```

If `x <= y`, the first positive product increases and the subtracted product
decreases. Addition monotonicity and order reversal under negation then give
`x*p <= y*p`. No sign split on `x` or `y`, and no distributivity theorem, is
needed. Only the final minimum argument compares `x <= y` with `y <= x`.

The supporting recipes cache positive-product monotonicity, sum monotonicity,
the displayed signed simplification, and full nonnegative-multiplier
monotonicity. Generic union monotonicity lives in `prover/sets/algebra.c`.
Witness introduction and elimination for cut sums and products now preserve
the named rational operations themselves, rather than relying on a caller's
folding scope; fresh-state testing exercises this independently of earlier
lattice preparations.

Measured costs in the incremental test chain:

| Result | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| Raw positive-product associativity | 5,846 | 7,562 | 76,294 |
| Positive-part product associativity | 852 | 1,139 | 11,210 |
| Minimum under a nonnegative multiplier | 5,463 | 7,611 | 71,693 |

The minimum result includes construction of ten reusable recipes, rather than
measuring just their application. In its generation profile, positive-product
monotonicity accounts for 3,233 inclusive steps (including 2,532 for raw cut
monotonicity and 514 for union monotonicity). The signed difference recipe
accounts for 1,589 inclusive steps over its six uses. These nested generation
figures must not be added to one another or compared as exported counts.
The positive-associativity preparation is not a dependency of the minimum
statement, although their common decoding recipes are shared in this chain.

Fresh minimum construction exports 516,715 steps, including all prerequisites;
its proof is 5,195,476 bytes. `make check-reals` passes, including fresh and
incremental proofs, independent checking, and saved-theorem reuse. The final
source reorganization was additionally checked with fresh and incremental
minimum proofs, and `make check-real-complex-definitions` passes.


### Signed multiplication associativity and lemma lifetimes

Associativity extends the positive-product theorem one operand at a time.
Each sign split uses a proved template for the preceding stage; that stage's
theorem slot is released immediately after its successor has been stored.
The last stage is released after assembling the named associativity theorem.
These intermediate stages are not published as library metadata.

The reusable negation, normalization and positive-product laws are explicitly
retained library recipes. Ordinary temporary recipes still have a bounded
cache (256 entries in the standard mathematical CLI), and ending the scope
releases their theorem slots. Saving a theory no longer promotes every cached
recipe to a permanent lemma. Public fixed logical schemas are retained as
library facts; dynamically parameterized recipes opt in individually.
Certificate export independently discards unused steps and compacts slots.
Releasing a temporary theorem does not discard the derivation needed to
justify a later theorem.

Measured with this retention policy (`make check-reals`):

| Result | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| `real-neg-add` | 774 | 903 | 9,969 |
| `real-mul-neg` | 278 | 360 | 3,637 |
| `real-mul-assoc` | 7,192 | 11,231 | 94,217 |
| `fresh-real-mul-assoc` | 431,868 | 737,064 | 4,324,353 |

The fresh row includes all prerequisite development; other rows are additions
to the saved library in the test chain. Every certificate was independently
checked, and reloading each completed result exported four steps.


### Interfaces for the distributivity proof

`cut-add-member` says that sums of members belong to the sum cut. Only the
first input set needs to be a Dedekind cut. `cut-positive-mul-member` says the
same for products of positive members. Both enlarge the first member using
its cut's no-greatest-element property, then apply rational translation or
positive scaling. Higher-level proofs can use these results without opening
the existential definitions of the cut operations.

The rational library now exposes `rat-positive-scale` in the direct form
`a < b && 0 < c => a*c < b*c`. Its shared schema keeps the rational operations
folded independently of the caller's setup. `rat-add-dense` also packages the
existing two-midpoint construction `z < a+b => exists u,v. u<a && v<b && z<u+v`,
with rational witnesses. The cut-addition/rational-compatibility proof reuses
its explicit-witness interface. Density is not intended as a prerequisite of
distributivity: the cut-member rules above permit using actual rational sums
and products instead of introducing extra approximation witnesses.

Signed distributivity is now proved. The strictly positive cut theorem is
extended to zero one operand at a time, transported to positive real parts,
and then extended to signed arguments by additive cancellation without
further sign cases. The completed associativity proof already uses this staged
retention discipline rather than eight expanded sign cases.

The incremental test chain records preparation separately:

| Result | Exported steps | Generated steps |
|---|---:|---:|
| `preparation-rat-add-dense` | 2,191 | 3,023 |
| `preparation-rat-positive-scale` | 5,836 | 8,427 |
| `cut-add-member` | 2,273 | 3,155 |
| `cut-positive-mul-member` | 2,748 | 3,785 |

These counts include proving each named law, not merely applying it. Fresh
construction, continued construction, saved-result reuse and independent
certificate replay pass for both cut-member challenges. The real, rational,
and real/complex definition regression suites pass.


### Strictly positive cut distributivity

`cut-positive-distributive` proves
`cutPositiveMul(C, cutAdd(A,B)) = cutAdd(cutPositiveMul(C,A), cutPositiveMul(C,B))`
when all three arguments are cuts strictly above zero. Strict positivity is
expressed as failure of inclusion in the zero cut. The existing positive-member
lemma supplies rational anchors. `cut-max-member` combines two members into a
common upper member, represented explicitly by their rational maximum.

Both inclusions use the same positive-product witness lemma, including for
negative members of the product. Forward inclusion raises the two summands to
positive members and applies rational distributivity; reverse inclusion raises
the two product witnesses to a common first factor. Actual sums and products
are valid cut members by the previously proved endpoint lemmas. No density
argument is used.

On the saved associativity library with directed-cut preparation, the proof
exports **11,212** steps from **15,377** generated operations. Reusing the
positive-product witness lemma in both directions removed 952 exported steps
and 1,928 generated operations from the first implementation. Generation is
attributed as follows (disjoint outer scopes):

| Scope | Generated steps |
|---|---:|
| Reusable preparation | 3,188 |
| Obtain positive members | 955 |
| Forward inclusion | 5,513 |
| Backward inclusion | 5,648 |
| Remaining assembly | 73 |

Each inclusion releases its temporary slots immediately after producing its
subset theorem. Reusable witness schemas remain named library lemmas. Fresh
construction exports 344,554 steps, including prerequisites; both fresh and
continued certificates independently replay. The full real/rational suites
passed before the local sharing and lifetime optimizations, which were then
checked again on fresh and continued proofs. The subsequent nonnegative and signed extensions are described below.


### Nonnegative and signed distributivity

`cut-nonnegative-distributive` extends the strict cut theorem to include zero.
It handles one operand at a time, retaining just the current intermediate rule
and releasing it as soon as its successor is available. The zero branches use
cut addition's identity, cut multiplication's absorbing element, and closure
lemmas. They do not repeat the positive proof.

`real-positive-distributive` is the unconditional identity
`positiveMul(c, pos(a)+pos(b)) = positiveMul(c,a)+positiveMul(c,b)`.
Encoding and decoding use the existing boundary lemmas. The positive part of
a sum of positive parts is proved fixed using addition monotonicity and
normalization.

The signed `real-distributive` theorem needs no additional sign splits.
Positive decomposition gives the balanced equality
`pos(a+b) + (pos(-a)+pos(-b)) = (pos(a)+pos(b)) + pos(-(a+b))`.
Apply positive distributivity to this equation, then cancel the matching
terms to obtain additivity for a nonnegative multiplier. Finally express a
signed multiplier as the difference of its two positive parts. Four-term
addition interchange, subtraction of sums, translation invariance of
subtraction, and subtraction of differences are stored as reusable
additive-group recipes. This entire extension uses kernel equations without
reopening cut membership or rational arithmetic.

Incremental costs in the full real-library chain (prerequisites have their
own preceding entries):

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| `cut-nonnegative-distributive` | 9,262 | 13,875 | 120,390 |
| `real-positive-distributive` | 4,960 | 7,726 | 62,206 |
| `real-distributive` | 2,022 | 2,774 | 26,812 |
| `fresh-real-distributive` | 438,812 | 742,861 | 4,395,789 |

The fresh row includes all prerequisites. In a separate continuation starting
at the positive-real theorem, signed distributivity took 27,120 exported steps,
including additive-group prerequisites absent from that checkpoint. Its
profile separated 37,362 generated prerequisite operations, 4,745 operations
building the new algebraic recipes, and 134 for their final application.
These generation counts are not exported-step attribution.

The real, rational and real/complex definition suites pass, covering fresh
construction, continuation, saved-result reuse and independent replay. The
remaining original goals are the multiplicative-inverse law and the
carrier-universe statement requiring the previously discussed correction.


### Reciprocal-product upper bound

`cut-inverse-product-upper` proves that a valid cut multiplied by its
positive reciprocal is contained in `rationalCut(1)`. No positivity premise
on the original cut is required. In the positive-witness branch, a member
of the original cut lies below the reciprocal witness's exterior point;
positive scaling and the rational inverse law give the bound by one.
The other branches are negative or contradictory.

The proof reuses the rational positive-implies-nonzero recipe through its
public interface instead of deriving it again in the real library.
Starting from the saved signed-distributivity theory, it uses 6,551 exported
and 10,799 generated steps. A fresh construction uses 331,150 exported and
573,321 generated steps, including prerequisite theory. Both certificates
pass independent checking; loading the saved result exports four steps.
The reverse inclusion, and hence the real multiplicative-inverse challenge,
remain to be proved.


### Positive reciprocal-product identity

`cut-positive-mul-inverse` proves
`cutPositiveMul(A, cutPositiveInv(A)) = rationalCut(1)` under cut validity
and `not subset(A, rationalCut(0))`. Its upper inclusion is the preceding
saved theorem. For the lower inclusion, choose a positive member `b` of A.
For `0 <= z < 1`, set `delta = (1-z) * midpoint(0,b)` and use the existing
`cut-step-boundary` to find `p` inside A with `r = p+delta` outside A.
Then `b <= r`. The reusable rational theorem `rat-relative-gap` gives
`p > 0` and `z < p / r`. Rational product density supplies smaller positive
factors belonging respectively to A and its reciprocal. Negative z is
already in the product by its membership characterization.

The new rational theorem uses only ordered-field laws: strict scaling,
subtraction transfer, distributivity, and inverse cancellation. It costs
2,197 exported / 2,703 generated steps from the developed library. The cut
identity adds 9,309 exported / 14,425 generated steps after this rational
preparation; a fresh proof including all prerequisites costs 364,336
exported / 627,035 generated steps. Both have passed independent replay.
This finishes the raw cut identity; transporting it to signed real
multiplication is still outstanding.


### Totalized multiplicative inverse

`real-mul-inverse` is now proved. A shared nonnegative-product equation
identifies signed multiplication with positive multiplication. For a
positive input, that equation and the saved reciprocal decoder transport
`cut-positive-mul-inverse` through `realEncode`. Negative inputs reuse the
positive result at the negated input, using the existing inverse and
multiplication sign laws. The zero case uses normalization and annihilation.
No cut membership is reopened after the positive case.

The sign exclusion lemma (a nonzero, nonpositive real is negative) is now
shared by inverse involution and the multiplicative-inverse proof and lives
with the order library. The nonnegative-product form and positive inverse
identity are saved library recipes as well.

From the developed cut theory the proof exports 4,795 of 6,689 generated
steps. Fresh construction exports 442,187 of 759,013 generated steps,
including prerequisites, and passes independent checking. The carrier's
universe containment remains the only original statement awaiting a size
premise correction.

In the full incremental chain, where inverse involution has already prepared
the shared sign-exclusion lemma, `real-mul-inverse` exports 4,410 of 6,124
generated steps (56,678 certificate bytes). The final fresh regression
exports 442,187 of 759,004 generated steps. The real proof and real/complex
definition suites pass, including fresh construction, saved-result reuse,
and independent certificate replay.

The completion audit independently replayed all 198 incremental and fresh
certificates for the 99 implemented challenges. Ten early challenges lacked
fresh-from-axioms entries in the former manually maintained test list; those
proofs and saved-result reuse checks now pass too. Fresh coverage in
`tests/test-reals.py` follows the implemented catalog automatically, and the
suite asserts that each implemented challenge has both cost records.
`real-set-in-universe` remains explicitly unproved; its version 2 has the
user-approved omega-membership premise.


### Universe image closure

`univ-image` is a reusable library theorem:
`I in univ(Y) && all b in I. F(b) in univ(Y)` implies
`image(I,F) in univ(Y)`. The proof applies indexed-union closure to the
singleton values and unordered-pair closure to each singleton. It does not
require the function body itself to belong to the universe.
Independent replay passes both from developed theory (5,873 exported /
8,728 generated steps, including missing closure preparation) and from
bare axioms (106,871 / 153,840 including prerequisite theory). This is the
replacement interface needed for the carrier-surjection proof.

The full universe regression suite passes with `univ-image` included in
incremental and fresh runs. Once the primitive closure theorems are already
available, image closure costs 2,524 exported / 3,599 generated steps
(31,001 bytes). The regression exposed an older natural-cardinality helper
that reopened the cardinal predicate; it now specializes the saved
`card(toNat(x)) = toNat(x)` theorem with `toNat(x) = x` under naturality.
The updated real-carrier challenge dump prints exactly
`omega in univ(X) -> reals in univ(X)`. Its proof is not yet completed.


### Real carrier in positive indexed universes

The `real-set-in-universe` proof is implemented in
`prover/reals/carrier-universe.inc`. Universe ordering gives
`univ(0) in univ(X)` under the challenge premise. Since the rational carrier
is defined by selection from `univ(0)`, universe subset closure immediately
gives `rationals in univ(X)`.

The reusable recipe `real carrier universe from rational carrier.v1` then
uses powerset and subset closure to put `dedekindCuts` in the universe.
A rational cut's chosen endpoint belongs to the rational carrier; an
irrational cut's Kuratowski tag uses only two unordered-pair closures and
a singleton. Thus `realEncode` maps every cut into the universe. The
already-proved `univ-image` theorem puts the complete real carrier there.
No arithmetic identities or fresh surjection proof is needed.

The standalone fresh certificate exports 185,880 of 265,302 generated
steps including prerequisite universe theory, and passes independent
checking. The older 99-challenge audit above predates this final theorem.


### Completed real-library audit

All 100 currently declared real challenges are implemented. The final audit
independently replayed all 200 incremental and fresh certificates. The
corrected carrier statement additionally passes from a two-universe
foundation, where positive valid indices exist. Saved-result reuse is
checked by the regression suite. `make check-reals
check-real-complex-definitions` passes.

With universe-library preparation attributed to its own preceding entries,
`real-set-in-universe` exports 5,480 of 7,507 generated steps, with a
68,844-byte certificate. Its fresh one-universe proof exports 185,880 of
265,302 steps; the two-universe proof exports 186,859 of 266,981 steps.
The earlier omega-carrier and surjection routes were superseded by the
user-approved valid-positive-index statement; they are not additional
outstanding challenges.


### Simplified carrier statement

The public carrier challenge is now the nullary statement
`reals in univ(1)`. Version 4 replaces the version-3 conditional statement.
The general positive-index proof remains an internal derivation, and the
rational-carrier closure recipe remains reusable. The regression suite
keeps fresh one-universe checks for all other real challenges, rejects the
new carrier challenge on one-universe input, and proves it for finite,
omega, and V universe configurations.

### Maximum defined by duality

`realMax(x,y) = realNeg(realMin(realNeg(x),realNeg(y)))` now replaces the
cut-union definition (`definition.real.realMax.v2`). Rebuild real-library
snapshots when adopting this definition; the historical measurements above
refer to the previous definition and dependency order.

Commutativity and associativity transport the corresponding minimum laws
through negation. Idempotence uses minimum idempotence and negation involution.
Maximum selection uses minimum selection and order reversal under negation;
absorption and positive-part monotonicity use order linearity and selection.
There is no remaining maximum-as-cut-union bridge or cut-negation lattice
De Morgan proof. Supremum still uses the union of a family of cuts, with its
public upper-bound and least-upper-bound laws unchanged.

The complete incremental run, including separately attributed rational and
universe preparation, changes from 1,136,840 to 1,114,504 exported kernel
steps, and from 1,792,981 to 1,761,665 generated steps. The 100 real challenge
rows alone change from 393,261 to 370,884 exported steps. These totals include
new helpers; they do not count fresh-foundation regression proofs again.

| Challenge | Previous exported | Current exported |
|---|---:|---:|
| real-max-comm | 3,235 | 97 |
| real-max-idempotent | 2,844 | 12,538 |
| real-max-assoc | 3,102 | 439 |
| real-min-absorption | 3,901 | 7,394 |
| real-max-absorption | 3,903 | 1,013 |
| real-max-dual | 10,588 | 7 |
| real-min-mul-nonnegative | 9,222 | 8,012 |

Idempotence now prepares cut-negation validity and involution earlier; minimum
absorption prepares the reusable maximum-selection law and its order
prerequisites. Individual rows therefore measure incremental work in the
chosen build order, not only the final algebraic corollary. The duality theorem
also checks directly from axioms in eight exported steps.

Validation: all 100 incremental and 100 fresh real challenge proofs independently
checked, saved-theorem reuse passed, finite/omega/V carrier cases passed, and
the real/complex definition catalog test checks the new maximum definition.


### Complex proof development

`prover/prove-complex` uses the same checked certificate and saved-theory
interface as `prover/prove-reals`:

```
make definitions/build-complex-challenge prover/prove-complex check-solution
./definitions/build-complex-challenge cpx-pair-injective axioms.umd challenge.umd
./prover/prove-complex challenge.umd solution.ump --save-state complex-theory.umd
./check-solution challenge.umd solution.ump
make check-complex
```

The first 20 challenges cover pair validity, both projections and injectivity,
normalization, embedding normalized reals, projection validity, closure of all
six arithmetic operations, and addition commutativity. These cost 20,931
exported / 32,083 generated incremental steps, excluding the separately
reported real-library preparation. Addition commutativity itself costs 166
exported steps after real addition commutativity is prepared. The pair's real
and imaginary projections cost 2,962 and 2,803 steps; pair injectivity costs
1,918. The measured results are in `build/complex/check/costs.json`.

The pair proof shares a named payload-decoding recipe and obtains tag
separation from the general set-tag lemma and real-carrier membership. The
arithmetic closure proofs reuse pair validity. No additional axioms are
introduced. The tests independently replay all implemented incremental and
fresh-foundation proofs and check saved-theorem reuse.

The complex carrier challenge now states `complexes ∈ univ(1)` (version 2),
matching the real carrier theorem. This challenge and the full catalog require
at least two universes; other individual complex challenges work with one.
The next milestone reaches 36 independently checked challenges: reconstruction
from coordinates, additive group laws, multiplication associativity and
distributivity, conjugation laws, norm product identities, and compatibility
of addition, negation and subtraction with reals are now proved. The incremental
complex total is 41,311 exported / 64,602 generated steps, excluding separately
reported real-library preparation.

The shared real polynomial prover rearranges signed sums of products using
proved ring laws. Complex proofs expose coordinates once, then use this prover;
they do not reopen the tag encoding. Multiplication associativity costs 3,049
exported steps, distributivity 1,098, conjugation of a product 578, the
conjugate-product norm identity 643, and multiplicativity of squared norm 4,163.
Fresh-state tests also check that unary projection preparation is independent
of the order in which earlier challenges were proved.

Four further challenges bring the total to 40: multiplication compatibility
with reals (699 exported steps), multiplication by one (893), the imaginary
unit square (797), and zero inverse (402). Total incremental complex cost is
44,102 exported / 71,943 generated steps, with real multiplication-by-one
preparation reported separately. Every implemented challenge passes both fresh
and incremental certificate checking and saved-theorem reuse.

Zero inverse uses zero numerators directly, without unfolding or evaluating
the norm. The other three proofs use the coordinate projection interface and
named real arithmetic theorems.

The norm milestones bring the total to 42 checked challenges. Nonnegativity
costs 1,843 exported / 2,598 generated steps, including reusable real square
nonnegativity and positive-part lemmas. Zero characterization costs 3,903 /
5,918, including a reusable sum-of-squares zero lemma. The separately reported
real multiplicative-inverse preparation costs 34,762 / 55,196. Total incremental
complex cost is 49,848 exported / 80,459 generated steps.

The sum-of-squares argument bounds each square between zero and the sum. A
square vanishes only when its base vanishes, proved by multiplying by the
reciprocal under a nonzero assumption. Complex reconstruction then identifies
zero from its two coordinates. These are ordered-field arguments; they do not
unfold Dedekind cuts or the complex tags.

Five more challenges bring the total to 47. Incremental exported costs are:

| Challenge | Exported steps |
|---|---:|
| Multiplicative inverse | 1,885 |
| Inverse involution | 4,135 |
| Inversion agrees with reals | 1,573 |
| Division agrees with reals | 606 |
| Carrier membership | 4,348 |

The inverse computation expands coordinates once and uses the real polynomial
prover with the reciprocal norm as an opaque real atom. Involution and real
compatibility instead reuse a named inverse-uniqueness lemma. The carrier
membership proof uses the image definition and coordinate reconstruction.
All 47 pass incremental and fresh-state certificate checking and saved-theorem
reuse. Total incremental complex cost is 62,395 exported / 101,908 generated steps,
excluding real-library preparation. Only the carrier universe bound remains.


### Complete complex library

All 48 catalog challenges now pass incremental proof generation, independent
kernel replay, fresh-foundation proof generation, and saved-theorem reuse.
`make check-complex` checks exact catalog coverage, rather than only testing
whatever the prover currently marks implemented.

The final theorem is `complexes ∈ univ(1)`. It uses `reals ∈ univ(1)`, shared
universe closure under Cartesian products, and closure under Kuratowski pairs.
The real carrier proof also reuses that Kuratowski closure lemma. These helpers
live with the universe library in `prover/sets/universe-closure.inc`.

The complex library costs **73,777 exported / 119,254 generated kernel steps**
across its incremental challenges, excluding separately reported real and
universe preparation. The certificates total **948,600 bytes** in this run.
The carrier theorem contributes 11,382 exported / 17,346 generated steps,
including the new closure helpers. The remaining 47 challenges contribute
62,395 / 101,908.

The carrier theorem is independently checked from two-universe axioms and
from the `w` and `V` fragments. Construction rejects a one-universe request.
The other 47 challenges are independently checked from one-universe axioms.
The definition tests also check rejection with no universes and catalog
construction with insufficient universe strength.

The saved-carrier continuation test exposed an arithmetic recipe-registration
issue: `toNat` and `toInt` must remain named constructors even when supporting
lemmas are loaded. Registering those two boundaries in arithmetic preparation
fixes the continuation without changing the arithmetic proofs or axioms.

### Supremum interface and order-level optimization

The real catalog now has 102 challenges. The two additions are:

* `real-sup-maximum`: `realUpperBound(S,x) && x in S` implies
  `realSup(S) = toReal(x)`.
* `real-sup-pair`: `realSup(upair(toReal(x),toReal(y))) = realMax(x,y)`.

The greatest-member theorem uses only the public supremum upper/least laws,
normalization and antisymmetry. The singleton theorem now specializes it.
The pair theorem obtains its bound from linear order and maximum selection;
it does not reopen the cut-family construction. Normalizing both members is
necessary because `realUpperBound` checks that its set consists of reals.

Min translation now follows from order selection and addition monotonicity.
The former cut-addition/intersection proof path was removed. Its exported cost
fell from 5,270 to 4,282 steps; generated cost fell from 7,475 to 5,813.
The shared greatest-member abstraction increases singleton supremum from 3,274
to 3,330 exported steps. Including subsequent reuse, the original 100 real
challenges decrease from **370,942 to 369,814 exported steps**, and from
557,698 to 555,854 generated steps. The two additional challenge exports cost
4,138 steps (the general maximum theorem is already prepared by singleton),
so all 102 total **373,952 exported / 561,921 generated steps**. Complex
incremental costs remain unchanged. Fresh and saved-theory tests pass for all
102 real and 48 complex challenges, as do the definition-only catalog tests.

This experiment does not yet replace the arithmetic definitions. The checked
pair equation permits a later supremum definition of max with identical
semantics, but using both the old cut arithmetic and a second supremum
arithmetic proof development would add cost. A larger migration should replace
proof paths, not retain both as prerequisites.

A principled continuation is:

1. Keep the cut representation behind order/completeness. Construct supremum
   independently of max, avoiding a definitional cycle through upper bounds.
2. Package supremum monotonicity, union and cofinal-image laws with explicit
   nonempty/bounded hypotheses. Empty or unbounded suprema default to zero,
   so unrestricted versions of these laws would be false.
3. Prove that each normalized real is the supremum of its rational lower
   approximations. Use this as the reusable rational-to-real interface.
4. Define max by normalized-pair supremum, negation by suprema of negatives
   of rational upper approximations, and min by negation duality. Prove their
   order laws at the supremum level before specializing to finite sets.
5. Define addition by the supremum of sums of rational lower approximations.
   Define nonnegative multiplication similarly, including zero in the image;
   then derive signed multiplication algebraically. For positive inversion,
   use reciprocals of positive rational upper approximations, with zero and
   negative inputs handled separately.
6. For each replacement, measure boundedness, cofinality and shared-law
   preparation separately from applications, then remove superseded cut
   arithmetic and bridge lemmas. Preserve the public real/complex operation
   laws so complex proofs continue to use only their algebraic interface.

The measured savings above concern the implemented order-level change only;
no savings from the larger proposed migration are claimed.

### Supremum migration: shared foundation

The next migration stage adds both interfaces, with a single implementation:

```
realSup(S)
realSupOver(A, b. F(b)) = realSup(image(A,F))
```

Set supremum remains fundamental. It is convenient for order, inclusion,
unions, and the maximum of a finite set. The indexed form has a set domain and
one binding argument, and is convenient for arithmetic approximation families.
Its nonempty/bounded-real-set condition is exactly
`realSupDefined(image(A,F))`. The subsequent order migration makes both
interfaces normalize members through `realCut`, with invalid cut unions
encoding as zero. An unrestricted unary
binder would need an additional way to restrict its range to a set; the indexed
form makes that restriction explicit.

New checked challenges are:

* `real-sup-monotone`: inclusion preserves suprema when both sets satisfy
  `realSupDefined`.
* `real-sup-upper-characterization`: for a defined supremum,
  `realUpperBound(S,y) = realLe(realSup(S),y)`.
* `real-sup-rational-approximation`: `realSup(realCut(x)) = toReal(x)`.
* `real-sup-over-image`: the indexed interface agrees with the set interface.

Monotonicity and upper-bound characterization use the existing upper/least
laws and order transitivity. The reusable restriction and transitivity laws
for upper bounds are saved library recipes. The rational approximation proof
establishes the union-of-rational-cuts identity once, using downward closure
and openness. It then proves that the approximation family is a nonempty
bounded set of reals and applies the supremum construction. The identity is
also saved as a reusable library recipe.

These are foundation costs for the migration. Arithmetic definitions and their
existing proofs have not yet been replaced, so these additions do not claim an
arithmetic proof-size reduction. The remaining stages are cofinal/image laws,
then replacing the operation definitions and proofs without retaining a second
parallel arithmetic development. `Mathematics.md` is left for the author to
update.

Incremental costs after the previous 102-challenge library (including newly
needed helper preparation):

| Challenge | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Supremum monotonicity | 2,802 | 3,883 | 34,853 |
| Indexed supremum identity | 7 | 21 | 90 |
| Rational approximation | 6,480 | 8,817 | 81,918 |
| Upper-bound characterization | 2,068 | 3,042 | 25,967 |
| Added foundation total | 11,357 | 15,763 | 142,828 |

All previous real costs are unchanged. The 106 incremental real challenges
therefore total **385,309 exported / 577,684 generated steps**. All 106 pass
both fresh-foundation and incremental independent checking, and saved-theorem
reuse exports four steps each. All 48 complex challenges also pass. The binder
metadata is checked by the definition-only printing tests. Measurements are
recorded in `build/reals/check/costs.json`.

### Supremum migration: maximum and public order

The definitions now follow the intended acyclic dependency:

```
realSup(S) = realEncode(bigunion(image(S, b. realCut(b))))
realMax(x,y) = realSup(upair(toReal(x),toReal(y)))
realLe(x,y) = eq(realMax(x,y),toReal(y))
realLess(x,y) = not(realLe(y,x))
```

Supremum does not test `realSupDefined`: doing so would create a cycle through
upper bounds and order. Encoding already handles invalid unions by returning
zero. This also changes totalization on sets with non-real members: each member
is normalized by `realCut`, rather than the whole set being rejected. The
nonempty/bounded-real-set hypotheses on the supremum laws are unchanged.

The new `real-le-cut` challenge proves that public order agrees with inclusion
of decoded cuts. The proof builds the finite cut union, uses cut encoding
injectivity, and the general set identity
`subset(A,B) = eq(union2(A,B),B)`. Its saved library recipe is the boundary used
by existing representation-level order proofs; it does not use the public
linearity or maximum-duality laws. The set identity and unordered-pair
commutativity are now reusable lemmas in `prover/sets/algebra.c`.

Maximum selection under `realLe(a,b)` is now a direct definitional rewrite.
Maximum commutativity uses unordered-pair commutativity beneath supremum, with
no cut arithmetic. Maximum idempotence uses the finite cut union identity.
The old negation/min expression for maximum is a theorem, not a definition;
its proof uses order cases and the direct selection rule. In particular it
no longer prepares the general supremum upper-bound/leastness theory just to
prove duality.

The remaining arithmetic operations, including the intersection-based minimum,
have not yet been migrated. This stage preserves their public theorems and
replaces their uses of the old order definition with the saved cut-order
bridge. Rebuild real/complex theory snapshots when moving between the old and
new definition versions; the changed constructors have new recipe versions.

The incremental test order prepares cut validity before the cut-order bridge
and order transitivity. This keeps rational and universe prerequisites from
being misleadingly reported as the cost of transitivity. Fresh builds and
saved-state continuation are both tested.

Measured after migration, with cut prerequisites prepared before the new
`real-le-cut` challenge:

| Incremental library | Before exported / generated | After exported / generated |
| --- | ---: | ---: |
| Real challenges | 385,309 / 577,684 | 390,023 / 584,779 |
| Real chain including rational/universe preparation | 1,128,929 / 1,780,905 | 1,133,745 / 1,787,442 |
| Complex challenges | 73,777 / 119,254 | 78,191 / 125,070 |

The real catalog grows from 106 to 107 challenges. Certificate sizes for the
incremental real challenges are 4,795,402 → 4,859,281 bytes; the whole real chain
including preparation is 13,990,735 → 14,055,381 bytes. The complex challenge
certificates total 1,004,860 bytes. These totals include shared helpers when
first derived; they are not pure application costs.

Selected incremental costs (exported / generated):

* New cut-order bridge: **7,836 / 10,958**.
* Order transitivity: **1,651 / 2,395** (previously 1,747 / 2,476).
* Supremum upper bound: **10,439 / 13,811** (previously 12,509 / 16,625).
* Rational approximation: **5,254 / 7,292** (previously 6,480 / 8,817).
* Supremum of a pair: **7 / 21** (previously 4,134 / 6,061).

Fresh max commutativity is 5,569 → 3,039 exported steps; fresh max idempotence
is 350,625 → 344,585. In contrast, fresh distributivity grows from 438,721 to
443,312 exported steps: the changed foundation is not yet an overall arithmetic
optimization. The remaining arithmetic migration must be measured against this
baseline rather than treating the local savings as a global reduction.

All 107 real and 48 complex challenges pass independent checking, fresh
foundations, and saved-state reuse. Definition catalogs and binder/infix
printing tests also pass. No kernel, axiom, or `Mathematics.md` edits were made.


### Supremum migration: addition

Addition now has the definition

```
realAdd(x,y) = realSupOver(cartProd(realCut(x),realCut(y)),
                         (a,b). ratAdd(a,b))
```

The second argument binds one logical pair; there is no nested quantification
or nested supremum. Both input cuts already normalize the inputs. Closure of
addition uses the new `real-sup-over-valid` theorem, without opening cut
addition or proving boundedness again at each use.

`real-add-cut` is the exact, reusable equation connecting this definition to
`realEncode(cutAdd(realCut(x),realCut(y)))`. Its proof establishes the equality
of the two cut sets by translating rational-sum witnesses in each direction.
`rational_operation_cut` shares the decoder law for rational operation values.
The bridge and its underlying family equality are saved library recipes.

Real addition commutativity works directly beneath supremum: the rational
image of A × B equals the rational image of B × A after swapping coordinates
and applying rational commutativity. The image lemma has one shared membership
transformation, instantiated in both directions. Its implementation also
supports rational multiplication for the subsequent product migration. Raw
cut-addition commutativity now uses that same image lemma and the bridge; its
old separate witness-swapping derivation was removed.

Associativity, zero, inverse, and other existing field proofs still use the
cached bridge to their cut-level lemmas. They do not repeat the bridge's
witness argument at each call. Thus this stage changes the public definition
and shares the commutativity reasoning, but it has not yet replaced the
remaining cut-level arithmetic development with general supremum/cofinality
proofs. Negation, positive multiplication, and inversion remain to migrate.

The new proving code is in `prover/reals/supremum-arithmetic.inc`.
The binder-supremum definition recipe was also made static: the definition
registry retains recipe descriptors, so a stack-local descriptor could fail
when several callers built the complete challenge catalogue in one process.

Final measurements for the addition stage:

| Incremental library | Before exported / generated | After exported / generated |
| --- | ---: | ---: |
| Real challenges | 390,023 / 584,779 | 400,464 / 600,572 |
| Real chain including prerequisite preparation | 1,133,745 / 1,787,442 | 1,144,180 / 1,804,110 |
| Complex challenges | 78,191 / 125,070 | 78,788 / 122,275 |

The real catalog grows from 107 to 109 challenges. Real challenge certificate
bytes are 4,859,281 → 4,991,691; the full real chain is
14,055,381 → 14,187,700 bytes. Complex challenge certificates grow from
1,004,860 to 1,013,441 bytes.

The new cut bridge costs **7,084 exported / 10,478 generated** steps.
Incremental addition commutativity costs **4,620 / 7,060**, including preparation
of its reusable rectangular-image lemma (previous cut-based proof: 2,954 /
4,510). Sharing its forward witness transformation reduced the new proof from
5,263 / 8,094. Associativity changes from 3,978 / 5,375 to 4,042 / 5,470;
zero from 5,805 / 8,411 to 5,814 / 8,420; inverse from 7,101 / 12,054 to
7,111 / 12,064. These are incremental entries, including helpers first used
there, not isolated lemma-application counts.

This stage therefore costs **10,441 additional exported real steps** overall.
It is not yet a proof-size optimization: it establishes the supremum-based
operation and shared rational-image reasoning while the remaining field proofs
still use cut bridges. All **109 real and 48 complex challenges** pass fresh
builds, saved-theorem reuse, and independent replay; the complete definition
catalogues and arithmetic-notation tests pass as well.

### Direct real addition proofs

The addition proofs now use a shared lower-approximation interface,
`real-add-lower`. It characterizes membership of `z` in `realCut(realAdd(a,b))`
by rational approximants from `realCut(a)` and `realCut(b)` whose sum exceeds
`z`. The representation bridge is proved once in this library recipe.

Associativity, monotonicity, the zero identity, and the additive inverse now
operate on real sums through this rule. Their former raw-cut proofs were
removed, rather than retained alongside the real proofs. The negation side of
the inverse proof likewise has a shared lower-approximation rule. The rational
regrouping, midpoint, and grid-crossing arguments remain the mathematical work;
there is no repeated encoding and decoding of whole arithmetic expressions.
Input normalization follows directly from the supremum definition of addition.

The remaining cut-level distributivity proof obtains its zero identity from
the public real theorem through a compatibility adapter. This adapter remains
necessary while multiplication and distributivity still use raw-cut proofs.
Likewise, rational compatibility of addition and the foundational derivation
of the lower-approximation interface still use the cut bridge. This milestone
is not a completed migration of all arithmetic to general supremum laws.

`tests/test-reals.py` prepares `real-add-lower` before the zero and associativity
challenges, so its cost is recorded separately. All 110 real and 48 complex
challenges are independently checked, including fresh-foundation derivations
and reuse of saved theory states.

With the lower-approximation challenge prepared first, the measured exported
kernel steps are:

| Incremental challenge | Before this refactor | Direct real proofs |
| --- | ---: | ---: |
| Lower-approximation interface | — | 827 |
| Addition associativity | 4,042 | 3,936 |
| Minimum translation (including addition monotonicity) | 5,734 | 5,677 |
| Addition zero | 5,814 | 5,986 |
| Additive inverse | 7,111 | 7,314 |
| Nonnegative cut distributivity (including compatibility preparation) | 9,408 | 10,050 |
| Real distributivity | 2,035 | 2,011 |

The full real challenge sequence changes from **400,464 exported / 600,572
generated steps, 4,991,691 bytes** to **402,021 / 602,946, 5,012,420 bytes**.
Including prerequisite preparation, it changes from **1,144,180 / 1,804,110,
14,187,700 bytes** to **1,145,736 / 1,805,574, 14,208,431 bytes**.
Complex challenges change from **78,788 / 122,275, 1,013,441 bytes** to
**78,647 / 122,180, 1,011,539 bytes**.

Thus the migrated arithmetic arguments have approximately the former costs,
with small savings in associativity and monotonicity, but the complete
sequence is not smaller yet. The shared interface and compatibility adapter
are explicitly included in these totals.

### Real inverse without per-proof representation transport

The inverse argument now consumes the rules in
`prover/reals/lower-approximation.inc`: real exterior bounds, rational grid
crossing, negation membership, and extensionality for a closed arithmetic
operation equal to zero. The last rule turns the two inclusion results directly
into the real equality. Its builder handles injectivity and normalization once
and can be instantiated for addition or multiplication. Cut validity is likewise
discharged in the real-facing bound and grid rules.

`addition_inverse` no longer creates a second generic inverse theorem and then
instantiates that theorem at `X`. The public theorem store already retains the
result. There is also no intermediate conversion from a proved equality
proposition to a kernel equality and back. The negation membership template uses
two parameters rather than packing them into a three-parameter template.

A controlled comparison runs the original cut implementation and the new real
implementation against the same pre-inverse saved theory. Export provenance
separates the new reusable interface preparation from the actual argument:

| Part | Original cut implementation: exported / generated | New real implementation: exported / generated |
| --- | ---: | ---: |
| Sum lies below zero | 4,240 / 7,170 | 4,197 / 7,135 |
| Every negative rational is below the sum | 2,617 / 4,311 | 2,597 / 4,174 |
| Other setup and conclusion | 254 / 583 | 49 / 76 |
| New reusable interface preparation | — | 608 / 1,018 |
| Complete certificate | 7,111 / 12,064 | 7,451 / 12,403 |

Thus the new argument **including its conclusion** costs **6,843 exported /
11,385 generated steps**, compared with **6,857 / 11,481** for just the two
mathematical halves of the original cut proof. Each half is cheaper, and the
real equality follows directly. The first-use certificate is still larger
because it includes the 608-step interface preparation; those steps are not
hidden in the argument comparison. Both comparison certificates were
independently replayed by the kernel checker.

The final full run passes all 110 real and 48 complex challenges, their fresh
foundation builds, saved-state reuse, and independent checking. Relative to the
preceding migration milestone, the real sequence changes from 402,021 / 602,946
steps (5,012,420 bytes) to 402,158 / 603,074 (5,014,242 bytes), including the new
interface preparation. Complex challenges change from 78,647 / 122,180
(1,011,539 bytes) to 78,646 / 122,176 (1,011,510 bytes).

### Addition zero, associativity, and rational compatibility

The zero identity now uses saved real-level rationality, downward closure, and
no-greatest-approximation rules. A closed-result extensionality rule concludes
`realAdd(x,0) = toReal(x)` directly from the inclusions. The proof no longer
builds a separate generic zero theorem, instantiates it back at `X`, or performs
an equality-proposition/kernel-equality round trip.

Associativity uses a saved equality rule for two results of a closed binary
operation. The general set library now provides `set_equal_membership_fact`,
which returns `true = eq(A,B)` without eliminating the equality predicate.
The existing exact-equality API remains available. This avoids eliminating and
then immediately reintroducing equality in the real proof.

Rational compatibility is now proved in `prover/reals/rational-addition.inc`
using the real sum membership interface and a saved rational-input membership
rule. The former cut proof has been removed. `real-cut-add-rational` is derived
from the real theorem as a compatibility adapter. The incremental test order
was changed accordingly: real compatibility is proved before its cut adapter.

First-use incremental costs, including the new reusable preparations:

| Challenge or group | Before: exported / generated | After: exported / generated |
| --- | ---: | ---: |
| Addition zero | 5,986 / 8,805 | 6,065 / 8,784 |
| Addition associativity | 3,936 / 5,306 | 3,950 / 5,306 |
| Rational addition and cut compatibility together | 4,143 / 6,120 | 4,630 / 6,731 |
| Additive inverse | 7,451 / 12,403 | 7,442 / 12,394 |

The complete real challenge sequence changes from **402,158 / 603,074 steps,
5,014,242 bytes** to **402,522 / 603,397, 5,018,987 bytes**. Complex challenges
remain **78,646 / 122,176**, with 1,011,509 bytes. These totals include interface
preparation and compatibility adapters; this stage is not an overall certificate
size saving.

The new zero and rational proofs have explicit interface-preparation and
argument profiling scopes. In a controlled zero run, the interface costs 3,021
exported steps and the argument costs 3,098, plus 33 other steps. The old raw
zero argument includes helper construction inside its body, so comparing its
5,654-step body directly with the new 3,098-step body would incorrectly present
moved preparation as a saving.

All 110 real and 48 complex challenges pass incremental builds, fresh
foundations, saved-state reuse, and independent kernel checking. The shared
set-library change also passes the core logic and mathematical-recipe tests,
including rejection of an invalid membership callback. Positive multiplication
associativity and distributivity remain cut-level proofs followed by transport;
they are the next substantial migration target.

### Direct positive multiplication associativity and monotonicity

Positive multiplication now has a compositional real-level approximation
interface in `prover/reals/positive-product.inc`. Its observation of an input
`x` is `realCut(realPos(x))`. A product result is fixed by `realPos`, and this
fact is built into the saved membership rule. Therefore an intermediate
product can be used by the next multiplication without a normalization step
in the arithmetic argument. The introduction helpers share their witness
handling with the remaining cut-level clients.

`product-associativity.inc` now regroups witnesses directly in real positive
multiplication. It reuses the existing real positive commutativity theorem and
concludes with a prepared real equality rule. The obsolete raw associativity
proof and its `cut-positive-mul-assoc` challenge were removed: that stronger
arbitrary-set statement had no remaining clients. The public
`real-positive-mul-assoc` statement is unchanged. There are now **109 real
challenges**, with the same 48 complex challenges.

Positive-product monotonicity was migrated to the same interface in
`product-order.inc`. The old raw monotonicity theorem and its real transport
were removed. The resulting real monotonicity theorem is still reused by the
signed multiplication-order development.

| Positive associativity | Exported | Generated | Bytes |
| --- | ---: | ---: | ---: |
| Previous cut theorem | 6,909 | 9,145 | 89,240 |
| Previous real transport | 2,380 | 3,876 | 29,550 |
| Previous combined path | 9,289 | 13,021 | 118,790 |
| Direct real proof, including preparation | 8,762 | 11,983 | 113,220 |

Export provenance splits the new certificate into **2,625 steps of reusable
interface preparation**, **6,127 argument steps**, and **10 other steps**.
The old cut theorem also included helper preparation, so its whole cost is not
an isolated mathematical-argument baseline.

The real challenge sequence changes from **402,522 exported / 603,397 generated
steps, 5,018,987 bytes** to **402,030 / 602,357, 5,013,936 bytes**. The comparison
includes both old associativity challenges on the old side. The complex
sequence is unchanged at **78,646 / 122,176, 1,011,509 bytes**. Signed real
associativity remains 6,924 / 10,909 steps; it consumes the same public positive
associativity theorem regardless of how that theorem was proved.

All 109 real and 48 complex challenges pass incremental proofs, fresh
foundations, saved-state reuse, and independent checking. Positive
multiplication's definition is unchanged in this stage, and positive
distributivity still transports a cut theorem; those are not claimed as migrated.

### Supremum definition of positive multiplication

`realPositiveMul` now has definition version 2. For inputs `x,y`, let

```
D = select(cartProd(realCut(realPos(x)), realCut(realPos(y))),
           p. 0 < p0(p) && 0 < p1(p))
realPositiveMul(x,y) = realSup(union2(singleton(0),
                                    image(D, p. ratMul(p0(p),p1(p)))))
```

The explicit zero handles an empty set of positive approximation pairs.
The definition adds no axioms. The proof in
`prover/reals/supremum-product.inc` establishes once that the union of the
family's decoded cuts is the former positive product cut. Its family lemma
works for arbitrary source sets; cut validity is not part of its premises.
The saved encoding equation lets the remaining cut-level proofs consume the
new definition without reopening its set/image/selection witnesses.

All former consumers that opened positive multiplication as an encoded cut
now use that equation explicitly. Positive-product normalization instead uses
supremum validity directly, with its own saved two-argument rule. The bridge
uses projected formal arguments to avoid exposing the body of `realPos` during
identity expansion under a caller's folding scope; fresh builds exercise this
case rather than relying on prior theorem preparation.

| Incremental challenge | Before: exported / generated | After: exported / generated |
| --- | ---: | ---: |
| Multiplication commutativity, including initial bridge preparation | 4,222 / 6,157 | 12,978 / 19,058 |
| Positive multiplication associativity | 8,762 / 11,983 | 8,576 / 11,753 |
| Minimum under nonnegative multiplication | 7,869 / 11,535 | 10,682 / 15,420 |
| Positive distributivity | 1,442 / 2,531 | 1,439 / 2,542 |
| Signed multiplication associativity | 6,924 / 10,909 | 6,909 / 10,858 |
| Signed distributivity | 2,009 / 2,743 | 2,030 / 2,781 |

The extra cost at minimum compatibility is principally first-use context
propagation for the new definition: the `realPositiveMul` context derivation
changes from 223 to 4,281 generated calls. That derivation is nested inside the
`realMul` context proof; its cost must not be added a second time. The
minimum challenge's own exclusive profile count remains 199 calls.

The complete real challenge sequence changes from **402,030 exported / 602,357
generated steps, 5,013,936 bytes** to **413,694 / 619,225, 5,162,873 bytes**.
Complex challenges change from **78,646 / 122,176, 1,011,509 bytes** to
**79,368 / 123,231, 1,022,147 bytes**. These totals include all initial bridge
and context preparation. This is a definition migration, not a size saving.

All 109 real and 48 complex challenges pass fresh foundations, incremental
proofs, saved-state reuse, and independent checking. The direct positive
associativity and monotonicity proofs continue to use the same real-level
approximation interface. Positive distributivity still uses a cut-level
argument; changing the definition does not by itself migrate that proof.

### Retiring the positive-product compatibility bridge

The old selection-based `cutPositiveMul` definition has been removed.
`realProductLowerSet(D,E)` names the union of decoded cuts of
`{0} ∪ {u*v | u ∈ D, v ∈ E, 0 < u, 0 < v}`, exactly the union used by
`realSup`. Its membership formula is proved directly from the union, image,
selection, and rational-cut membership laws. There is no intermediate
extensional equality to a second product construction.

The saved `real positive product cut encoding` recipe and the approximation
family conversion recipe are gone. The remaining low-level arithmetic
arguments use this actual lower set. Connecting them to the scalar product
only unfolds `realPositiveMul` and `realSup`, then folds the name of their
existing union. This still uses the representation of supremum; it does not
claim that every arithmetic proof is now abstract order reasoning.

Commutativity, zero, one, rational compatibility, distributivity, inverse, and
the shared real approximation interface all use this path. The reusable
rational-witness arguments remain single proofs. The historical
`cut-positive-*` challenge command names are retained, but their statements
now refer to `realProductLowerSet`; affected challenge metadata versions and
lower-set recipe identities have been updated.

The definitional unfold is packaged with projected formal parameters to keep
`realPos` intact during identity substitution. Unlike the retired bridge, its
proof consists only of definition unfolding/folding. No independently
constructed product set occurs in it.

| Incremental challenge | Before: exported / generated | After: exported / generated |
| --- | ---: | ---: |
| Multiplication commutativity, including membership preparation | 12,978 / 19,058 | 11,859 / 17,923 |
| Product lower-set validity | 12,067 / 17,281 | 11,456 / 16,447 |
| Nonnegative lower-set distributivity | 10,050 / 15,650 | 12,205 / 18,382 |
| Positive real associativity | 8,576 / 11,753 | 8,311 / 11,476 |
| Minimum under nonnegative multiplication | 10,682 / 15,420 | 10,576 / 15,287 |
| Positive real distributivity | 1,439 / 2,542 | 1,439 / 2,542 |

The complete real challenge sequence changes from **413,694 exported /
619,225 generated steps, 5,162,873 bytes** to **413,079 / 618,839,
5,152,289 bytes**. The complex sequence changes from **79,368 / 123,231,
1,022,147 bytes** to **79,373 / 123,236, 1,022,208 bytes**. These are the same
incremental challenge sequences used above, with separately staged library
preparation excluded on both sides. The saving is modest; not every individual
challenge becomes smaller.

All 109 real and 48 complex challenges pass incremental proofs, fresh
foundations, saved-state reuse, and independent checking. Definition-only
catalog tests also assert that the old `cutPositiveMul` is absent and the
new lower-set definition is a union of decoded approximation cuts.

### Completing the supremum arithmetic migration

The remaining selection-based `cutAdd`, `cutNeg`, and `cutPositiveInv`
constructors have been removed. Addition's lower-set membership formula is
now derived directly from its rectangular rational image. Negation and
positive reciprocal share the unary-family membership proof in
`prover/reals/supremum-unary.inc`; reciprocal adds the zero branch.
Their named lower sets are precisely the decoded unions used by `realSup`.

Negation is `realSup(realNegFamily(realCut(x)))`. The positive inverse branch
is `realSup(realInverseFamily(realCut(x)))`; the zero and negative branches
reuse this definition and negation. The former addition-family extensional
conversion and addition-to-cut encoding recipes are gone. Unfolding these
scalar operations to their actual lower unions uses only definition equations.
The reusable lower-set proofs of distributivity and reciprocal multiplication
therefore no longer translate between independently constructed arithmetic
objects.

Minimum is now defined as `realNeg(realMax(realNeg(x),realNeg(y)))`.
`prover/reals/supremum-lattice.inc` establishes maximum associativity from the
finite-supremum union and derives minimum's commutativity, idempotence and
associativity by duality. The order/minimum characterization uses negation's
order reversal and the maximum-selection equation. The old intersection-based
minimum proofs and the dependency of maximum associativity on minimum have
been removed. The basic cut intersection validity theorem remains useful
independently of arithmetic.

The general closed-operation normalization recipe now explicitly supports
minimum and maximum and rejects unsupported operations. Definition catalog
tests check the new supremum/duality definitions and the absence of all four
retired arithmetic constructors. Legacy challenge command names containing
`cut` are retained; their statements use the new lower sets. The changed
`realNeg`, `realInv`, and `realMin` definitions have new metadata versions.
Rebuild real/complex theory snapshots made with the older definitions; new
snapshots support the same incremental save/load workflow.

Dedekind cuts still implement supremum and the foundational order facts. The
migration removes the parallel arithmetic constructions, not the underlying
model of real numbers.

| Complete incremental challenge sequence | Before: exported / generated | After: exported / generated | Proof bytes before → after |
| --- | ---: | ---: | ---: |
| 109 real challenges | 413,079 / 618,839 | 408,457 / 613,331 | 5,152,289 → 5,096,459 |
| 48 complex challenges | 79,373 / 123,236 | 80,467 / 125,280 | 1,022,208 → 1,035,371 |

Together this saves **3,528 exported steps**, **3,464 generated calls**, and
**42,667 bytes** in the same challenge sequences. As above, separately staged
preparatory challenges are excluded on both sides. Per-challenge changes
include dependency movement: the later `real-max-assoc` row is now a four-step
reuse because `real-min-assoc` already established it; it is not a four-step
proof of associativity. Similarly, the earlier minimum idempotence row now
includes negation preparation, and the old addition bridge's membership work
is now charged to the first sum-membership client.

Validation: `make -j2 check-reals check-complex check-real-complex-definitions`
passes. All challenges are proved both incrementally and from fresh axioms,
independently replayed, and reloaded from saved theory states. The final build
uses the normal `-O2 -g -Wall -Wextra` flags and reports no compiler warnings.
`Mathematics.md`, the kernel, and the axioms are unchanged by this migration.
