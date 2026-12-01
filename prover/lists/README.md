# Finite lists

Lists are set-sized function graphs with a natural-number domain. The elements
are arbitrary objects, and there is no universe assumption. This module uses
only the **finitary** axioms, with the existing function, cardinality and
integer arithmetic libraries.

The definitions are in [`definitions/lists.c`](../../definitions/lists.c).
A list is its graph itself, not a pair containing a separate length.

```
isList(x)          = function(x) && natural(domain(x))
toList(x)          = ite(isList(x), x, 0)
listLength(x)      = domain(toList(x))
list_singleton(x)  = singleton(pair(0,x))
listCons(x,ys)     = listConcat(list_singleton(x),ys)
listSnoc(xs,y)     = listConcat(xs,list_singleton(y))
listMap(xs,F)     = functionGraph(listLength(xs), i. let(graphApply(toList(xs),i), F))
```

`0` is the empty graph and the empty list. For `n = listLength(a)` and
`m = listLength(b)`, concatenation is `functionGraph(n+m, body)`, with

```
body(i) = ite(i ∈ n,
              graphApply(toList(a), i),
              graphApply(toList(b), i-n))
```

The branch at the join belongs to the second list. Every entry is retained;
this is ordinary list concatenation, unlike walk concatenation which merges a
shared endpoint. A singleton stores its input unchanged. Invalid list arguments
normalize to the empty list, and no value law is claimed outside a list's domain.

`listMap` binds one element in its second argument. Its internal index binder
rebases F with `ctxKeep`, preserving the element binder and the caller's free
context. Its validity, length, value, singleton, concatenation and cons laws
are ordinary finitary library proofs. The 4CT compiler specializes these
proved laws; no list-map admissions remain. The implementation in `maps.inc`
shares this module's function-extensionality and interval helpers.

Equal-length splits have the reusable `list-concat-equality` law. With
X=(a,b), Y=(c,d), it says:

```
listLength(a) = listLength(c) =>
  ((listConcat(a,b) = listConcat(c,d)) =
   ((toList(a) = toList(c)) && (toList(b) = toList(d))))
```

The split-length condition is essential: equal whole lists can have different
split positions. Its proof uses function extensionality and concatenation
indexing, with addition cancellation for the suffix lengths, without induction.
The 4CT equality shortcut specializes this theorem.

`list-prefix-count-cons` and `list-prefix-rank-cons` provide the counting
interface for scans that advance an auxiliary stream only on selected elements.
For `natural(n)` and `n subset listLength(l)`, the rank below `succ(n)` in
`cons(a,l)` is `ite(let(a,P), natSucc(r), r)`, where `r` is the rank below `n`
in `l`. Here rank means `natCard(intersect(select(listLength(l), i. P(l[i])),n))`.
The predicate body is arbitrary and is rebased with `ctxKeep`; malformed list
arguments are normalized. Proofs live in `counts.inc`, using generic selected
natural-prefix cardinality from `prover/sets/finite-count.inc`.

## Proved interface

Use `require_list_theorem` to fetch or build a named challenge theorem.
`list_truth` specializes its exposed formula; `list_equation` gives an exact
kernel equation for an unconditional equality theorem. The API is in
[`theorems.h`](theorems.h).

- `list-cons-concat`: `concat(cons(a,b),c) = cons(a,concat(b,c))`.
- `list-tail-bounded-value`: successor lookup in a list equals lookup in its
  tail, with each out-of-domain lookup explicitly padded by zero. It covers
  empty and malformed input without claiming an arbitrary graph value is zero.
- `list-graph-shape`, `list-graph-cons`: a function graph on a natural domain
  is a list of that length; the graph on `succ(n)` splits into its value at zero
  and the graph of the successor-shifted body on `n`. The second argument binds
  an index. General pointwise graph congruence is `fun_graph_congruence` in
  `prover/sets/graphs.h`, with no natural-domain restriction.
- `list_graph_snoc(s,n,body)` is a cached guarded equation:
  `natural(n) -> functionGraph(succ(n),body) =
  listSnoc(functionGraph(n,body),let(n,body))`.
  It uses function/list extensionality rather than induction. This is useful
  when identifying recursively appended lists with indexed function graphs;
  the 4CT endpoint proof applies it twice per abstract induction step.
- `list-map-empty`: mapping any body over zero gives zero.
- `list-map-valid`, `list-map-length`: any body produces a valid list with
  unchanged normalized length.
- `list-map-value`: X=(list,index), Y is the element binder body. At an index
  in the list's length, the result is `let(graphApply(toList(list),index),Y)`.
- `list-map-singleton`: mapping a singleton evaluates the body once.
- `list-map-concat`, `list-map-cons`: X=(a,b) or (element,tail), Y is the
  element binder body. These are unconditional kernel equalities; invalid
  list arguments retain their normal `toList` behavior. Concatenation follows
  from the shared domain/value interface and function extensionality; cons
  is derived from concatenation and singleton, with no second induction.
- `list-empty`, `to-list-valid`, `to-list-identity`, `to-list-idempotent`.
- `list-length-natural`, `list-length-normalized`, `list-length-empty`,
  `list-length-valid`: length equals the domain under `isList`.
- `list-singleton-valid`, `list-singleton-length`, `list-singleton-value`,
  `list-singleton-image`.
- `list-concat-valid`, `list-concat-length`, `list-concat-normalized`.
- `list-concat-value`, `list-concat-left-value`, `list-concat-right-value`.
  These take X=(a,b), Y=i. The right-value law says that for i∈listLength(b),
  the concatenation at listLength(a)+i equals toList(b) at i.
- `list-concat-empty-left`, `list-concat-empty-right`: the result is `toList(x)`.
- `list-concat-assoc`: unconditional; X=(a,b), Y=c.
- `list-cons-valid`, `list-snoc-valid`, `list-cons-length`, `list-snoc-length`,
  `list-cons-head`, `list-snoc-last`. Cons takes (element,list); snoc takes
  (list,element). Length increases by `natSucc`.

- `list-cons-tail-value`: X=(head,tail), Y=i. Under i∈listLength(tail),
  evaluation of cons at ordSucc(i) equals evaluation of toList(tail) at i.
  This is a function-value theorem; it does not assert a value outside the domain.

- `list-snoc-old-value`: X is the list and Y=(value,index); an index in
  `listLength(X)` retains its value from `toList(X)` after snoc.
- `list-snoc-image`: its image is the old normalized list image union the
  singleton of the appended value.
- `list-snoc-characterization`: X=(list,value), Y is a candidate function.
  Its domain and old/final values uniquely determine it as the snoc result.

- `list-concat-image`: the image of concatenation is the union of the images
  of its normalized inputs. `list-snoc-image` specializes it using singleton
  image; there is no separate snoc range proof.
- `list-finite`, `list-image-finite`, `list-cardinality`,
  `list-image-cardinality`: normalized lists have finite graphs and images;
  graph cardinality equals length, image cardinality is at most length.
- `finite-list-enumeration`: every finite set has an injective list enumerating
  it, with length equal to its cardinality. This uses the existing cardinal
  bijection, not a second enumeration construction.
- `finite-list-image`: a set is finite iff it is the image of a list.

### Bounded sequences

[`sequences.inc`](sequences.inc) contains the common bounded induction:
`natural(n) && P(0) && (all i in n. P(i) => P(ordSucc(i))) => P(n)`.
The challenge is `bounded-induction`; X is n and Y binds the predicate argument.
Predicate evaluation is rounded, as for all other binder predicates.

`finite-predicate-chain` specializes this to rounded `graphApply(Y,i)`.
`finite-sequence-constant` specializes it to equality with the initial value.
Both accept **arbitrary graphs** and a natural bound X; neither requires a list
or a well-formed function. Jordan delegates its same-named statements to these
basic results. `list-index-induction` substitutes `listLength(X)` for the bound
and discharges naturalness, so it needs only the base and step predicates.
It is index induction through the length, not a separate structural list
induction theorem.

The cardinal library remains independent of lists. Its finite-function facts
are in [`finite-functions.inc`](../sets/finite-functions.inc); the thin list
specializations are in [`finite.inc`](finite.inc). See
[the consolidation record](Consolidation.md) for the dependency layout and costs.

The C helpers `list_function` and `list_from_function` unpack/pack list
validity while preserving the caller's guard. Indexing remains `graphApply`;
there is no separate list application or extensionality operation.

The set library provides `set_image_singleton`, and the function library
`fun_graph_singleton`, for evaluating a binder over a singleton domain.
The general graph library also supplies `fun_extensionality(g,h)`: functionality,
equal domains, and equal values on that domain imply equal graphs. It is a
checked reusable recipe, independent of the list module. Its proof uses edge
membership and the pair projection laws; it assumes no pair eta law.

Associativity uses the existing disjoint translated-natural-interval theorem.
It partitions an index into the first, second or third input, applies the
prepared indexing laws, and finishes by graph extensionality. It does not unfold
the construction of integers, use a new induction, or depend on geometric walks.
Consumers can work with concatenation as a monoid and use the shared function
interface for indexing, images, and extensionality.

## Build and check

```
make definitions/build-list-challenge prover/prove-lists build-axioms check-solution
./build-axioms --fragment finitary build/lists.umd
./definitions/build-list-challenge list-concat-assoc build/lists.umd build/list-assoc.umd
./prover/prove-lists build/list-assoc.umd build/list-assoc.ump
./check-solution build/list-assoc.umd build/list-assoc.ump
```

The builder accepts `-` for input/output. The prover has the standard
`--save-state` support; named definitions, proofs and recipes are reused from
loaded theory dumps. There are no extra list axioms.

`make check-lists` verifies all 56 results in fresh, continuation and saved-result
reuse modes using finitary axioms, and independently checks each certificate.
To inspect a result or measure a local change:

```
python3 tools/proof-search.py --family lists --kind theorem
python3 tools/proof-dev.py lists list-concat-assoc --fragment finitary --mode verify --profile
```

## Verification and costs

The initial verification on 2026-11-16 passed all 25 challenges in continuation,
fresh and saved-result reuse modes, each with an independently checked proof.
All runs start from finitary axioms. The definition regression also checks that
challenge construction adds no axioms, needs no universe symbols, is idempotent,
and supports standard input/output.

The following counts are incremental in the order listed above, including any
prerequisites first built by that group:

| Group | Exported steps | Generated kernel calls |
| --- | ---: | ---: |
| Normalization and length | 25,613 | 36,302 |
| Singleton | 40,050 | 56,936 |
| Concatenation validity, length and normalization | 153,518 | 219,288 |
| Concatenation indexing | 34,579 | 57,302 |
| Empty identities | 13,918 | 19,560 |
| Associativity | 10,006 | 17,609 |
| Cons and snoc | 3,884 | 5,501 |
| Total | 281,568 | 412,498 |

The continuation certificates total 2,901,986 bytes; proof generation uses about
0.61 CPU seconds here, excluding compilation and checking. This sum describes
the 25 separate continuation exports, not a single combined certificate.
Concatenation validity is mostly preparation: of its 218,818 generated calls,
218,054 belong to named prerequisites (including natural recursion and the
translated-natural-interval theorem), 758 to the target builder and 6 outside
named builders. It is not a 153k-step standalone list argument.

Associativity alone from bare finitary axioms exports 202,845 steps
(1,976,566 bytes), including its dependencies. Reusing each already saved named
result exports four steps. The detailed local report and final reusable state
are in `build/proof-dev/lists-final/`; regenerate them with `make check-lists`
(the latter writes `build/proof-dev/lists-test/`).

Fresh tests also exposed arithmetic recipes retaining unary applications from
before the unary metadata was established. Those interfaces now prove the
conversion to the caller's exact nodes instead of depending on allocation order.
The affected natural-addition and integer-associativity laws passed separate
fresh/continuation/reuse regressions.

`listTail` is a normalized destructor, defined by a function graph on the
predecessor of `listLength(X)`, with value `toList(X)[1+i]`. Its checked laws
are `list-tail-cons`, `list-tail-empty`, and `list-tail-normalized`. In particular,
`listTail(listCons(a,l)) = toList(l)` is unconditional. See
[destructors.inc](destructors.inc) for the shared proof.

The `list-cons-normalized` law states `listCons(X,toList(Y)) = listCons(X,Y)`.
It follows from concatenation normalization and singleton validity. Finite
transducer compilers use it to remove normalized identity tails underneath a
constructor, without asserting `toList(Y)=Y` for an arbitrary object.

`list-cons-equality` gives the unconditional Boolean equation
`eq(listCons(a,b),listCons(c,d)) = and(eq(a,c),eq(toList(b),toList(d)))`.
The challenge packs X=(a,b), Y=(c,d). It derives injectivity through the existing
head and tail laws; the reverse direction uses constructor congruence and
`list-cons-normalized`. It does not require the raw tails to be lists. The proof
uses 1,358 target kernel calls beyond preparation, and saved-result reuse exports
four steps. All 54 list challenges pass fresh, continuation, and reuse checks.

The prover API also exposes `list_extensionality`: valid lists with equal lengths
are equal when a callback supplies checked equality of their values at an
arbitrary bounded index. The callback's guard explicitly includes that bound.
This shares the ordinary function-extensionality proof with external consumers;
it does not assert the callback's conclusion.

### Nonempty decomposition

`list-nonempty-decomposition` states, with `l = toList(X)` and
`t = listTail(X)`:

```
listLength(X) != 0 ->
  listLength(X) = ordSucc(listLength(t)) &&
  l = listCons(graphApply(l,0), t)
```

It has no list-typing premise. The proof uses the existing natural predecessor,
function extensionality and cons indexing laws. This is the converse of the
head/tail constructor rules and supplies the decreasing length for structural
arguments over arbitrary normalized lists. It uses finitary axioms only.
Fresh, continuation and saved-result reuse were independently checked in
`build/proof-dev/list-nonempty-decomposition-verify/report.json`; its own builder
uses 8,478 calls. The 220,451-step standalone export includes its shared
prerequisites. `make check-lists` now covers 56 results, including this one.

### Raw Boolean conjunction folds

`naturalAndFold(n,F)` conjoins `let(i,F)` for `i` in `toNat(n)` by natural
recursion. `listAndFold(l,F)` applies that fold to the entries of `toList(l)`.
Both second arguments bind one context variable. Neither operation rounds
its individual inputs; `F` need not be proposition-valued.

The shared interpretation laws are:

```
roundBool(naturalAndFold(n,F)) = all(i in toNat(n). F(i))
roundBool(listAndFold(l,F)) = all(x in image(toList(l)). F(x))
```

The named results `natural-and-fold-zero`, `natural-and-fold-successor` give
raw constructor equations. `natural-and-fold-round`, `list-and-fold-round`
give the interpretations. `list-and-fold-empty` is also raw;
`list-and-fold-cons` and `list-and-fold-concat` give rounded equations, with
`X=(head,tail)` and `X=(left,right)` respectively and binder body `Y`.
They do not assert an unrounded conjunction equals a quantified proposition.

The raw interfaces `list-and-fold-raw-cons` and `list-and-fold-raw-concat`
give the corresponding exact conjunction equations without rounding either
side or assuming that the predicate is Boolean-valued. They use the same
argument layouts as the rounded versions. `list-and-fold-normalized` removes
an explicit `toList` on the word. These are the interfaces used by the compiled
four-color predecessor accumulator.

Their shared prefix tools are `natural-and-fold-head` (split off index zero,
then shift the predicate) and `natural-and-fold-congruence` (agreement on the
bounded index domain suffices). Head uses natural induction; raw list cons
then uses bounded congruence and the standard cons lookup laws. Raw list
concatenation uses structural induction, raw cons and Boolean associativity.
Keep the predicate as function data under the fold's binder; only unfold the
`listAndFold` wrapper at an alias boundary, not its recursive implementation.
All five additions passed fresh/continuation/reuse and both checkers; the full
list suite now contains 86 checked challenges.

The prefix interpretation uses weak natural induction and the existing
bounded-universal insertion equation. The list interpretation uses the
function's image witness in one direction and indexed range membership in
the other; it does not require injectivity. Constructor laws then reuse
image equations. `set_all_union_equation` supplies the generic exact union
quantifier law, independently of lists.

M3.1 verification: `build/proof-dev/m3-and-fold-verified/report.json`.
All seven results passed fresh, continuation and saved-result reuse, with
independent checking and finitary axioms. The incremental chain exported
262,021 steps / 3,003,146 bytes and generated 374,265 calls, including the
recursion and existing list prerequisites. Own continuation builder costs:
1,037 / 1,705 / 8,488 / 4,043 / 733 / 2,439 / 978 calls in the order above
(with list empty before cons and concat). These are shared preparation,
not per-entry or per-graph costs.

The raw disjunction interfaces `list-or-fold-empty`, `list-or-fold-raw-cons`
and `list-or-fold-raw-concat` are now also available. Their layouts match the
AND versions, and they are proved by De Morgan duality, without a second
induction or a roundedness premise. `list-or-fold-indexed` identifies the
list fold with the natural OR fold over indexed values; combine it with
`natural-or-fold-recursion` to recognize a literal OR accumulator. The four
new results pass fresh/continuation/reuse and both checkers in
`build/proof-dev/m3-raw-or-constructors3`. In particular, do not substitute
rounded existential interpretation when the consumer needs raw equality.

`naturalOrFold` and `listOrFold` are the De Morgan duals, keeping raw values:
`not(andFold(input, not(F)))`. The raw zero and successor equations for
`naturalOrFold` and both rounded existential interpretations are checked as
`natural-or-fold-zero`, `natural-or-fold-successor`, `natural-or-fold-round`,
and `list-or-fold-round`. The shared quantifier recipe
`quant_bounded_duality(S,P)` proves `not(allImpl(S,not(P))) = existsAnd(S,P)`
for arbitrary bodies. No second induction or predicate-roundedness premise
is needed. Interpretation builder costs after the AND prerequisites are
137 and 222 calls in `build/proof-dev/m3-or-fold2/report.json`; these exclude
nested named preparation.

`natural-or-fold-recursion` gives the raw equation with the direct recursion
`rec((0,n), b. accumulator || F(index))` when `n` is natural. It is proved
once by natural induction; no rounding is applied to the intermediate values.
`finite-choice-or-fold-round` then interprets the fold of `P(choiceEnumeration(A,i))`
below `natCard(A)` as `exists(x in A. P(x))`, assuming `finite(A)`.
`finite-choice-or-fold-recursion-round` exposes that same result directly for
the compiler's literal OR recursion. Both retain arbitrary predicate bodies.
The image reindexing uses `set_exists_image(A,F,P)` from the set algebra,
not another induction on the enumerator. Neither injectivity nor uniqueness
is needed for that general image-transport lemma.

`finiteOrFold(A,F)` names that choice-enumeration fold. It retains raw Boolean
values; its set interpretation requires `finite(A)`. The common-upper-bound
characterization is exact, not merely rounded:

```
(finiteOrFold(A,F) || p = p) = all x in A. (F(x) || p = p)
```

`finite-or-fold-upper-bound` proves this under `finite(A)`; its natural-prefix
prerequisite is `natural-or-fold-upper-bound`. Both encode `Y=(p,F)`.
Two opposing bounds then prove raw fold equalities. The checked consumers are:

- `finite-or-fold-singleton`: `finiteOrFold({X},Y) = let(X,Y)`, with no
  roundedness assumption. Uses the shared bounded-universal singleton equation.
- `finite-or-fold-image`: arbitrary image reindexing, no injectivity required;
  `X=A, Y=(mapping,predicate)`.
- `finite-or-fold-union`: union becomes Boolean join, with `X=(A,B), Y=F`.
- `finite-or-fold-product`: a join over Cartesian pairs becomes iterated
  joins, with `X=(A,B), Y=P`. The product-membership proof supplies pair shape;
  it does not assume pair eta for arbitrary objects.
- `natural-or-fold-scale` / `finite-or-fold-scale`: distribute a common
  arbitrary Boolean weight, with `X=carrier, Y=(weight,F)`. The natural law
  assumes a natural carrier; the finite-fold law is unconditional because
  `natCard` always returns a natural number.

All are global library proofs. No enumeration is performed while applying
reindexing or product laws. The seven-law finitary verification is
`build/proof-dev/m3-raw-finite-algebra/report.json`; fresh, continued and saved
reuse certificates pass both checkers. The continuation certificates total
510,908 steps / 6,176,124 bytes, including shared recursion/cardinal preparation.
These totals are not per-graph costs. General `set_all_image` and
`quant_bounded_all_duality` live in the set/logic libraries.

M3.2 native endpoint verification:
`build/proof-dev/m3-native-choice-fold2/report.json`. Fresh, continuation and
saved-result reuse passed both checkers. The standalone export contains
406,255 steps / 4,043,729 bytes, including cardinality and recursion background;
fresh generation uses 585,555 calls (2,493 owned by the endpoint builder),
0.261 CPU seconds. The raw recursion bridge owns 5,742 calls and the
enumeration-to-existential theorem owns 2,152, both shared preparation.
