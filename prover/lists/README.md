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

## Proved interface

Use `require_list_theorem` to fetch or build a named challenge theorem.
`list_truth` specializes its exposed formula; `list_equation` gives an exact
kernel equation for an unconditional equality theorem. The API is in
[`theorems.h`](theorems.h).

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
