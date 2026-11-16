# Finite lists

Lists are set-sized function graphs with a natural-number domain. The elements
are arbitrary objects, and there is no universe assumption. This module uses
only the **finitary** axioms and the existing integer addition theory.

The definitions are in [`definitions/lists.c`](../../definitions/lists.c).
A list is its graph itself, not a pair containing a separate length.

```
isList(x)          = function(x) && natural(domain(x))
toList(x)          = ite(isList(x), x, 0)
listLength(x)      = domain(toList(x))
list_singleton(x)  = singleton(pair(0,x))
listCons(x,ys)     = listConcat(list_singleton(x),ys)
listSnoc(xs,y)     = listConcat(xs,list_singleton(y))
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

## Proved interface

Use `require_list_theorem` to fetch or build a named challenge theorem.
`list_truth` specializes its exposed formula; `list_equation` gives an exact
kernel equation for an unconditional equality theorem. The API is in
[`theorems.h`](theorems.h).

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

- `list-snoc-old-value`: X is the list and Y=(value,index); an index in
  `listLength(X)` retains its value from `toList(X)` after snoc.
- `list-snoc-image`: its image is the old normalized list image union the
  singleton of the appended value.
- `list-snoc-characterization`: X=(list,value), Y is a candidate function.
  Its domain and old/final values uniquely determine it as the snoc result.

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

`make check-lists` verifies all 30 results in fresh, continuation and saved-result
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
