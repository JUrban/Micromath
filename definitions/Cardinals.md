# Choice enumeration and cardinality

These definitions and challenge statements use the **finitary** fragment.
The challenge builder adds definitions only and can reuse definitions from an
existing theory dump. `prover/prove-cardinals --list` distinguishes completed
proofs from statements whose proofs are still pending.

```sh
make build-axioms print-dump definitions/build-cardinal-challenge
./build-axioms --fragment finitary build/finitary.umd
./definitions/build-cardinal-challenge --list
./definitions/build-cardinal-challenge cardinality-valid \
    build/finitary.umd build/cardinality.umd
./print-dump build/cardinality.umd
```

## Definitions

`equipotent(A,B)` says that a set graph is an injective function with domain A
and image B. Graphs use the existing opaque `pair` and function definitions.

For a set A and a graph G of previously selected values:

```text
choiceRemainder(A,G) = { x ∈ A | x ∉ funImage(G) }
choiceStep(A,G) = if choiceRemainder(A,G) = false then A
                 else choice(x. x ∈ choiceRemainder(A,G))
choiceEnumeration(A,α) = membershipRecursion(α,
                            b. choiceStep(A,p1(b)))
functionGraph(A,F) = image(A, b. pair(b,F(b)))
choiceEnumerationGraph(A,α) = functionGraph(α, b. choiceEnumeration(A,b))
```

Membership recursion passes `(stage,previous-value graph)` to its body.
The enumeration definitions are total on all sets; ordinal stages are used
for enumeration without repetition. At exhaustion the returned value is A
itself. The existing `membership-irreflexive` challenge states `A ∉ A`, so
this marker cannot be mistaken for a selected element, even when A is empty.

`choiceLength(A)` is the membership minimum of the predicate
`ordinal(α) && choiceEnumeration(A,α) = A`: the first exhausted ordinal.
The corresponding challenge explicitly asserts existence, ordinalhood, and
that no earlier stage is exhausted. This length is not assumed to be a cardinal.

```text
cardinal(α) = ordinal(α) && all(β ∈ α. not equipotent(β,α))
card(A) = membershipMinimum(α. ordinal(α) && equipotent(α,A))
```

The minimum is unique for a nonempty class of ordinals. Existence is
proved, not included as an axiom. All new operations have ordinary nonbinding
arguments; their internal binders use the existing context machinery.

## Proof sequence

The catalog includes the recursion equation, graph domain/functionality,
freshness and injectivity before exhaustion, exhaustion, first-exhaustion
validity, and the resulting bijection. Then come existence of an equipotent
ordinal and cardinality validity, leastness, invariance, fixed points, and
idempotence.

For exhaustion, the contradiction assumes every ordinal stage selects
a fresh member of A. For each selected element, choose its unique ordinal
stage. Replacement (via image) then produces a set containing every ordinal.
The `ordinal-no-containing-set` challenge rules this out. This argument needs
neither a general well-ordering definition nor an infinity axiom. The inverse
stage predicate can be defined locally when constructing that proof.

`make check-cardinal-definitions` checks that all challenges append only kernel
definitions, preserve the original axioms, and reuse definitions after loading.
It does not prove the challenge statements.

## Proved milestones and costs

`prover/prove-cardinals` currently proves 38 of the 40 challenges, including
finite induction, disjoint-union cardinality, and the unconditional natural
cardinality formula for Cartesian products. The cost tables below describe
successive development milestones; the product section gives the latest costs.
Exhaustion uses the inverse-stage image argument above. Injectivity reuses
uniqueness of a non-marker value at ordinal stages. If an earlier stage had
exhausted the set, its range would already cover the set, contradicting
freshness at the current stage. At the first exhausted ordinal, minimality
supplies non-exhaustion of every earlier stage directly.

The inverse enumeration graph witnesses that every set is equipotent to an
ordinal. Shared equipotence lemmas establish reflexivity, symmetry, and
transitivity; transitivity composes the two graph functions and cancels through
their injectivity conditions. The membership minimum then supplies an
ordinal representative and excludes smaller representatives. Transitivity
shows that this minimum is a cardinal. Ordinal comparison gives leastness;
two applications of leastness give invariance. The fixed-point theorem and
validity give idempotence.

The general inverse-graph lemmas and injective-value cancellation live in
`prover/sets/graphs.c`, alongside the injectivity criterion shared with
Cantor–Bernstein. Equipotence and minimum properties use shared proof recipes,
which are reused when continuing from a saved theory.

```sh
make prover/prove-cardinals
./prover/prove-cardinals --list
./definitions/build-cardinal-challenge choice-enumeration-exhaustion \
    build/finitary.umd build/exhaustion.umd
./prover/prove-cardinals build/exhaustion.umd build/exhaustion.ump
./check-solution build/exhaustion.umd build/exhaustion.ump
```

`make check-cardinal-proofs` independently checks the completed proofs and
their reuse from saved theories. It first proves and saves membership recursion,
then measures each cardinality challenge from that same saved theory. This
measures additional work directly, including any new preparation; it does not
subtract independently optimized certificates. Results are written to
`build/cardinals/proof-costs.json`.

| Challenge | Additional exported steps | Additional generated steps |
| --- | ---: | ---: |
| No set contains every ordinal | 5,733 | 7,929 |
| Enumeration recursion equation | 7,078 | 19,887 |
| Enumeration graph | 8,566 | 11,920 |
| Fresh selection | 9,176 | 22,475 |
| Exhaustion | 35,629 | 60,109 |
| First exhaustion ordinal | 39,822 | 66,160 |
| Injectivity before exhaustion | 43,434 | 70,633 |
| Bijection at first exhaustion | 55,161 | 87,904 |
| Ordinal representative | 70,974 | 111,215 |
| Cardinality validity | 97,351 | 147,121 |
| Cardinality leastness | 79,828 | 123,123 |
| Cardinality invariance | 96,955 | 147,512 |
| Cardinal fixed point | 76,060 | 117,759 |
| Cardinality idempotence | 98,011 | 164,150 |

Each row includes its dependencies beyond membership recursion, so the rows
must not be added. The common membership-recursion baseline exports 98,582
steps and generates 137,891. The first-exhaustion certificate above is 518,864
bytes; its four-step replay from a saved theory is also independently checked.

The bijection certificate is 724,392 bytes. Preparing its two reusable recipes
reduced the exported count from 55,808 to 55,597; for public injectivity the
reduction was from 44,010 to 43,651. These are modest immediate savings; the
recipes also avoid repeating the derivations when reused at other arguments.

## Continuing a saved library

The proof test also builds all implemented challenges in catalog order, saving the
theory after each proof and independently checking every incremental certificate.
The original fourteen milestones have the following marginal costs, including
helper preparation first needed at that stage:

| Challenge | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| `ordinal-no-containing-set` | 5,733 | 7,929 | 71,086 |
| `choice-enumeration-recursion` | 7,078 | 19,828 | 90,946 |
| `choice-enumeration-graph` | 8,091 | 11,066 | 104,277 |
| `choice-enumeration-fresh` | 2,122 | 2,602 | 27,262 |
| `choice-enumeration-injective` | 26,116 | 35,816 | 341,836 |
| `choice-enumeration-exhaustion` | 3,371 | 5,040 | 43,768 |
| `choice-length-valid` | 4,742 | 6,150 | 61,469 |
| `choice-enumeration-bijection` | 2,843 | 3,713 | 37,634 |
| `ordinal-representative` | 18,100 | 23,468 | 236,270 |
| `cardinality-valid` | 32,270 | 42,944 | 424,048 |
| `cardinality-least` | 5,733 | 6,837 | 74,934 |
| `cardinality-invariant` | 1,434 | 2,048 | 19,616 |
| `cardinality-fixed` | 12,954 | 16,279 | 170,001 |
| `cardinality-idempotent` | 455 | 883 | 6,536 |

The original fourteen-milestone sequential development adds **131,042 exported steps**,
184,603 generated steps, and 1,709,683 certificate bytes beyond
the saved recursion theory. These marginal rows can be added. They depend on
build order and include all fourteen results, unlike a single optimized
certificate which retains only the dependencies of its final challenge.

No universe axioms are used. A separate run starting from bare finitary axioms
also independently checks cardinality idempotence (197,995 exported steps,
including the recursion foundation). `Mathematics.md` has not been changed.

## Basic cardinality and finiteness challenges

The next group adds these definitions:

```text
injectsInto(A,B) = exists g. injectiveFun(g) && domain(g)=A && subset(funImage(g),B)
finite(A) = natural(card(A))
natCard(A) = toNat(card(A))
```

`natCard` is total and returns zero on infinite sets, as well as on the empty
set. Finiteness must therefore be tested by `finite`, not by whether `natCard`
is nonzero. All these definitions still use the finitary fragment only.

New challenges cover:

- Equipotence reflexivity, symmetry, and transitivity. The transitivity
  statement packs its first two sets into `X`, using `Y` for the third.
- `equipotent(A,B) = eq(card(A),card(B))`, cardinalities of the empty set and
  singletons, and `injectsInto(A,B) -> subset(card(A),card(B))`.
- Finite pigeonhole in the strong form
  `natural(n) && m in n -> not injectsInto(n,m)`; natural numbers being
  cardinals, stated as `cardinal(toNat(X))`; and `card(toNat(X))=toNat(X)`.
- `finite(A) = exists n. natural(n) && equipotent(A,n)`, invariance under
  equipotence, and finiteness of the empty set and singletons.
- `natural(natCard(A))`, invariance of `natCard` under equipotence, and
  `finite(A) -> natCard(A)=card(A)`.

The following fourteen added challenges are proved. Costs here extend the original
fourteen-result saved library in catalog order, with independent checking at
each step:

| Challenge | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| `equipotence-reflexive` | 517 | 600 | 6,879 |
| `equipotence-symmetric` | 624 | 745 | 8,372 |
| `equipotence-transitive` | 749 | 956 | 9,947 |
| `cardinality-characterization` | 4,239 | 5,498 | 56,249 |
| `cardinality-empty` | 2,928 | 3,436 | 38,096 |
| `natural-cardinal` | 57,259 | 81,075 | 751,574 |
| `natural-cardinality` | 36 | 54 | 467 |
| `cardinality-singleton` | 7,020 | 9,860 | 91,878 |
| `finite-invariant` | 691 | 935 | 9,360 |
| `finite-cardinality` | 117 | 283 | 1,558 |
| `nat-cardinality-natural` | 28 | 39 | 375 |
| `nat-cardinality-invariant` | 805 | 1,072 | 10,699 |
| `finite-empty` | 42 | 64 | 537 |
| `finite-singleton` | 133 | 155 | 1,684 |

Still statement-only: general injection monotonicity and the injection form
of finite pigeonhole. Finite characterization is now proved. `--list` reports
this distinction.

The Cartesian-product formula is now proved unconditionally:

```text
natCard(cartProd(A,B)) = intMul(natCard(A),natCard(B))
```

If a factor is empty, both sides are zero. If both are nonempty and a factor is
infinite, the product is infinite and both sides are again zero. Otherwise the
finite multiplication theorem applies. See the finite-product development below.

### Reusing natural-number normalization

`nat-cardinality-natural` now instantiates the existing arithmetic theorem
`to-nat-closed` at `card(X)` and unfolds `natCard`. It does not re-prove the
branches of `toNat`. Similarly, `finite-cardinality` uses `to-nat-identity`.
Both arithmetic theorems are fetched from metadata or built once if absent.

With `to-nat-closed` already present in a saved theory, the complete new
certificate exports **36 steps** (103 generated kernel calls, including setup;
the theorem body takes 33). Without that preparation, the reported cost also
includes building `to-nat-closed`. Tests measure these cases separately and
independently check both the preparation and specialization certificates.

Singleton cardinality uses a reusable theorem that a one-edge graph is a
bijection between its singleton coordinate sets. It then uses equipotence
invariance and the fact that one is a cardinal. The finiteness result follows
from singleton cardinality and the existing natural-successor theorem.

### Audit of repeated graph reasoning

The graph-map domain proof was being derived separately for enumeration,
composition, and identity graphs. It is now the shared `fun_image_domain(A,F)`
lemma in `prover/sets/graphs.c`; the identity graph also has a shared range law.
The named `functionGraph` interface described below now wraps these shared laws.

The empty-to-singleton contradiction now uses only range and domain projections.
It no longer computes a function value or proves the corresponding edge's
functional description merely to find a member of the empty domain.

For all 26 completed challenges in sequential order, the audit reduced exported
steps from 168,942 to 165,876, generated calls from 234,795 to 230,178, and total
certificate bytes from 2,207,334 to 2,167,680. The projection simplification
alone removed 442 generated calls but did not change the optimized certificate;
the shared domain lemma accounts for the export saving. Standalone equipotence
reflexivity grows by 24 exported steps to use the general lemma, while its
consumers and the complete development become smaller.

### Named function graphs

`require_function_graph` in `definitions/functions.c` loads or defines
`functionGraph(A,F) = image(A, b. pair(b,F(b)))`. Its arity is two and only its
second argument binds a context item. This belongs to the definitions library;
it does not add axioms or call proving code.

The `fun_graph_*` interface in `prover/sets/graphs.h` supplies the constructor,
functionality, domain, application, membership, witness elimination, and
identity-range laws. The mathematical proofs are the existing shared image-graph
lemmas. Small cached bridge lemmas express their conclusions using the named
constructor; they do not repeat those mathematical proofs. Normal context
transport is derived and cached by the existing binder machinery.

Enumeration, bijection composition, and identity graphs now use this interface.
The duplicate graph-edge witness helper was removed from the cardinality prover.
The older image-level APIs remain the implementation layer and support existing
proofs and dumps. The function tests exercise an opaque body and a body that
pairs its bound argument with captured outer data, including repeated calls
without new reserved theorems or symbols. Definition tests check the printed
binder metadata, and all cardinality proofs are independently replayed and
reused after saving and loading.

This change reduces the full sequential development from 165,876 to 165,658
exported steps and from 230,178 to 229,925 generated calls. The purpose is a
reusable mathematical interface; the small size saving comes from sharing its
membership bridges and graph construction across the proofs.

### Shared formulas and exact rewriting

The cardinality prover now caches exposed library formulas under stable
`lemma.formula.*` metadata keys. It opens each challenge wrapper once and uses
shared template substitution for subsequent instances, for both cardinality
and imported set-theory facts.

Unconditional equations in the proofs about zero and singletons use kernel
congruence directly. In particular, transporting successor-zero, the
singleton representation of one, and known cardinality equations no longer
converts them to guarded equality predicates and evaluates binder bodies.
Conditional rewriting is retained where the equality really has assumptions.

Across the complete 26-result sequential build, these changes reduce exported
steps from **165,658 to 161,311**, generated calls from **229,925 to 225,137**,
and certificate bytes from **2,164,778 to 2,106,677**. From the common recursion
baseline, singleton cardinality falls from 126,653 to 122,926 exported steps;
finiteness of singletons falls from 130,338 to 125,605.

An alternative reflexivity proof via the identity graph being its own inverse
was tested and rejected: it saved roughly 4,000 steps in standalone reflexivity
but added roughly 1,000 to the full development, where the original proof
reuses the generic injectivity criterion already needed elsewhere. That
alternative is not retained in the source.


### Natural numbers are cardinals

The public challenges are unconditional:

```text
natural-cardinal:     cardinal(toNat(X))
natural-cardinality:  card(toNat(X)) = toNat(X)
```

Internally, weak natural induction establishes `natural(n) -> cardinal(n)`,
independently of cardinality existence and singleton cardinality. This helper
is stored once; the public result specializes it using `to-nat-closed`. Other
proofs with a known natural argument can reuse the helper directly.
The empty ordinal has no smaller candidates. At the successor step, a putative
bijection `m ~ succ(n)`, with `m in succ(n)`, cannot have `m=0`. Write
`m=succ(k)` and cancel the two successor points to obtain `k ~ n`.
Transitivity gives `k in n`, contradicting the induction hypothesis. This last
membership argument uses transitivity directly, without ordinal trichotomy.

Successor cancellation is a shared recipe. Given a bijection `f` between
`succ(a)` and `succ(b)`, its new graph on `a` sends `x` to `f(x)`, except that
an output equal to `b` is redirected to `f(a)`. Injectivity of `f` ensures the
redirected graph is injective, and surjectivity supplies every member of `b`.
A separate shared equality lemma handles injectivity of this redirection.
The public cardinal predicate is connected to its structural form with a
cached definition equation, including substitution under the equipotence
binder.

From the saved membership-recursion theory, the unconditional certificate has
**72,963 exported steps**, **102,159 generated steps**, and **951,654 bytes**.
With the earlier cardinality library already saved, it adds **57,259 exported
steps** and **81,075 generated calls**. These are different starting states,
not different measurements of the same run.

`natural-cardinality` now specializes cardinality fixation in **36 exported
steps** (54 generated calls). Both prerequisite theorems are already saved.
Keeping the cardinal predicate named avoids unfolding its quantified body:
the previous implementation took 460 exported steps (547 generated calls).

Singleton cardinality reuses the general natural-cardinal theorem rather than
a special cardinal-one proof. Its incremental cost is **7,020** exported steps;
finite-singleton adds **133**. The complete 28-challenge chain adds **206,230**
exported steps beyond recursion. Tests independently check every certificate,
reload every saved result, and enforce incremental budgets.

The two changed public statements use `.v2` challenge and theorem metadata
keys, so previously saved conditional statements cannot be mistaken for them.
The internal induction helper has its own named lemma key.

The graph library also provides `fun_inverse_subset`, `fun_subset_injective`,
and `fun_restrict_injective`, alongside `fun_subset_function`. A subset of a
bijection is a bijection between its own domain and image; these results do
not assert that the original domain or codomain is preserved. Inverse
monotonicity is just image monotonicity and needs no relation assumption.


### Detailed cost audit

The following is the incremental `natural-cardinal` run: all preceding
cardinality challenges in catalog order are already saved. Export attribution
tracks the first surviving derivation of each fact; the rows are disjoint and
sum to the totals. Generated calls include duplicates subsequently removed.
The retained `--profile` scopes provide the mathematical-stage generated-call
breakdown; diagnostic exporter tags supplied the exported attribution.

| Stage | Exported steps | Generated calls |
| --- | ---: | ---: |
| Prepare weak induction, excluding separately counted natural facts | 6,410 | 9,145 |
| Prepare natural zero, successor, member, and cases facts | 7,624 | 10,499 |
| Prepare `toNat` closure | 1,817 | 2,316 |
| Empty cardinal and induction binder setup | 4,547 | 5,513 |
| Successor case reasoning and contradiction, excluding cancellation and zero case | 8,449 | 13,293 |
| Exclude a bijection from zero to a successor | 2,360 | 3,057 |
| Cancellation: graph/witness setup | 1,457 | 1,809 |
| Cancellation: redirected graph is injective | 6,502 | 9,488 |
| Cancellation: its range lies in the predecessor | 4,594 | 6,512 |
| Cancellation: its range covers the predecessor | 6,275 | 9,556 |
| Cancellation: collect domain, range, and bijection result | 1,524 | 1,942 |
| Close induction and reconnect named predicate | 4,025 | 5,813 |
| Specialize to `toNat(X)` | 26 | 31 |
| Other setup, definitions, and output bookkeeping | 1,649 | 2,101 |
| **Total** | **57,259** | **81,075** |

Cancellation uses `h(x) = if f(x)=b then f(a) else f(x)` on `a`, for a
bijection `f: succ(a) -> succ(b)`. Its injectivity proof excludes the removed
input, its range proof excludes the removed output, and surjectivity handles
the possible displaced edge. The domain and ordinary functionality of the
new graph use the existing functionGraph lemmas. Thus these rows contain
actual finite-set reasoning, not just an application of the final cancellation
lemma. That lemma is then stored and specialized.

For the old 460-step cardinality identity, the exported breakdown was:
retrieve the cardinal fact 22; unfold the predicate 81; specialize fixation
316; conclude 33; bookkeeping 8. The new proof uses respectively 6, **0**, 14,
8, and 8: **36** total. It applies `cardinal(n) -> card(n)=n` directly to the
saved fact `cardinal(toNat(X))`, without opening `cardinal`.

The singleton's 7,020 exported steps comprise 3,889 preparing the generic
one-edge graph bijection theorem, 330 deriving that one is natural, 2,795 for
bijection introduction/cardinality invariance/fixation and associated
rewrites, and 6 for output bookkeeping. Preparation is charged here because
this is its first use in this library order.

Additional optimization: successor membership and the fact that a member
cannot equal its containing set now use shared recipes. Across the natural
cardinal proof this saves **947 exported steps** and **1,735 generated calls**
relative to the previous incremental proof. A larger shared equipotence
congruence recipe was tested but not retained: it saved 2,582 generated calls
while adding 127 exported steps relative to the small-helper version.

At kernel level, the 81,075 calls comprise 50,254 substitutions, 18,276
projections, 8,315 definitions, and 4,230 reflexivity calls. Export removes
22,773 duplicate derivations and 1,043 other unused facts. The major remaining
opportunities are therefore reducing repeated specialization/binder transport,
and providing more direct graph interfaces for the cancellation argument.
This audit does not claim that the current cancellation proof is optimal.


## Finite products

The completed challenge is `nat-cardinality-product`:

```text
natCard(cartProd(A,B)) = intMul(natCard(A),natCard(B))
```

It uses only the finitary axioms, and needs neither an infinity axiom nor
universes. Its supporting challenges are reusable library results:

* `finite-characterization`: a set is finite precisely when it is equipotent
  to a natural number.
* `equipotence-insert`: extend a bijection by one fresh input/output pair.
* `equipotence-successor-split`: a successor-sized set is a predecessor-sized
  set with one fresh element adjoined.
* `finite-induction`: prove a predicate at the empty set and preserve it when
  adjoining a fresh element; it then holds on every finite set. The predicate
  argument binds one variable. The insertion step quantifies over a pair
  `(set,element)`.
* `finite-insert`: adjoining a fresh element preserves finiteness and increases
  cardinality by ordinal successor.
* `finite-disjoint-union`: disjoint finite sets have finite union and their
  cardinalities add using integer addition.
* `equipotence-product-row`: `B` is equipotent to `{a} × B`, via the named
  function graph of `b ↦ pair(a,b)`.
* `finite-product`: finite factors have finite product and their cardinalities
  multiply using integer multiplication.
* `finite-image`: the image of a finite set under any body is finite. Its
  second argument binds one variable.

Disjoint-union cardinality uses finite induction on the second set. Product
cardinality uses finite induction on the first factor, splitting off the row
`{a} × B` and applying disjoint-union cardinality. Integer addition and
multiplication successor laws provide the numerical steps. The proof does
not build a new enumeration of the product.

For the unconditional formula, consider finite and infinite factors. If an
infinite factor had a finite product with a nonempty other factor, projection
and finite-image closure would make that infinite factor finite. Empty products
are handled separately. `toNat` sends nonnatural cardinalities to zero, so the
formula remains valid in these cases.

`prover/sets/algebra.c` holds exact reusable equations for insertion, images,
and products. Product membership includes the pair-shape condition
`z = pair(p0(z),p1(z))`; surjectivity of the opaque `pair` is never assumed.
The FOL matcher can compare image bodies extensionally through their membership
existentials. This handles bodies which agree on extended pair contexts without
asserting their equality on arbitrary environments.

### Costs, with arithmetic preparation separated

The following is a sequential build starting from the saved library through
`finite-insert` (including finite induction). Each certificate was independently
checked against the state it extends. Arithmetic preparation is exported and
saved separately; it is not estimated by subtracting independently optimized
proofs. Set/graph helper preparation remains included in its first consumer.

| Stage | Exported steps | Generated calls | Certificate bytes |
| --- | ---: | ---: | ---: |
| Prepare integer addition/successor facts | 30,179 | 45,337 | 392,868 |
| Disjoint-union cardinality, after arithmetic | 7,796 | 11,407 | 102,101 |
| Row bijection and product membership preparation | 10,209 | 17,868 | 132,181 |
| Prepare integer multiplication facts | 27,860 | 40,764 | 367,911 |
| Finite-product theorem, after arithmetic | 8,189 | 10,617 | 107,438 |
| Finite-image closure | 9,787 | 12,514 | 127,301 |
| Prepare remaining zero/default facts | 126 | 287 | 1,603 |
| Unconditional product formula | 7,920 | 10,358 | 102,541 |

For comparison, directly proving the complete unconditional challenge from a
saved **membership-recursion** theory exports **318,064 steps**, generates
**480,576 calls**, and produces **4,174,118 bytes**. This includes cardinality,
finite induction, the required arithmetic, and all product lemmas beyond that
recursion baseline. Loading the completed named theorem from the saved theory
exports only four steps. The entire 38-result cardinality sequence (also
including results not needed for this product) exports 366,751 steps beyond
membership recursion.

```sh
make build-axioms definitions/build-cardinal-challenge prover/prove-cardinals check-solution
./build-axioms --fragment finitary build/finitary.umd
./definitions/build-cardinal-challenge nat-cardinality-product \
    build/finitary.umd build/product.umd
./prover/prove-cardinals build/product.umd build/product.ump \
    --save-state build/cardinal-theory.umd
./check-solution build/product.umd build/product.ump
```

The input may instead be an existing saved theory; named prerequisites are
loaded rather than reproved. `Mathematics.md` has not been changed.

## Reusable lemmas from the product comparison

The explicit enumeration proof `(i,j) ↦ i*b+j` was compared with cardinal
induction on the same normalized product statement. Excluding reusable library
preparation, it required 19,510 exported steps versus 4,633 for induction.
The longer proof and its comparison-only challenges/tooling have been removed;
`finite-product` and `nat-cardinality-product` retain the induction proof.

The generally useful library additions remain:

- Addition cancellation and the consecutive natural interval identity
  `m ∪ {m+j | j∈n} = m+n`, including disjointness of the two blocks.
- Image of a union and reparameterization of an image over a product row.
- Function-graph range and injectivity, including injectivity on a union whose
  two images are disjoint.
- Conversion of a bijection to equal cardinalities, and the cardinality identity
  for an arbitrary natural number.

Arithmetic challenges and graph tests continue to cover these libraries.

## Finite subset bounds

`finite-subset` proves that a subset of a finite set is finite. For a nonempty
subset, choose one fallback element and express the subset as the image of the
ambient set under the retraction that fixes its members and maps all other
members to the fallback. The empty case uses finite-empty.

`finite-subset-cardinality` proves that, under the same assumptions,
`card(subset) ⊆ card(ambient)`. Partition the ambient set into the subset and
its disjoint complement, apply finite-disjoint-union, and use the existing
natural-addition interval theorem. Neither proof adds another induction.
These bounds are used in the indexed-universe domain proofs; the cardinal
proof suite independently checks and reloads them from the finitary foundation.

## Finite families and predicate closure

`finite-union-closure` takes a finite family X and a binder predicate Y. If Y
holds on the empty set, is closed under binary union, and holds on every member
of X, then Y holds on bigunion(X). Predicate applications are Boolean-rounded,
so no Boolean-valuedness assumption on Y is required. The two sets in the binary
closure hypothesis are quantified as one pair.

This is proved once from finite-set induction and the general set equation
`bigunion(A union {x}) = bigunion(A) union x`. Topology specializes it for
neighborhood separation and boundedness; those proofs supply the empty and
binary-union premises instead of repeating induction. It is available from the
finitary fragment and can be stored and retrieved as a named cardinal theorem.


### Finite parity under disjoint union

`finite-parity-disjoint-union` states that for disjoint finite sets X and Y,
`setParity(union2(X,Y)) = xor(setParity(X),setParity(Y))`.
It uses the cardinality addition law and the arithmetic theorem
`natParity(intAdd(toNat(X),toNat(Y))) = xor(natParity(X),natParity(Y))`.
The latter is proved by natural induction; the set theorem only transports
that equation and the known naturalness of finite cardinalities. Both are
available in the finitary fragment and reusable from saved theories.


### Symmetric difference and parity equality

`require_symmetric_difference` loads the definition of `X △ Y` as the union
of `X minus Y` and `Y minus X`. The membership theorem states that membership
is XOR, without a finiteness premise. For finite inputs,
`finite-parity-symmetric-difference` provides both finite closure and
`setParity(X △ Y) = xor(setParity(X),setParity(Y))`.
`finite-parity-equality` then gives the proposition equality
`eq(setParity(X),setParity(Y)) = not(setParity(X △ Y))`.
These reuse finite disjoint-union parity and Boolean cancellation, and require
only the finitary fragment. Roundedness of set parity is used explicitly for
the final equality-predicate characterization.


### Parity of small sets

`set-parity-singleton` states `setParity(singleton X) = true`.
`set-parity-distinct-pair` states
`not(eq(X,Y)) -> eq(setParity(upair(X,Y)),false)`.
Both reuse finite insertion parity. The distinctness premise is essential:
a pair with equal entries is a singleton. These are reusable finitary
lemmas for cancelling two distinct changes in a finite set.


### Finite-sequence parity support

`finite-parity-conditional-insert` proves, for finite `A` and `x` outside `A`,
`setParity(ite(C,union2(A,singleton(x)),A)) = xor(setParity(A),roundBool(C))`.
The variables are packed as `X=(A,x), Y=C`. It transports the existing
insertion parity law through the binder-aware `ite` interface, then applies
a two-atom Boolean equation. No case split or new axiom is used.

The named `sequenceChanges(n,F)` selects the indices below `toNat(n)` at
which `roundBool(graphApply(F,k))` and
`roundBool(graphApply(F,natSucc(k)))` differ.
`sequence-changes-membership` exposes precisely that bounded predicate.
No function-typing or Boolean-valuedness premise is required; graph application
is total and its values are rounded explicitly.


### Change-index successor step

`sequence-changes-step` states that for natural `n`, `sequenceChanges(succ(n),F)`
is the old selected prefix with `n` inserted conditionally on the XOR of the
rounded values of `F` at `n` and `natSucc(n)`. Its proof uses the reusable
`set_select_insert` equation; the latter holds for an arbitrary set and
predicate without a freshness premise.


`sequence-changes-zero` proves that the empty prefix has no change indices.
`sequence-changes-bounds` proves that for natural `n`, its selected change
indices form a finite set not containing `n`. Together with the successor
decomposition these supply the set-theoretic premises for parity induction.


### Telescoping and closed sequences

`sequence-changes-parity` proves, for natural `n`,

```
setParity(sequenceChanges(n,F)) =
  xor(roundBool(graphApply(F,0)), roundBool(graphApply(F,n))).
```

Natural induction uses the prefix successor equation, conditional insertion
parity, and `(a xor b) xor (b xor c) = a xor c`. The value at `n` is included
as an endpoint, while change indices range strictly below `n`. The theorem
also covers `n = 0` and requires no typing assumption about the graph `F`.

`sequence-changes-closed` specializes this to equal **rounded** endpoint
values: the change set has parity `false`. It does not require equality of
the original graph values. Both are finitary theorems; a cyclic polygon
application must separately establish the endpoint/index correspondence.


### Cyclic changes with a separate closing edge

`cycleChanges(n,F)` adds index `n` to `sequenceChanges(n,F)` precisely when
the rounded endpoint values at `0` and `n` differ. Its definition is
`ite(closingDifference, union2(sequenceChanges(n,F),singleton(n)), sequenceChanges(n,F))`.
This matches a polygon stored as an open vertex walk with a separate closing
edge, without creating a second graph containing a duplicated initial vertex.

`cycle-changes-membership` gives the exact membership equation: a prefix change,
or equality with the closing index together with the closing difference.
`cycle-changes-parity` states that for natural `n` the resulting set has parity
`false`, using the telescoping theorem and conditional insertion parity.
Both results are finitary and require no functionality premise about `F`.

### Strict finite cardinality

`finite-proper-subset-cardinality` states
`finite(Y) && subset(X,Y) && X != Y => in(card(X),card(Y))`.
It is proved in the finitary fragment from removing one missing point,
cardinality monotonicity, and ordinal comparison. It is suitable for
membership-minimality arguments using `minimum-value`, without converting
finite cardinalities to integers.

## Counting and finite reindexing

Three reusable finitary challenges support permutation-independent counting:

- `natural-filter-count`: the cardinality of `select(toNat(X), P)` equals the
  natural recurrence starting at zero and incrementing exactly when `P(i)`
  holds. P is a binder body; its free context is preserved by `ctxKeep`.
- `finite-injective-endomorphism`: if a function is injective, its domain is
  finite and its image lies in that domain, its image equals the domain.
- `injective-filter-cardinality`: for an injection f, selecting its domain by
  P(f(x)) and selecting its image by P(y) produces sets of equal cardinality.

The first proof carries finiteness and the count equation in one induction.
The second excludes a proper image using strict cardinality. The third restricts
an injection and identifies its selected image. These are ordinary proofs in
`prover/sets/finite-count.inc`, shared independently of sorting or graph data.
