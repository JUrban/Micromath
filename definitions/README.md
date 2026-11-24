# Set-theory library

Build a selected challenge from the **finitary** axioms, generate its proof,
and replay that proof with the independent checker:

```sh
make
mkdir -p build/set-theory
./build-axioms --fragment finitary build/set-theory/finitary.umd
./definitions/build-set-theory-challenge membership-induction \
  build/set-theory/finitary.umd build/set-theory/induction.umd
./print-dump --no-numbers --no-omit-true build/set-theory/induction.umd
./prover/prove-set-theory build/set-theory/induction.umd build/set-theory/induction.ump
./check-solution build/set-theory/induction.umd build/set-theory/induction.ump
```

`definitions/build-set-theory-challenge --list` lists the statements.
`prover/prove-set-theory --list` shows proof availability. All listed challenges
currently have proofs. The builder accepts `-` for either input or
output and can select a new challenge in an existing theory dump.

The definition builder links no prover code. It reads the foundation and adds
only kernel definitions. Expression trees are compiled in a fixed order, with
term sharing; C argument evaluation order does not affect the dump. Stable
identifiers let later definitions and proofs reuse the same constructions.

## Definitions

The following descriptions use ordinary mathematical variable names. The dump
printer uses standardized `b0`, `b1`, … names and displays predicate arguments
as binders.

- `ordinal(A)`: A is transitive, and every member of A is transitive. Regularity
  makes this the usual von Neumann ordinal predicate. Its comparison theorem
  is proved separately.
- `succ(A) = A ∪ {A}`. The operation is defined on every set.
- `transitiveCover(A)`: a chosen transitive set containing A as a subset.
- `tc(A)`: select from that cover the elements belonging to every transitive
  cover of A. Thus A ⊆ tc(A); this convention does **not** require A ∈ tc(A).
- `successorOrdinal(A)`: there is an ordinal B with A = succ(B).
- `natural(A)`: A is an ordinal and every ordinal at or below A is either zero
  or a successor ordinal. The definition quantifies over members of succ(A).
  It does not assume that the collection of natural numbers is a set.
- `membershipMinimum(P)`: choose a set x such that P(x) holds and P(y) fails
  for every y ∈ x. Predicates are rounded before Boolean reasoning. The theorem
  guarantees this behavior when P has a witness; otherwise the value is
  unspecified. There may be several membership-minimal witnesses.
- `membershipProgressive(P)`: for every x, if P holds on every member of x,
  it holds on x.

The graph helpers extend the existing `function` and `domain` definitions:

- `graphApply(g,x)` chooses y with (x,y) ∈ g. Its intended specification applies
  to functions on their domains; the definition itself is total.
- `graphRestrict(g,A)` selects edges of g whose first projection belongs to A.
- `recursionSolution(g,F)` says that g is a function with transitive domain and
  satisfies g(x) = F(x,g↾x) throughout that domain.
- `membershipRecursion(x,F)` evaluates at x a chosen recursive solution with
  domain tc(succ(x)). The step body F receives the **single pair** (x,g↾x).
- `naturalRecursion((a,n),F)` specializes membership recursion, starting at a.
  Its step body receives (predecessor, previous value). The predecessor of a
  nonzero natural n is bigunion(n).

The finitary closure library also provides `tc-members`, `tc-successor`, and
`tc-induction`. They characterize transitive closure as the union of rooted
member closures, identify rooted closure with closure plus the root, and derive
induction over all transitive descendants from ordinary membership induction.
These are useful for set-coded structures whose children lie several membership
links below their parents. They do not assume ranks or universes.

`descendantRecursionSolution(g,F)` is the corresponding local-solution
predicate with history restricted to `tc(x)` rather than `x`. The same proof
engine establishes `tc-recursion-agreement`, `tc-recursion-union`,
`tc-recursion-extension`, `tc-recursion-existence`, and `tc-recursion-domain`.
The exact-domain result supplies a solution on `tc(succ(root))`; `tc-singleton`
identifies that set with `tc({root})`. These statements remain finitary.

Recursion uses set-sized graphs built with the existing ordered `pair`.
Nothing requires a set-theoretic representation of that pair, universes, or
an infinity axiom. Temporary binder contexts are explicitly erased before
applying an outer predicate or recursion body.

## Proofs

The following challenges have exported, independently replayed kernel proofs:

- `ordinal-empty`, `ordinal-member`, `ordinal-successor`, `ordinal-comparison`;
- `membership-asymmetric`, `membership-irreflexive`;
- `successor-membership`, `successor-injective`;
- `tc-contains`, `tc-transitive`, `tc-least`, `tc-idempotent`, `tc-monotone`;
- `membership-minimum`, `membership-induction`;
- `nat-zero`, `nat-successor`, `nat-member`, `nat-cases`;
- `nat-induction`, `nat-weak-induction`;
- `graph-application`, `graph-restriction`, `graph-insertion`;
- `recursion-agreement`, `recursion-union`, `recursion-extension`, `recursion-existence`;
- `membership-recursion`, `nat-recursion-zero`, `nat-recursion-successor`.

The minimum theorem chooses a witness a of P, restricts P to tc(succ(a)), and
uses regularity to obtain a minimal member. Transitivity ensures that every
member of that selected set remains inside the bound. Its minimality therefore
holds for the original predicate, not only for its restriction to the bound.
Membership induction applies this theorem to the counterexample predicate.
The reusable `set_theory_restricted_induction` theorem restricts membership
induction to any predicate D closed under membership. Its hypotheses are
closure of D and progressiveness of P within D; its conclusion is
`all x. D(x) => P(x)`. Predicate evaluations remain explicitly rounded.
Strong natural induction applies this theorem with D = natural, using
`nat-member` for closure. Ordinary (`nat-weak-induction`) induction then uses
the zero-or-successor cases. Ordinal comparison uses two membership inductions.

Formula comparison uses `fol_match` from `prover/logic/fol.h`: it preserves
identical subexpressions, compares arguments of matching operators, and exposes
definitions or context substitutions only when needed. It returns a checked
kernel equality, or zero if its bounded attempt cannot establish a match.
`fol_match_with` accepts a work limit and symbol IDs at which unfolding must
stop; congruence still works across those boundaries. `fol_equal` tries this
matcher first, then uses a larger bounded comparison with quantified witnesses
and derived choice extensionality as a fallback. This can compare predicates
that agree under a genuine binder without assuming pair eta for arbitrary
contexts. Successful subcomparisons are cached; explicit unfolding boundaries
and work limits still apply. Explicit
evaluation and the conversion of library statements to the prover's existing
representation remain available; they are not replaced by the matcher.

`fol_fold_begin` / `fol_fold_end` preserve a named pointwise definition during
context evaluation. The context law is derived on first use and shared as a
library theorem; registration does not assert that the law holds. Its named
library dependencies are processed recursively using their binder metadata,
including the graph and set operations inside `membershipRecursion`. Every
transport equation is derived through the kernel. Completed laws remain
available to matching after the folding scope ends, survive saved states, and
are retained independently of the bounded recipe cache. Context maps such as
`ctxKeep` use their dedicated substitution rules. Changing a
folding scope clears cached evaluations, since their output representation may
change. Natural-number proofs keep `natural` folded this way, with a separately
proved rounding law, and open it only to inspect its defining conditions.
Subset, unordered-pair, big-union, singleton, image, and selection context
transport use shared laws. The latter laws work for arbitrary context maps,
without requiring a left inverse. `fol_value` and `fol_object_congruence`
handle object-valued bodies without the rounding used for predicates.
The general induction theorem and these recipes are retained in theory dumps
when saving is enabled.

The recursion formulas are:

- `membership-recursion`: R(x,F) = F(x, {(y,R(y,F)) | y ∈ x});
- `nat-recursion-zero`: N((a,0),F) = a;
- `nat-recursion-successor`: natural(n) implies
  N((a,succ(n)),F) = F(n,N((a,n),F)).

Their proofs are in `prover/sets/recursion.inc`, alongside the other
set-theory proofs in `prover/sets/theorems.c`. Basic graph tools live in
`prover/sets/graphs.c`; they do not depend on Cantor–Bernstein. Application
is specified on the domain of a functional graph. Restrictions, compatible
edge insertion, and images of graph maps have shared proof recipes. Function
uniqueness compares two edges using one quantifier over a pair.

Agreement fixes two local solutions and uses membership induction on their
argument: equal predecessor values give equal restricted graphs, hence equal
values at the current argument. For existence, membership induction chooses a
local solution for each predecessor. Their set-sized union is a local solution
because they agree on overlaps. Inserting the prescribed value extends the
solution to the current argument; if it was already present, its value agrees.
Restriction to tc(succ(x)) then justifies the choice in the definition of R.
Agreement identifies the restriction with the image of the recursively chosen
predecessor values. Neither induction uses an infinity or universe axiom.

Natural recursion applies this formula to its conditional step body. At zero,
the initial-value branch is selected. At succ(n), transitivity gives
bigunion(succ(n)) = n, and application of the predecessor graph retrieves N(n).

Shared lemmas eliminate the quantifiers in recursive solutions and families,
specialize agreement at a point, and introduce or retrieve a chosen solution.
They establish these facts on small parameters before substituting the large
graphs assembled by the induction. This avoids repeating context expansion
through choice witnesses; it reduces proof generation itself, independently
of the exporter's removal of unused steps.

Transitive membership and containment of a member as a subset also use shared
lemmas. Restriction domains are characterized by an exact kernel equality,
`x in domain(restrict(g,a)) = (x in domain(g) && x in a)`, valid even when g
is not a function. This avoids choosing function values merely to recover
edges that the domain-membership witnesses already provide. Equality of a
subgraph restriction with the larger graph's restriction is proved directly
by the two inclusions, without introducing another universal agreement claim.

Standalone certificates include all necessary library preparation. Current
measurements, with the default shared recipes, are approximately:

| Challenge | Exported kernel steps | Executed kernel steps | Uncompressed `.ump` bytes |
| --- | ---: | ---: | ---: |
| `membership-recursion` | 172,106 | 379,424 | 1,676,357 |
| `nat-recursion-zero` | 173,277 | 382,372 | 1,688,258 |
| `nat-recursion-successor` | 185,574 | 416,473 | 1,812,689 |

In a continued theory, zero adds about 1,300 steps after membership recursion;
successor then adds about 13,300. Reloading the already proved theorem exports
four steps. `--profile` reports executed costs as well as the exported count;
`--no-recipes` tests the derivations without shared recipes.

## Continue a saved development

```sh
./definitions/build-set-theory-challenge membership-minimum \
  build/set-theory/finitary.umd build/set-theory/minimum.umd
./prover/prove-set-theory build/set-theory/minimum.umd build/set-theory/minimum.ump \
  --save-state build/set-theory/theory.umd
./check-solution build/set-theory/minimum.umd build/set-theory/minimum.ump
./definitions/build-set-theory-challenge membership-induction \
  build/set-theory/theory.umd build/set-theory/continued.umd
./prover/prove-set-theory build/set-theory/continued.umd build/set-theory/continued.ump \
  --save-state build/set-theory/theory-next.umd
./check-solution build/set-theory/continued.umd build/set-theory/continued.ump
```

Previously named theorems are fetched rather than reproved. Reusable proof
recipes explicitly marked as library lemmas are retained and saved too. Ordinary
recipes use a bounded temporary cache, released at the end of its scope, and are
not added to checkpoint metadata. Proof-local intermediate lemmas should be
released as soon as their last use finishes. Export keeps only steps needed by
the final theorem; releasing a slot does not remove a necessary derivation.
 A checkpoint is a
trusted input snapshot, as described in [Formats.md](../Formats.md#theory-checkpoints).
Each proof is independently checked against the dump from which it started.

`make check-set-theory` checks all definitions, binder printing, streams,
implemented proofs, and checkpoint continuation. `make check-determinism` also
compares the complete challenge dumps across GCC/Clang and optimization levels.

## Integer arithmetic

`arithmetic.c` starts with integers directly. A negative integer -n is the
singleton {n}, for a positive finite ordinal n; zero is the empty set.
`toNat(x)` and `toInt(x)` return x in their respective domains and zero
otherwise. Arithmetic operations normalize their inputs, including iteration
counts, so their algebraic challenges are unconditional. For example,
`intAdd(x,0) = toInt(x)`, and the proved involution is
`intNeg(intNeg(x)) = toInt(x)`.

The definition order follows `ori.lg`: successor, iteration of successor by a
natural, signed addition, iteration of addition by a natural, signed
multiplication, and natural powers. Case splits use `ite`. Writing P for
`toNat`, N for `toInt`, and using integer addition/subtraction/negation,
`intMin(x,y) = N(x) - P(N(x)-N(y))` and
`intMax(x,y) = -intMin(-x,-y)`. Thus min/max depend on arithmetic. On integers,
P is the positive part. The library proves these reusable equations:

- `P(N(x)) = P(x)` (`int-positive-part-normalize`);
- `P(x) - P(-x) = N(x)` (`int-positive-part-decomposition`);
- `P(x + P(y)) = P(x) + P(y - P(-x))` (`int-positive-part-add`);
- `P(x * P(y)) = P(x) * P(y)` (`int-positive-part-mul`).

Together with P's existing zero and idempotence laws, these yield min's
commutativity, associativity, absorption, idempotence and translation laws
through exact kernel equalities. Positive-part preparation uses the two integer
representations, the fact that `P(-n)=0` for naturals, and one induction proving
natural addition closure. Scaling additionally proves natural multiplication
closure by induction, reusing addition closure. Neither uses order theorems.
Max laws reuse min laws through checked, shared negation-duality lemmas. A small untrusted
additive-group normalizer produces proofs using associativity, commutativity,
inverses and normalization; it adds no kernel rules.

Positive-part addition uses three cases. For nonnegative x, `x+P(y)` is
natural regardless of y. For negative x, nonnegative y reduces both sides to
`P(x+y)`; negative y reduces both to zero. Direct subtraction and negation
rewrites replace recursive simplification of both sides. Natural addition
closure is cached in the form `natural(a) && natural(b) => natural(a+b)`;
fixed-point and negative-representation facts are shared too.

Order is then defined by `intLess(x,y) = not(eq(intMin(x,y),N(y)))`.
Non-strict order is `eq(intMin(x,y),N(x))`, equivalently `not(intLess(y,x))`.
Min selects one of its endpoints by the definition of P, establishing
linearity. Non-strict transitivity follows from min associativity; strict
transitivity follows from it and asymmetry. Order translation follows from
min translation and cancellation of a common summand in equality. Integer
successor invariance is an instance of translation by one. No separate
induction or sign-based comparator is retained for those order laws.

The order definition and affected challenge identifiers have new versions;
rebuild order challenge dumps from the finitary base. Older order checkpoints
are not migrated automatically. There is no division, modulo, omega set, or
universe dependency.
`ori-challenges.lg` supplies the intended algebraic targets, adjusted for these
normalization conventions.

```sh
./build-axioms --fragment finitary build/finitary.umd
./definitions/build-arithmetic-challenge ordered-ring \
  build/finitary.umd build/ordered-ring.umd
./prover/prove-arithmetic build/ordered-ring.umd build/ordered-ring.ump \
  --save-state build/arithmetic.umd
./check-solution build/ordered-ring.umd build/ordered-ring.ump
```

Both programs support `--list` and `--help`. The builder accepts `-` for input
or output. Saved theories and proof options work as for set theory; the two
libraries share command-line drivers without linking the standalone builder
to proving code.

There are currently 120 challenges, all with independently replayed proofs. Completed proofs
cover normalization and representation, closure of every arithmetic operation,
negation involution, successor/predecessor cancellation, all three recursion
base and successor equations, multiplication by zero and one, and min/max
closure and idempotence. The additive group laws are proved: both zero laws,
commutativity, associativity, and additive inverses. Addition commutes with
successor and predecessor in either argument. Repeated addition preserves
sums and negation; signed multiplication consequently preserves negation in
its first argument and distributes over that argument. Both multiplication
identities, commutativity, associativity, and both distributive laws are proved.
Multiplication commutes with successor and predecessor in either argument.
The strict comparison is irreflexive, asymmetric, transitive, and satisfies
trichotomy on normalized inputs. Its non-strict reverse is transitive as well.
Min and max are commutative, associative, and obey both absorption laws.
Zero is strictly less than one. Integer successor and translation preserve
strict comparison, and negation reverses it. Min and max commute with
translation and are exchanged by negation. Nonnegative multiplication preserves
order, positive multiplication preserves strict order, and strictly positive
factors have a strictly positive product. Both left and right multiplication
versions are proved.

The proofs follow natural induction on both nonnegative integers and their
negative representations. The integer case helper transports the latter
proof through the explicit equality identifying the represented integer.
Closure only needs natural zero/successor cases: the total step operations
already return integers for arbitrary inputs. Shared canonical-addition and
signed-step lemmas avoid rebuilding these facts for each induction.

Named arithmetic operations have shared, proved context-transport laws. The
recursor's second argument is rebased under its binder; its first argument is
transported pointwise. These laws keep recursive definitions folded during
substitution and equality congruence. Incorrect folding declarations cannot
admit a theorem: the prover must derive the specified transport equation.

The `ordered-ring` challenge is a balanced conjunction of 50 core laws,
listed by `arithmetic_ordered_ring_laws` in `arithmetic.c`. It covers normalization
and closure, the commutative-ring equations, linear order, min/max laws,
translation and negation, and multiplication/order compatibility. The other
challenges retain independently reusable statements and saved theorems.
The nonnegative multiplication challenge uses `intMax(0,c)` as the multiplier,
so its equation holds without a premise. Strict positivity is separate: mere
nonnegative-product preservation would not suffice to exclude zero divisors.
No new axiom or unchecked theorem is used in these proofs.

`toNat` and `natSucc = succ ∘ toNat` belong to the natural-number definition
module. The existing `toNat` identifier is retained for checkpoint compatibility.
`nat-recursion-normalized-step` exposes the unconditional equation
`naturalRecursion((a,natSucc(n)),F) = let((toNat(n),naturalRecursion((a,toNat(n)),F)),F)`.
Its shared proof is used by the arithmetic recursion equations. Induction still
uses the guarded natural-induction theorem internally; moving it entirely to
normalized successor remains a separate optimization.

The following earlier standalone measurements include all prerequisite
preparation. Updated measurements after explicit lemma reuse appear below:

| Challenge | Exported steps | Executed steps | `.ump` bytes |
| --- | ---: | ---: | ---: |
| `negative-nat-disjoint` | 8,198 | 12,172 | 76,341 |
| `int-nat-add-zero` | 171,911 | 316,789 | 1,671,098 |
| `int-nat-add-step` | 192,179 | 357,199 | 1,876,341 |
| `int-pow-step` | 208,874 | 393,138 | 2,045,730 |
| `int-pow-closed` | 222,399 | 422,984 | 2,182,355 |
| `int-neg-involution` | 30,383 | 46,213 | 284,562 |
| `int-succ-prev` | 51,684 | 83,716 | 485,569 |
| `int-nat-add-succ-left` | 228,331 | 426,614 | 2,241,351 |
| `int-add-zero-left` | 228,174 | 431,774 | 2,241,074 |
| `int-add-comm` | 272,168 | 503,482 | 2,687,019 |
| `int-add-assoc` | 263,713 | 485,017 | 2,602,715 |
| `int-add-neg` | 276,210 | 513,062 | 2,728,129 |
| `int-mul-one` | 229,758 | 437,675 | 2,257,730 |
| `int-neg-add` | 284,941 | 529,304 | 2,818,914 |
| `int-nat-mul-add-left` | 281,742 | 524,084 | 2,783,883 |
| `int-mul-add-left` | 288,490 | 538,031 | 2,853,988 |
| `int-mul-one-left` | 258,159 | 485,394 | 2,544,577 |
| `int-mul-comm` | 301,250 | 574,273 | 2,985,230 |
| `int-distributive` | 301,366 | 572,105 | 2,986,483 |
| `int-mul-assoc` | 304,898 | 578,535 | 3,023,015 |
| `nat-recursion-normalized-step` | 186,239 | 348,890 | 1,815,117 |
| `int-positive-part-normalize` | 17,296 | 28,277 | 161,460 |
| `int-positive-part-decomposition` | 240,886 | 464,362 | 2,371,819 |
| `int-positive-part-add` | 295,997 | 550,693 | 2,930,519 |
| `int-positive-part-mul` | 308,366 | 584,374 | 3,057,038 |
| `int-min-idempotent` | 276,279 | 518,786 | 2,728,889 |
| `int-less-transitive` | 303,776 | 571,371 | 3,010,280 |
| `int-not-less-transitive` | 301,243 | 564,633 | 2,984,778 |
| `int-min-assoc` | 300,602 | 565,029 | 2,978,172 |
| `int-max-assoc` | 301,574 | 566,538 | 2,986,916 |
| `int-less-successor` | 292,436 | 543,894 | 2,895,767 |
| `int-less-translate` | 292,467 | 544,670 | 2,894,909 |
| `int-less-negate` | 292,665 | 546,820 | 2,896,526 |
| `int-min-translate` | 286,888 | 532,578 | 2,837,020 |
| `int-min-negate` | 31,215 | 47,704 | 292,476 |

At that stage the combined `ordered-ring` certificate contained **344,707
exported kernel steps / 3,428,328 bytes**, generated in 693,104 kernel calls. These totals include
all preparation from the finitary axiom dump. `--eq-rewriting` also verifies
this challenge and exports 341,485 steps; ite rewriting remains the default.

| Implementation | Exported steps | Generated calls | `.ump` bytes |
|---|---:|---:|---:|
| Original comparison-based min | 377,684 | 717,519 | 3,761,934 |
| Positive-part min using the old order proofs | 386,539 | 771,700 | 3,853,809 |
| Positive-part min, order derived from min | 348,696 | 717,599 | 3,469,427 |
| Also derive multiplication/order through positive-part scaling | 348,347 | 719,109 | 3,465,176 |
| Targeted three-case positive-part addition | 344,707 | 693,104 | 3,428,328 |

Positive-part scaling removes the separate order inductions for multiplication:
min preservation gives non-strict monotonicity, and strict positivity reuses
monotonicity and additive translation. The subsequent positive-part addition
rewrite saves another 3,640 exported steps, 36,848 bytes and 26,005 generated
calls in the full proof.

From the same pre-existing saved checkpoint, `int-positive-part-add` shrank
from 15,284 to 11,507 exported steps and from 42,364 to 16,105 generated calls.
Of those 11,507 steps, 5,540 prepare natural addition closure and 2,062 prepare
other shared helpers; 3,905 cover the specific rewrites, case assembly and
bookkeeping. The current saved-theory sequence below is slightly cheaper
because an earlier theorem now prepares the shared negative-representation
helper. Standalone proofs include all their prerequisites.

For attribution within this exact certificate, each generated instruction was
assigned to its innermost named theorem or shared-recipe derivation. Exported
instructions retain the owner of their first recorded derivation. Thus shared
preparation is counted once, separately from callers, and the columns below
partition the totals without overlap. Temporary instrumentation produced a
byte-identical certificate that passed independent replay.

| Area | Exported steps | Generated calls |
|---|---:|---:|
| Shared Boolean, equality, quantifier and context machinery | 14,168 | 23,550 |
| Context laws for defined functions | 17,065 | 35,578 |
| Shared set-theory proof machinery | 8,001 | 11,662 |
| Transitive closure and membership induction | 14,656 | 21,246 |
| Ordinals, naturals and natural induction | 15,786 | 25,515 |
| Set-function and graph helpers | 26,364 | 36,691 |
| Recursion existence and construction helpers | 104,506 | 206,470 |
| Recursion agreement, equations and evaluation | 23,594 | 57,271 |
| Integer representation and normalization | 7,270 | 15,288 |
| Integer successor/predecessor | 5,446 | 8,208 |
| Addition and additive-group laws | 34,688 | 65,711 |
| Multiplication laws | 19,258 | 42,150 |
| Shared arithmetic/group proof machinery | 22,623 | 43,760 |
| Positive-part preparation | 15,021 | 35,862 |
| Min/max laws and helper preparation | 5,007 | 13,732 |
| Order laws and helper preparation | 6,557 | 32,417 |
| Multiplication/order compatibility | 3,538 | 14,709 |
| Assembly and statement normalization | 1,159 | 3,284 |
| **Total** | **344,707** | **693,104** |

Min/max and order themselves account for **11,564 exported steps (3.4%)**;
including their positive-part preparation gives **26,585 (7.7%)**. Multiplication
compatibility with order is listed separately. Recursion existence, agreement
and evaluation account for 128,100 exported steps (37.2%), before shared graph,
context and foundational machinery.

Within the min/order rows, min associativity owns 828 exported steps, min
commutativity 490, min translation 463 and min absorption 337. Their shared
preparation is in separate rows; these counts differ from the saved-theory
measurements below because the full certificate shares and slices all proofs
at once. The natural-order membership characterization is absent from this
certificate and is tested separately.

The saved-theory test in `tests/test-arithmetic.py` measures additions to an
already checked theory. The following are selected stages of that sequence;
prerequisite lemmas were saved earlier, so these are not standalone costs.

| Added result | Exported steps | Generated kernel calls |
|---|---:|---:|
| `int-positive-part-normalize` | 2,362 | 5,354 |
| `int-positive-part-decomposition` | 6,352 | 11,695 |
| `int-positive-part-add` | 11,061 | 15,107 |
| `int-positive-part-mul` | 7,195 | 10,219 |
| `int-min-comm` | 531 | 919 |
| `int-min-assoc` | 1,108 | 2,078 |
| `int-min-absorption` | 2,871 | 6,175 |
| `int-min-translate` | 472 | 674 |
| `int-mul-comm` | 4,627 | 6,884 |
| `int-mul-assoc` | 5,243 | 7,039 |
| `int-less-successor` | 4 | 6 |
| `int-less-translate` | 4 | 6 |
| `int-less-negate` | 4 | 6 |
| `int-mul-natural-monotone` | 2,704 | 5,777 |
| `int-min-mul-nonnegative` | 1,198 | 7,159 |
| `int-positive-natural-mul-successor` | 1,853 | 2,299 |
| `int-positive-mul` | 425 | 519 |
| `int-not-less-mul-nonnegative` | 175 | 229 |
| `int-less-mul-positive` | 237 | 332 |
| `int-mul-cancel-positive` | 1,194 | 1,572 |
| `ordered-ring` | 1,074 | 1,601 |

The order proofs share endpoint selection, equality cancellation, and
argument-normalization lemmas. The shared-recipe cache has 256 entries; the
combined proof uses 232. Arithmetic rewrite lemmas also retain a
named kernel-equality form, avoiding repeated challenge unfolding and `eq`
elimination. These forms are checked and saved through the same named-lemma
store as other proved theorems.

Earlier optimizations included using sign laws instead of a second induction
for additive inverses, multiplication commutativity and multiplication
associativity. Shared Boolean and guarded-equality templates consume proved
premises while specializing, instead of constructing intermediate conjunction
proofs. Equality symmetry uses its exact commutativity equation.

The mathematical-library drivers cache at most 32,768 immutable reflexivity
facts, allocating theorem slots on demand. This avoids regeneration without
copying facts on cache hits. Increasing this bound to 65,536 produced no further
saving in the measured ordered-ring proof. The cache is released before saving
a theory; SAT/SMT drivers do not enable it. `MICROMATH_SLOT_STATS=1` reports the
library proof's live/peak theorem-slot counts. Folding scopes invalidate only
normal-form evaluation results, preserving valid kernel substitution results.
Before the positive-part change, the larger identity cache reduced generation from 788,224 to 717,519 calls
relative to a 1,024-entry cache; peak live theorem slots rose from 70,431 to
99,248, while the exported certificate remained byte-identical.

The saved-theory figures above separate reusable preparation from subsequent
laws. For example, min associativity adds 1,108 exported steps / 2,078 generated
calls once the positive-part lemmas are saved. Its standalone certificate
includes the set-theory, recursion and additive-group prerequisites
needed to prepare those lemmas.

Other experiments did not help: increasing local substitution memo capacities
from 128 to 512 made no difference, and a folded context-substitution proof for
membership recursion increased the certificate by 4,645 steps. Both changes
were discarded. These measurements are comparisons within this development,
not claims of minimal possible proofs.

The standalone `int-less-natural` characterization proves agreement with
ordinal membership by natural induction, using the already proved order
successor law and `ordinal-successor-comparison`. Its zero case uses
`ordinal-zero-order`. The signed natural characterizations then use negation
reversal and natural positive-part facts, including `negativeNat(0)=0`.
These characterization proofs are not prerequisites of `ordered-ring`.

Multiplication/order compatibility goes through `toNat`. Natural product
closure follows by induction from addition closure. Splitting only the sign
of the first integer then proves `P(x * P(y)) = P(x) * P(y)`, using
multiplication's negation law in the negative case. Expanding min and applying
this equation plus distributivity gives
`min(a * P(c), b * P(c)) = min(a,b) * P(c)` by exact equalities.
Non-strict monotonicity follows from the definition of order through min.
For strict positivity, monotonicity gives `x*n >= 0`; translating `0 < x`
gives `x*n < x*n+x`. A positive integer's natural predecessor supplies the
index, and strict multiplication monotonicity applies positivity to a positive
difference times a positive factor. Neither monotonicity nor strict positivity
has a separate induction proof anymore.

Loading an already proved challenge exports four steps. `make check-arithmetic`
checks every challenge's definitions-only construction, independently replays
all 120 proofs, enforces proof-size bounds, exercises saved theories, and
checks the combined certificate with both rewriting backends. The kernel and
axiom declarations are unchanged by the arithmetic development.

### Arithmetic lemma reuse

The arithmetic prover retains the exact closure equation
`toInt(op(a,b)) = op(a,b)` once per integer-valued operation. Group
normalization, positive-part proofs and rational prerequisites all use this
same helper. Diagonal applications use a one-argument template, preserving
`op(a,a)` even before a unary law for `op` has been registered. Other small
arithmetic templates also omit unused parameters, avoiding unnecessary pair
packing and projections.

The exposed formula of each arithmetic theorem is retained separately from
its challenge wrapper. Exact idempotence equations and the two fixed facts
`toNat(0) = 0` and `toInt(0) = 0` are reused directly. This does not enable a
cache of arbitrary intermediate proof results.

Starting from the same finitary `ordered-ring` challenge:

| Measurement | Before explicit reuse | After |
|---|---:|---:|
| Exported kernel steps | 275,994 | 256,304 |
| Generated kernel calls | 570,554 | 495,979 |
| `.ump` bytes | 2,730,230 | 2,530,353 |

Seven measured alternating runs after warmup gave median wall times of
194 ms before and 176 ms after on the development machine, including loading,
proof generation and export. Standalone min associativity decreased from
232,045 to 218,853 exported steps; multiplication associativity from 236,030
to 225,842. Exponentiation-step cost is essentially unchanged. These are
measured improvements, not claims of optimal proofs.

The zero-normalization facts alone remove 44,282 generated calls from the
combined proof without changing the exported certificate: export already
shared these repeated results. Keeping them during generation also reduced
runtime. `make check-arithmetic` bounds both generated and exported work,
including all prerequisites, and checks independent and resumed proofs.

### Natural numerals

Try the standalone demo with an axiom dump of your choice:

```sh
make build-axioms definitions/number-demo print-dump
mkdir -p build/number-demo
./build-axioms --fragment finitary build/number-demo/axioms.umd
./definitions/number-demo 12345 build/number-demo/axioms.umd build/number-demo/number.umd
./print-dump --smt --no-numbers build/number-demo/number.umd
./print-dump --named --numbers build/number-demo/number.umd
./print-dump build/number-demo/number.umd
```

The three views show the expanded arithmetic expression, the individual
number-labeled definitions, and the decimal shorthand `def my_number = 12345`.
`definitions/number-demo NUMBER AXIOMS.umd OUTPUT.umd` accepts nonnegative
decimal integers of arbitrary size, including leading zeros. Either file can
be `-` for piping. It adds a fresh alias named `my_number` and any missing
arithmetic definitions, preserving the input axioms and existing symbol names.
Integer addition, subtraction, multiplication, and comparisons receive infix
notation when present; `intSquare` remains unary prefix notation. An input
already containing `my_number` is rejected. Finitary axioms suffice;
a stronger axiom dump or a saved theory also works. No proofs are generated.

`require_integer_square(state)` defines `intSquare(X) = intMul(X,X)`.
`definitions/numerals.h` provides `definition_numeral(state, decimal)` for
arbitrary-size decimal naturals and `definition_numeral_u64(state, value)` for
host integers. Input contains decimal digits only; leading zeros are accepted.
Both use the ordinary definition state, including its term sharing and prover
adapter. They perform no proof operations. Repeated requests, including after
loading a dump, reuse the same symbols.

The standard forms of 0, 1 and 2 are `false`, `true` and `two`. For larger n,
let k be the largest power of two not exceeding `floor(log2(n))`, and write
`n = a * 2^k + b`. Both a and b are smaller than `2^k`, with a nonzero.
Build the radix by squaring `two` exactly `log2(k)` times, recursively encode
a and b, and apply the shared constructor
`digiCons_j(X,Y) = intAdd(intMul(X,square^j(two)),Y)`, where `j=log2(k)`.
The special block `digiCons_j(1,0)` reuses the radix itself. For example:

| Number | Standard expression |
|---|---|
| 3 | `digiCons0(true,true)` |
| 4 | `intSquare(two)` |
| 8 | `digiCons1(two,false)` |
| 9 | `digiCons1(two,true)` |
| 16 | `intSquare(intSquare(two))` |

These terms require only the finitary axioms and arithmetic definitions.
`print-dump` defaults to displaying them as decimal numbers and omitting the
`true =` part while keeping `axiom`. Use `--no-numbers` to inspect their arithmetic structure.
The printer preserves noncanonical arithmetic expressions and named aliases;
very large square chains retain structural notation as described in Formats.md.
`make check-numerals` checks exact canonical shapes, large inputs, sharing,
definitions-only construction and numeral/structural printing.

digiCons is the sole canonical numeral representation; no environment option is
needed. `digiCons3` uses radix 256. Constructors are shared structurally, without
new axioms or per-number metadata. Blocks with high digit one or low digit zero
still use the constructor, except for the shared `(1,0)` radix case.
Expanded multiplication/addition expressions remain ordinary arithmetic terms,
not canonical numerals. Rebuild old-format challenges and theories before using
them with the numeral prover; the independent proof file format is unchanged.

```sh
./definitions/number-demo 12345 axioms.umd number.umd
make check-numerals check-digicons
```

The prover prepares radix-specific addition, low-digit addition, carry,
multiplication, zero-digit and normalization lemmas lazily. Addition rewrites
both digits with one constructor congruence, and a smaller addend changes
only the low digit until a carry occurs. Carries, overflow rebasing and radix
shifts use direct constructor identities: the reusable lemma builders unfold
the definition, but their concrete applications keep digit blocks folded.
Naturalness also uses a prepared constructor closure lemma. The equality
`digiCons_j(1,0) = square^j(two)` is retained per radix. Multiplication retains
the structural shift algorithm. Fraction factor planning recognizes the new syntax too;
factorizations still require ordinary kernel proofs. Small numeral theorem
keys retain their digiCons version identifier, and fresh and saved-theory
arithmetic tests check construction, calculation and replay.

Signed addition and multiplication use prepared sign-case lemmas with exact
operation endpoints, then compose directly with magnitude calculations. Their
on-demand small-result caches include operands from -16 through +16, inclusive;
results may be outside that interval. Entries survive theory saves. Existing
nonnegative tables cover 0..15 without duplicate signed entries. The diagnostic
small-cache switch disables both tables; `make check-numeral-signed` checks
endpoints, large operands, repetition, uncached runs and saved-theory replay.

`prover/arithmetic/numerals.h` adds proof-producing addition of these canonical
terms. In an active prover/lemma-store session, create a `NumeralProver` with
`numeral_prover_begin(definitions)`, then call `numeral_prove_add(p,a,b)`.
The returned kernel equality is `intAdd(a,b) = result X Y`, with the canonical
result symbol in `get_thm(theorem)->f`. Retain the theorem in the usual way
if needed beyond the enclosing scratch scope; finish with `numeral_prover_end`.
`numeral_prover_prepare` optionally prepares the shared library in advance.

Addition traverses the shared term graph, aligns radix blocks, recursively
adds low/high parts, and propagates carries through proved block equations.
It never converts large operands to machine integers or expands them into
successor chains. Each pair of summands from 0 through 15 has an on-demand
cached equality theorem. Reusing it takes zero kernel operations; at most
256 such entries are retained. The ordinary named-lemma store also preserves
these entries across theory saves. Host arithmetic chooses the expected small
result, but the kernel checks its derivation just like every larger addition.
`numeral_prove_mul(p,a,b)` similarly returns `intMul(a,b) = result X Y`.
Its additional shared lemmas are prepared lazily, or explicitly with
`numeral_prover_prepare_mul`. Addition-only users do not pay this preparation.

`make check-numeral-add` exhaustively checks the small cache, checks carries and
random operands up to 2,048 bits, saves/reloads the cache, and independently
replays the exported certificates. On its 90-case large-operand fixture:

| Small-addition cache | Library preparation | Subsequent kernel calls | Exported steps | Proof bytes |
|---|---:|---:|---:|---:|
| Enabled (default) | 557,036 | 783,870 | 413,563 | 4,156,156 |
| Disabled | 557,036 | 3,476,104 | 413,563 | 4,156,156 |

The subsequent calls include assembling the fixture's conjunction of results.
The cache saves 77% of those calls. Export size stays unchanged because the
exporter already shares repeated facts. Reloading all 256 saved small results
requires no small derivations and exports 1,416 steps / 18,492 bytes to assemble
and prove the fixture again. `numeral_prover_stats` exposes cache hit/build
counts; `numeral_prover_cache_small(p,false)` disables this cache for comparison.

Multiplication splits a factor into high and low radix blocks and recursively
multiplies its coefficients. Multiplication by a radix uses structural shifts;
aligned coefficients and overflow are collected directly, and general sums
use the addition prover. Zero, one, pure radices and blocks without a low part
have separate shortcuts. No successor chains or unchecked numerical equalities
are used.

There is a separate persistent table of at most 256 small products with both
factors below 16. As for addition, a hit emits zero kernel steps. During one
larger multiplication, a bounded table also shares additions, products and
shifts, retaining at most 4,096 temporary facts. These reservations are released
before returning the result; this table does not accumulate across calls or
get saved as named lemmas. Disable it for measurement with
`numeral_prover_share_work(p,false)`; the small tables remain enabled.

`make check-numeral-mul` checks all 256 small products, saved-cache replay,
random and boundary cases, and large sparse/repeated-block operands. Its
66-case benchmark includes dense random operands up to 512 bits:

| Multiplication configuration | Library preparation | Subsequent kernel calls | Exported steps | Proof bytes |
|---|---:|---:|---:|---:|
| Default: small tables and temporary sharing | 584,989 | 6,563,160 | 2,584,051 | 31,760,262 |
| Temporary sharing, small tables disabled | 584,989 | 6,979,755 | 2,584,051 | 31,760,262 |
| Small tables, temporary sharing disabled | 584,989 | 19,503,868 | 2,584,051 | 31,760,915 |

The byte difference in the last row comes from certificate encoding; the
number of exported steps is identical. Both caches primarily eliminate work
before export. Replaying all 256 small products from a saved theory rebuilds
no product proofs and exports 1,725 steps to assemble the test challenge.
`NumeralProofStats` reports product hits/builds, shifts, temporary-cache hits
and the maximum temporary entry count alongside the addition counters.

Canonical numerals also support structural `numeral_compare`, and checked
`numeral_prove_less`, `numeral_prove_min`, and `numeral_prove_max`. Comparison
visits radix ranks and high/low blocks without expanding a power into bits.
For `a≤b`, a structural subtraction builds canonical `d=b−a`; the addition
prover verifies `a+d=b`. Natural-number closure, integer order translation,
and strict positivity then prove the selected min/max and, for `a<b`, the
strict comparison. A one-entry order cache and per-node natural facts share
work between min and max; returned order proofs are copied into scratch so
cache replacement cannot invalidate them.

The 24-case comparison fixture includes reversed and equal operands, borrows
across radix boundaries, and values up to 2,048 bits. Its independently
replayed certificate exports 404,556 steps from finitary axioms, including
library preparation. Reusing the saved theory exports 35,290 steps for the
24 additions, min/max results, and strict comparisons.

### Rational definitions and challenges

The rational layer contains **113 proof challenges, all with independently
replayable kernel proofs**. These cover pair encoding, equivalence, canonical
normalization, integer embedding, totalization, rational arithmetic, reciprocal
and division laws (including zero), positive parts, and min/max. The order
laws include translation and multiplication by a nonnegative rational. The
examples prove `1/2 + 1/2 = 1` and `2/2 = 1`. The library uses the finitary
fragment only.
The standalone builder links the kernel, dump metadata and definition library,
without prover code, and can only append definitions:

```sh
./build-axioms --fragment finitary finitary.umd
./definitions/build-rational-challenge --list
./definitions/build-rational-challenge rat-half-add finitary.umd half-add.umd
./print-dump half-add.umd
```

Integer compatibility is stated without hypotheses: for example,
`ratAdd(toInt(x),toInt(y)) = intAdd(x,y)`, and
`ratPos(toInt(x)) = toNat(x)`. The integer operations on the right already
normalize their inputs. This convention also applies to subtraction,
multiplication, negation, min and max.

The available proofs can be generated with `./prover/prove-rationals
challenge.umd solution.ump` and independently replayed with
`./check-solution challenge.umd solution.ump`. Run `make check-rational-proofs`
to prove every challenge from finitary axioms, continue a saved library in
dependency order, and replay the certificates with the standalone checker.
Rational equivalence has checked reflexivity, symmetry, and transitivity
proofs. Transitivity rearranges cross products and applies the arithmetic
library's positive-multiplier cancellation theorem. The raw pair encoding has
checked decoding, injectivity, and validity proofs. The least denominator is
proved positive for valid codes. Normalization preserves equivalence: its
chosen numerator satisfies the cross-product equation at the least denominator.
The certificate exports 58,459 kernel steps, including its prerequisite libraries.
Normalization minimality, uniqueness, idempotence, and rational closure are also
proved. Uniqueness uses ordinal comparison to equate the least denominators,
then positive-multiplier cancellation to equate the numerators.

The continued-theory test separates new proofs from their prerequisites:

| New theorem (prerequisites already loaded) | Exported steps |
| --- | ---: |
| Normalization uniqueness | 2,939 |
| Normalization idempotence | 119 |
| Normalization closure | 175 |
| Multiplication validity and coordinate preparation | 1,769 |
| Addition validity and coordinate preparation | 751 |
| Raw multiplication equivalence congruence | 1,444 |
| Raw addition equivalence congruence | 1,885 |
| Normalize raw multiplication before/after its inputs | 256 |
| Normalize raw addition before/after its inputs | 249 |
| Rational addition commutativity | 154 |
| Rational multiplication commutativity | 135 |
| Integer embedding | 5,326 |
| `toRat` closure (identity/outside laws loaded) | 959 |
| `toRat` idempotence | 29 |
| Addition / multiplication closure | 328 / 273 |
| Addition with zero / multiplication by one | 995 / 887 |
| Inverse of zero | 352 |
| Multiplication by zero / division by zero | 942 / 62 |
| Raw multiplication / addition associativity | 1,249 / 1,743 |
| Rational multiplication / addition associativity | 1,384 / 1,521 |
| Raw negation validity / equivalence congruence | 436 / 1,018 |
| Normalize raw negation before/after its input | 192 |
| Raw additive inverse / double negation | 1,198 / 551 |
| Rational negation closure | 171 |
| Rational additive inverse / double negation | 540 / 345 |
| Subtraction cancellation / self-subtraction | 134 / 37 |
| Subtraction closure / input normalization | 12 / 81 |
| Raw fraction distributivity (equivalence) | 2,495 |
| Rational distributivity | 1,594 |
| Negation of a sum | 420 |
| Raw reciprocal validity and coordinate preparation | 5,902 |
| Rational reciprocal closure | 171 |
| Division closure / input normalization | 12 / 82 |
| Nonzero raw fraction times its reciprocal represents one | 3,218 |
| Rational multiplication by a nonzero reciprocal | 1,363 |
| Self-division, including the zero case | 1,583 |
| A factor of a unit product is nonzero | 585 |
| Uniqueness of a multiplicative inverse | 527 |
| Reciprocal involution | 934 |
| Inverse of a product (including shared rearrangement preparation) | 2,537 |
| Integer compatibility: add / multiply / negate | 1,151 / 887 / 454 |
| Integer compatibility: positive part / subtract / min / max | 484 / 510 / 669 / 477 |
| Raw positive-part validity and coordinate preparation | 478 |
| Raw positive-part congruence / normalization / idempotence | 1,815 / 192 / 467 |
| Rational positive-part closure / idempotence | 171 / 312 |
| Min commutativity, including common-denominator helper preparation | 9,793 |
| Min associativity / translation / absorption | 3,804 / 3,483 / 3,471 |
| Min idempotence | 234 |
| Max idempotence / commutativity / associativity | 109 / 85 / 257 |
| Max absorption / translation | 125 / 293 |
| Positive-part decomposition / addition closure / nonnegativity | 1,214 / 2,248 / 481 |
| Disjoint positive/negative parts, including fraction-product helper preparation | 4,111 |
| Min compatibility with nonnegative multiplication | 4,128 |
| `2/2 = 1`, including numeral helper preparation | 5,831 |
| `1/2 + 1/2 = 1` | 463 |

The complete fresh certificates additionally include the integer and set
libraries; these incremental counts are not their standalone sizes.

Integer embedding compares the normalized denominator with one. Positivity
excludes zero, and minimality excludes denominators greater than one. The
multiplication unit law then recovers the original numerator without another
cancellation proof. The shared numeral library supplies the equality between
`true` and the ordinal successor of zero.

Raw addition, multiplication, negation and positive part each retain one theorem containing
validity and the numerator/denominator equations. Their named validity theorems
are projections of that result. Later algebra instantiates the retained theorem;
it does not reprove integer closure or denominator positivity. A shared
positive-natural-product lemma supplies the latter during preparation. These
templates are stored with the library even if the bounded recipe cache fills.
The regression tests check single preparation on a fresh proof, no preparation
on resumed associativity/distributivity proofs, and reuse with the cache disabled.

This reduced raw distributivity from 8,031 to 2,495 exported steps, raw addition
associativity from 3,933 to 1,743, and raw multiplication associativity from 3,772
to 1,249. Together, preparing addition and multiplication now costs 2,520 steps
(previously 2,837 for their validity proofs). Across the continued rational
library test, the change saves 19,921 exported steps, including preparation.

Raw associativity is proved by decoding just the intermediate pairs and
applying integer associativity/distributivity to their coordinates. Public
associativity removes redundant `toRat` calls using closure, removes inner
normalizations using raw congruence, then applies the raw equation. Exact
rewrites operate on the opened expression DAG and stop at named definitions;
they do not unfold the recursion or choice implementations.

Negation changes the numerator and preserves the positive denominator.
Normalization congruence transfers its raw laws to rational arithmetic.
Negation of a sum then follows from the additive-group laws by exact rewriting,
without decoding fraction coordinates again. For distributivity, the raw
right-hand fraction has both coordinates multiplied by the left operand's
denominator; integer polynomial rearrangements prove cross-product equality.
The public distributivity theorem only moves normalization through the operations
and applies this equivalence.

Reciprocal preparation handles zero before swapping coordinates. For a nonzero
numerator, it proves a positive absolute-value denominator and retains the
signed numerator, denominator and validity together. The integer library's
`magnitude.inc` supplies absolute-value sign and nonzero lemmas, plus the exact
identity `x * ite(natural(toInt(x)), y, -y) = abs(x) * y`. This identity replaces
repeated conditional sign calculations: the raw reciprocal-product proof shrank
from 4,736 to 3,218 exported steps, including preparation of the new helper.
The public reciprocal law uses canonicality to turn a nonzero rational into a
nonzero numerator, then applies raw correctness through normalization.
Self-division handles `toRat(x)=0` separately, giving zero in that case and one
otherwise. Its continued proof reuses all reciprocal preparation.

The remaining reciprocal algebra in `multiplicative.inc` uses only rational
multiplication laws. If `x*y=1` and `x*z=1`, associativity and the unit laws give
`toRat(y)=toRat(z)`. A factor of a product equal to one is nonzero after
totalization, since replacing it by zero would force `1=0`. Double inversion
then follows from inverse uniqueness. For product inversion, a shared
four-factor rearrangement proves `(x*y)*(inv(x)*inv(y))=1` when both normalized
inputs are nonzero, and uniqueness identifies this candidate with `inv(x*y)`.
The zero cases use the existing zero and normalization equations. These proofs
never decode a fraction; resumed-proof tests explicitly reject fresh raw
coordinate or denominator-positivity preparation.

For lattice arithmetic, `fractions.inc` proves that scaling a numerator and
positive denominator together preserves normalization. It retains coordinate
and operation laws for normalized fractions with a common denominator. A local
expression cache shares repeated translations. This transports the integer
min laws directly, including associativity, instead of repeating their sign
cases over rationals. Multiplication uses a separate retained law whose output
denominator is the product of the input denominators.

The expression evaluator carries unconditional kernel equalities throughout
these calculations. It eliminates the equality predicate once when applying a
fraction lemma, rather than carrying a `true` guard through each congruence and
transitivity step. The rational prover retains exact forms of its named
equational laws, and the integer scaling lemma remains available even when the
bounded recipe cache fills.

In one shared certificate proving all 113 challenges, these changes reduced
exported steps from **437,754 to 417,097**, generated calls from **1,097,455 to
944,052**, and certificate bytes from **4,384,472 to 4,174,466**. Min/max work
fell from **23,545 to 8,532 exported steps**, including nonnegative multiplication
compatibility. Shared fraction preparation accounts for another **13,022**
steps, and is also used by positive-part proofs; integer and set prerequisites
are counted separately. These shared-certificate counts differ from the table
above, where each theorem starts a new process with saved prerequisites. Further
explicit reuse of integer closure and zero-normalization equations reduces
the same combined rational certificate to **395,949 exported steps / 818,442
generated calls / 3,959,214 bytes**, without changing the rational statements.

`lattice.inc` derives max's laws from min through negation duality; these proofs
need no fraction decoding. Min idempotence and positive-part nonnegativity also
use short rational equality proofs. `examples.inc` uses the numeral library and
field laws without unfolding the selected representative of `1/2`.

The profiler labels typed-coordinate, scaling, fixed-denominator-operation,
and fraction-multiplication preparation separately. Regression tests check that
each helper is prepared once and is reused after loading the saved library.
The continued-theory counts above include preparation only where stated; a
fresh min-commutativity certificate, for comparison, has 377,002 exported steps
including all integer and set prerequisites.

The rational prover also separates integer compatibility, totalization, basic
identities, associativity, negation, distributivity and reciprocals into their
own `.inc` files beside the pair, equivalence and normalization proofs.

The input may also be a saved theory. Already present definitions are reused;
`-` works for input/output as with the other challenge builders. Selecting
another challenge preserves earlier definitions and changes the challenge role.

`definitions/pairs.c` supplies the basic set-theoretic ordered pair
`kuratowskiPair(a,b) = {{a},{a,b}}`, independently of arithmetic. Its unary
`kuratowskiUnpair` chooses a logical coordinate pair whose Kuratowski encoding
is the given set and then explicitly repacks its two projections. On the range
of the encoding, both coordinates are unique; no eta law for the opaque logical
pair is needed. Outside the range its result is unspecified.
The shared set-only decoding/injectivity proofs are in `prover/sets/pairs.c`;
`kuratowski-descendants` in the finitary set-theory catalogue proves that both
coordinates lie in the encoding's transitive closure.

`definitions/rationals.c` uses the following raw fraction encoding:

- `ratPair(n,1) = n`.
- For other denominators, `ratPair(n,d) = kuratowskiPair(n,d)`.
- Its intended domain is an integer numerator and a positive natural denominator.

This preserves the existing integers literally. To see why the branches are
disjoint, a Kuratowski pair is nonempty and has no empty-set member, so it is
not a natural number. If it were a negative integer `{m}`, where m is a positive
natural, both its members would have to equal m. Thus its coordinates coincide,
and m is a singleton natural. The only singleton natural is 1, forcing both
coordinates to be zero. Consequently, any Kuratowski pair with nonzero second
coordinate is outside the integers. This stronger statement is the
`kuratowski-not-integer` challenge. Together with Kuratowski injectivity it gives
the required injectivity on `(integer, positiveNatural)`.

`ratUnpair` returns `(n,1)` for integers and otherwise uses `kuratowskiUnpair`.
`ratNumerator` and `ratDenominator` project this decoded pair. `ratPairValid`
checks the coordinate types and the exact encode/decode round trip. Equivalence
is defined only on valid codes, by cross multiplication:

```text
ratEquivalent(p,q) = ratPairValid(p) && ratPairValid(q)
                  && numerator(p)*denominator(q) = numerator(q)*denominator(p)
```

`ratLeastDenominator(p)` applies the existing `membershipMinimum` to positive
naturals d for which there exists an integer n with
`n*denominator(p) = numerator(p)*d`. For valid p this predicate is inhabited by
its current coordinates. On natural ordinals, a membership minimum is the least
natural. `ratNormalize(p)` then chooses the unique numerator at that denominator
and encodes the resulting coordinates. This requires neither a set of all
rationals nor a set of all naturals, and does not assume gcd machinery.

`rational(p)` means a valid code fixed by normalization. `toRat(p)` fixes
canonical rationals and returns zero otherwise: it does **not** reduce arbitrary
raw fraction codes. Construct fractions by division: `ratDiv(2,4)` gives 1/2,
whereas `toRat(ratPair(2,4))` is zero. Division also accepts negative denominators
and returns zero when the denominator is zero. Denominator-one rationals are
the existing integers.

Raw arithmetic is defined separately, without `toRat` or normalization:

```text
ratPairAdd(p,q) = ratPair(num(p)*den(q) + num(q)*den(p), den(p)*den(q))
ratPairMul(p,q) = ratPair(num(p)*num(q), den(p)*den(q))
```

Both operations preserve validity and equivalence. For either raw operation R,
valid p and q satisfy the proved equation
`ratNormalize(R(p,q)) = ratNormalize(R(ratNormalize(p),ratNormalize(q)))`.
Thus later arithmetic proofs can calculate with unreduced fractions and
normalize at the boundary. Their cross-product proofs reuse integer
distributivity and a shared four-factor permutation theorem.

All public arithmetic inputs pass through `toRat`:

```text
ratAdd(x,y) = ratNormalize(ratPairAdd(toRat(x),toRat(y)))
ratMul(x,y) = ratNormalize(ratPairMul(toRat(x),toRat(y)))
ratNeg(x) = ratNormalize(ratPairNeg(toRat(x)))
ratInv(x) = ratNormalize(ratPairInv(toRat(x)))
ratPos(x) = ratNormalize(ratPairPos(toRat(x)))
```

The `rat-add-raw` and `rat-mul-raw` theorems prove that these operations on
normalized valid inputs agree with normalizing the corresponding raw result.
The changed operations, their dependent definitions, and affected challenges
use updated metadata versions, so earlier definitions are not mistaken for
the new formulas in saved theories.

Raw negation negates the numerator, and raw positive part applies `toNat`
to it. Raw inversion returns zero for a zero numerator; otherwise it moves
the sign to the numerator and uses the absolute numerator as the new positive
denominator. This preserves the zero convention without constructing an
invalid fraction. Subtraction uses addition and negation; division uses
multiplication and inversion. The order operations follow the integer
library's equational construction:

```text
ratMin(x,y) = ratSub(toRat(x), ratPos(ratSub(toRat(x),toRat(y))))
ratMax(x,y) = ratNeg(ratMin(ratNeg(x),ratNeg(y)))
```

The challenge catalog in `definitions/rational-challenges.inc` starts with pair
injectivity, decoding and disjointness, then equivalence and minimal-denominator
normalization. Subsequent statements cover rational closure, totalization,
integer compatibility, additive and multiplicative laws, inverse/division,
positive-part laws, and the min/max lattice with translation and nonnegative
multiplication compatibility. Three/four independent objects are packed using
logical pairs rather than extra nested quantifiers. `rat-half-add` and
`rat-reduce-one` are concrete normalization examples.

`make check-rationals` checks definitions-only construction, sharing across
loaded dumps, printing, and standard input/output. A finite evaluator checks
the new encoding and arithmetic formulas against exact Python fractions, plus
ambient-context tests for the quantifier scopes. It interprets the established
integer library directly and uses a bounded witness domain; these checks are
not kernel proofs or a consistency model. `make check-rational-proofs` separately
checks every implemented kernel proof, saved-theory reuse, and incremental
certificate-size bounds.

Concrete fraction evaluation uses the numeral prover's normalization facts when
connecting rational operations to integer arithmetic. Compatibility templates for
addition, multiplication, negation and minimum retain exact integer application
endpoints, avoiding repeated general equality matching for concrete operands.
The proof of `ratInv(1) = 1` is retained once per calculator. Inverse-product
rewrites also use exact operation endpoints, keeping rational multiplication
folded during template substitution. Nonnegativity and nonzeroness use prepared
conditional lemmas. Numeral normalization has a per-prover cache of at most 256
proofs; a numeral is admitted only on its second normalization request, and all
retained proofs are released with the prover. These optimizations
are covered by
`make check-rational-calculation`, including saved-theory replay.

## Rank and universes

[Rank, cumulative hierarchy and universe linearity](Ranks.md) describes the
rank definitions, checked universe characterization (including the empty
universe), challenge/proof commands, and preparation-separated proof costs.

[Indexed universes](Universes.md) describes the recursive enumeration,
structural finite-base numeral conversion, domain/order proofs, and the
rank-based containment theorem for V.

To append the number sets to a theory with at least one universe:

```sh
make definitions/build-number-sets
./definitions/build-number-sets theory.umd number-sets.umd
./print-dump --math number-sets.umd
```

The builder adds `omega`, `integers`, and `rationals` as selections from
`univ(0)`, using the existing number predicates. This creates definitions only;
it does not load the arithmetic prover. Zero-universe and finitary-only
foundations are rejected. Both file arguments accept `-`.

## Real and complex definitions

Real numbers are encoded by Dedekind cuts while preserving existing rational
values. Complex numbers have a `cpxPair`/`realPart`/`imagPart` interface preserving
existing reals. `toReal` and `toCpx` normalize invalid inputs to zero. These
extensions require at least one universe.

All 109 real and 48 complex challenges are proved and independently checked,
including arithmetic, order and supremum for reals, and inverses, conjugation
and norm identities for complex numbers. The carrier bounds in `univ(1)`
require at least two universes; the other individual challenges require one.
See [RealComplex.md](RealComplex.md) for the constructions, commands, challenge
coverage, and proof order.
