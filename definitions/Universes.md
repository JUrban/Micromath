# Indexed universes

This development follows [rank and universe linearity](Ranks.md). It adds
ordinary definitions and kernel proofs; it adds no axioms.

`selectedUniverse(U)` says that `U = rawUniv(i)` for some `isUnivBase(i)`.
`univNext(G)` chooses a membership-minimal selected universe outside the image
of `G`, returning the empty set when there is none. `univ` applies membership
recursion to this step. `univGraph(A)` is the graph of `univ` restricted to `A`.
`univDefined(A)` means that `A` is an ordinal and `univ(A)` is selected.

Universe linearity makes membership-minimal selection the intended least
universe. The recursion definition also has values at nonordinal arguments;
the ordering and domain challenges concern ordinal indices.

## Finite base conversion

The builder reads the actual `isUnivBase` definition. For a finite base it walks
its `UBD0`/`UBD1` constructor chain back to the empty set. Those constructors
encode binary digits. The builder converts the digits directly to a canonical
numeral, named `universeCount`. It never enumerates the represented set.
The decoder supports counts larger than a machine integer.

The prover independently verifies the cardinality using two generic laws:

- `finite(A)` implies `finite(UBD0(A))` and
  `card(UBD0(A)) = 2 * card(A)`.
- `finite(A)` implies `finite(UBD1(A))` and
  `card(UBD1(A)) = 2 * card(A) + 1`.

The extra marker in `UBD1` is outside `two × A`: its first projection is `two`,
and regularity gives `two ∉ two`. Thus the proof needs no enumeration of the
marker or the product. The concrete proof first exposes the whole unevaluated binary expression,
using one constructor-law instance per digit (`999999` uses 20). It then splits
the digits into blocks matching the canonical numeral's structure. A block is
proved to act on its input as `x * radix + blockValue`; combining equal-width
blocks uses distributivity and associativity and squares the radix. Finally,
factors of one and summands of zero are removed. No successive prefix values
are calculated, and the numeral addition/multiplication evaluators are not
called. A runtime invariant checks this last property.

For example, the 20 digits of `999999` split into a 4-bit high block and a
16-bit low block; the low block splits into two 8-bit blocks, and so on.
The values of these blocks are assembled directly as canonical terms, without
calculating the running prefixes `1, 3, 7, 15, 30, ...`.

The measured `999999` conversion exports 15,397 kernel steps (200,201 bytes)
after the two constructor laws have been prepared. The previous running-prefix
normalization used 29,659 steps (387,914 bytes). The additive successor bridge
moves a small reusable cost into the `UBD1` preparation (1,116 steps instead of
645). These measurements include any additional arithmetic-helper preparation
requested by the conversion, rather than attributing all of it to bit handling.

## Commands and status

```
make definitions/build-universe-challenge prover/prove-universes
./build-axioms --universes 999999 base.umd
./definitions/build-universe-challenge universe-base-cardinality base.umd challenge.umd
./prover/prove-universes challenge.umd solution.ump --save-state theory.umd
./check-solution challenge.umd solution.ump
```

Both programs accept `--list`. Currently proved:

- `ubd0-cardinality`, `ubd1-cardinality`;
- `universe-base-cardinality` (finite base only);
- `selected-nonempty` and `selected-linearity`;
- `raw-universe-image-cardinality`;
- `selected-set-membership` and `selected-set-cardinality` (finite base only);
- `univ-recursion`, `univ-next-selected`, and `univ-selected`;
- `univ-next-specification`, `univ-next-availability`, and `univ-order`;
- `univ-injective`, `univ-graph-injective`, `univ-exhaustion`, and
  `univ-prefix-cardinality`;
- `univ-transitive`, `univ-pair`, `univ-upair`, `univ-powerset`, `univ-iunion`;
- `univ-context` (cached context propagation);
- `univ-nonempty`: `univDefined(X)` implies `univ(X) != false`.

The closure laws hold for every argument, including arguments whose result is
empty. Their common proof eliminates the selected-universe witness, transports
the corresponding raw-universe axiom across equality, and handles the empty
case. The indexed-union transport keeps its family fixed while varying the
universe; it does not unnecessarily re-evaluate that family under another
binder.

The domain challenge is also proved:

- `univ-domain`: exact domain below `universeCount` for finite bases,
  guaranteed definition on naturals for `w`, and on ordinals for `V`.

The domain proof is separate from conditional nonemptiness. Exhaustion outside a finite domain is a statement about **ordinal**
indices; nonordinal arguments are not covered by that claim.

The latest ordered saved-library run adds these exported steps:

| Theorem | Steps |
| --- | ---: |
| Next-step specification (freshness and minimality) | 2,143 |
| Next step is selected or empty | 537 |
| `univ` is selected or empty | 48 |
| Transitivity | 1,868 |
| Logical pair closure | 1,553 |
| Unordered pair closure | 1,406 |
| Powerset closure | 2,004 |
| Indexed-union closure | 3,045 |
| Context propagation | 128 |
| Nonemptiness under `univDefined` | 102 |
| Selected-universe comparability | 1,240 |
| Next-step availability iff nonempty | 273 |
| Initial segment and strict ordering | 5,292 |

The comparability corollary separately loads/proves the rank/linearity library:
that preparation adds 39,474 exported steps in this run and is not attributed
to the corollary. Counts include helpers first needed by each theorem; they
are incremental, not independent fresh-from-axioms costs.

The finite-base cardinality theorem is a prerequisite for the finite-domain
theorem, not a proof of that domain theorem by itself.

`make check-universe-index` checks structural decoding (including a 101-bit
count), independently replays each implemented theorem, checks saved-theory
reuse, and tests finite boundary counts. Closure, context, and nonemptiness proofs
are also replayed with zero, `w`, and `V` universe configurations. It writes incremental exported and
generated step counts and certificate byte sizes to
`build/universes/check/costs.json`. The first constructor proof includes the
on-demand cardinality and arithmetic library; subsequent rows reuse the saved
library and must not be read as fresh-from-axioms costs.

### Attribution of the 999999 conversion

Export provenance gives 3,025 steps in the set-to-cardinality phase and 12,318
in binary rearrangement, with 54 elsewhere. Separating first-time shared recipe
and named-lemma construction gives:

| Work | Exported steps |
| --- | ---: |
| Set-to-cardinality applications | 2,772 |
| Helpers first built there | 253 |
| Binary block rearrangement applications | 699 |
| Helpers first built there | 11,619 |
| Upfront helpers | 18 |
| Remaining setup, assembly and export | 36 |
| Total | 15,397 |

These categories attribute retained proof instructions to their construction
origin. Shared instructions are counted once. They do not claim that every
instruction of a helper is required only by the phase that first constructed it.
The phase-level counters are available with `MICROMATH_EXPORT_PROFILE=1`.

### Retaining nodes during rearrangement

Binary blocks now carry raw application theorems (`out = add left right`)
instead of constructing a new root for each equivalent expression. A shift
adds a new representation for the existing product child; its parent's
application remains unchanged. The following association template consumes
those representations as checked facts and retains the parent's output node.
Runtime assertions check both child and parent identity. The final equality to
the canonical numeral is formed only at the slice boundary.

This reduced concrete rearrangement applications from 906 to 699 exported
steps. The three raw templates added 28 retained preparation steps; total
conversion dropped from 15,578 to 15,397. No kernel rules or axioms changed.

The related SMT callers now use the same representation strategy:

- `smt/linear-normalize.c` retains a checked application proof alongside each
  sum's C-side `Node` shape. Extraction, association, exchange, shuffle,
  distribution and negation consume these proofs instead of rebuilding sum
  roots. The original kernel definition is not used to recover a rearranged
  node's current children. Polynomial results are converted to canonical-root
  equalities at the public boundary; exact cancellation still removes zero
  terms immediately.
- `smt/assumptions.c` and `smt/proving-conflicts.c` carry application proofs
  `clause = Not(guard,guard)` through complement-tree conversion. Double
  negation is eliminated at the leaves, and the ordinary equality to the
  externally constructed clause is formed at the boundary.

Fresh-foundation, independently checked raw runs reduced total kernel steps
from 57,844,236 to 55,001,296 on `wisa5`, and from 125,051,680 to 123,349,472
on `clock7`. The arithmetic/conflict-checking phases decreased by 7.86% and
1.37%, respectively. Small examples were mostly cheaper, with four cold LRA
cases spending 20–93 extra steps on helper preparation. These are instruction
counts, not wall-time claims. The full regression suite and explicit
retained-representation tests passed.

`prover/arithmetic/group-normalize.inc` remains a candidate: `group_insert`,
`group_merge`, and `group_negative` still carry exact equalities to newly built
sum roots. Their recursive interfaces could carry application representations,
converting to canonical-root equality only at their public boundary.

The existing `proof_application_instantiate_facts` and
`proof_recipe_apply_facts` APIs support the required checked facts.
SMT's final challenge step already retains the result with
`proof_rewrite_arguments`. Conditional CC equalities are a different case:
merging their nodes globally would discard their assumptions and be unsound.

### Direct ordering proof

`univ-order` proves

```text
univDefined(Y) && X ∈ Y
  => univDefined(X) && univ(X) ∈ univ(Y)
```

No additional induction is used. The next-step specification says that when a
candidate exists, the selected value is fresh in the image of the prior graph,
and every selected universe belonging to it is already in that image.
Availability is equivalent to the next value being nonempty.

For a valid later index Y and X ∈ Y, ordinal transitivity gives X ⊆ Y.
Monotonicity of image then shows that univ(Y), which is fresh at Y, is still
available at X. Hence X is valid. Selected-universe comparability leaves
three possibilities: equality is excluded by freshness at Y; reverse
membership is excluded by minimality at X and freshness at Y. The remaining
possibility is univ(X) ∈ univ(Y).

The proof uses the general functionGraph range theorem and image monotonicity.
It does not enumerate the indices, invoke cardinality, or depend on the
universe-base size. Tests replay it for zero, 999999, w, and V configurations.
The domain-size guarantees are proved below using this ordering theorem.

### Enumeration and counting bridge

Four further checked laws connect ordering to cardinality:

- `univ-injective`: valid indices with equal universe values are equal.
  Ordinal comparison reduces the proof to the two strict orders; either would
  turn equality of values into self-membership, contradicting regularity.
- `univ-graph-injective`: if every member of a set A is a valid index, then
  `univGraph(A)` is injective. This also applies to non-initial sets of indices.
  The proof uses the existing general functionGraph injectivity theorem.
- `univ-exhaustion`: if `univ(A) = false`, every selected universe belongs to
  `funImage(univGraph(A))`. No ordinal assumption is required. An omitted
  selected universe would witness availability, contradicting the empty value.
- `univ-prefix-cardinality`: if `univDefined(A)`, then
  `card(funImage(univGraph(A))) = card(A)`. Ordering makes all earlier indices
  valid; graph injectivity, its domain theorem, and the general bijection
  cardinality theorem finish the proof.

Incremental costs in the ordered test run (after the previously listed
libraries and ordering proofs):

| Challenge | Generated steps | Exported steps | Proof bytes |
| --- | ---: | ---: | ---: |
| univ-injective | 1,559 | 1,286 | 16,627 |
| univ-graph-injective | 7,658 | 5,705 | 74,503 |
| univ-exhaustion | 1,622 | 1,164 | 15,267 |
| univ-prefix-cardinality | 4,354 | 3,455 | 45,176 |

These totals include newly requested reusable helpers. In particular, the
functionGraph injectivity recipe accounts for 3,048 generated calls inside the
graph proof, and the bijection-to-cardinality recipe accounts for 3,450 inside
the prefix proof. These are inclusive generated costs, not additional exported
costs. Starting from a theory without the cardinality library also builds that
library; the ordered table already has it from finite-base conversion.

All four laws are independently replayed for 0, 999999, w, and V, including
saved-state reuse (four-step exports). `univDefined` is kept folded during
binder elimination and transported with its cached context law. The domain
proofs below connect the selected class to its base and exclude early exhaustion.

### Cardinality of the selected class

For finite configurations, `selectedUniverseSet` is defined as
`image(base, b. rawUniv(b))`. The following laws are now checked:

- `raw-universe-image-cardinality`: if every member of A satisfies
  `isUnivBase`, then `card(image(A, b. rawUniv(b))) = card(A)`.
  This theorem works for finite, w, and V configurations. The raw-universe
  injectivity axiom gives injectivity of the functionGraph; its domain and
  range laws then supply a bijection.
- `selected-set-membership`:
  `selectedUniverse(X) = (X ∈ selectedUniverseSet)`.
  This is an exact Boolean equality, proved from image membership and symmetry
  of equality under the existential quantifier.
- `selected-set-cardinality`: `card(selectedUniverseSet) = universeCount`.
  Specialize the first theorem to the base set and compose with the previously
  proved structural finite-base conversion. No numeral arithmetic is repeated.

After the preceding ordered library run, the 999999 configuration costs:

| Challenge | Generated steps | Exported steps | Proof bytes |
| --- | ---: | ---: | ---: |
| raw-universe-image-cardinality | 5,183 | 4,585 | 59,826 |
| selected-set-membership | 3,321 | 3,035 | 39,471 |
| selected-set-cardinality | 4,082 | 3,629 | 47,984 |

Keeping `isUnivBase` folded during binder evaluation and registering it as a
shared substitution constructor reduced the first proof from 8,460 to 4,585
exported steps. Its unary law is derived, not assumed. The V case retains
reduction of the predicate to true. The general image theorem is checked for
0, 999999, w, and V; the finite set laws are additionally checked for 0, 1,
and 2, including reuse from saved states.

The base and selected-class counts supply the finite domain proof below.

## Completed domain proofs

`univ-domain` now proves all three configurations:

- finite N: `univDefined(X) = (X ∈ universeCount)`;
- w: `natural(X) -> univDefined(X)`;
- V: `ordinal(X) -> univDefined(X)`.

For finite N, strong natural induction proves that every n ∈ N is valid.
If stage n exhausted, every selected universe would be in the earlier image.
That image has cardinality n, so finite cardinal monotonicity would give
N ⊆ n, contradicting n ∈ N. If N itself were valid, the enumeration graph
on successor(N) would inject into the selected set of cardinality N, yielding
successor(N) ⊆ N, again a contradiction. Ordinal comparison and downward
closure then exclude every other index outside N.

For w, the new rank-library theorem `universe-naturals` shows that any
nonempty raw universe contains all naturals. Its proof uses weak natural
induction: obtain zero by powerset closure and transitivity; successor closure
was already available from unordered pairs and indexed union. Consequently
all natural indices satisfy isUnivBase. At stage n, the raw-universe image of
successor(n) is a selected collection of cardinality successor(n). Strong
induction and the same exhaustion bound exclude exhaustion at n.

For V, no induction or cardinality argument is needed. If the enumeration
exhausted, its range would contain every raw-universe value. Map that range
through a choice inverse of rawUniv. Injectivity ensures that the resulting
set contains every object, including itself, contradicting regularity.

Zero has a direct proof: the empty base makes selectedUniverse constantly
false. It does not load the enumeration or cardinality libraries.

### Reusable additions and final costs

The graph-cardinality theorem now applies to **any set of valid indices**.
The prefix-cardinality theorem specializes it using downward closure. The
new `univ-exhaustion-bound` states that exhaustion at natural n, with all
previous indices valid, bounds the cardinality of any selected collection by n.

General finitary additions in the cardinal library are `finite-subset` and
`finite-subset-cardinality`. A nonempty subset of a finite set is expressed as
an image by a retraction onto that subset. Cardinal monotonicity follows by
splitting the finite set into the subset and its disjoint complement, using
cardinality addition and the natural-addition interval theorem. These proofs
introduce no additional induction.

Incremental exported steps in the ordered saved-library run:

| Reusable preparation | Steps |
| --- | ---: |
| Subsets of finite sets are finite | 13,337 |
| Finite inclusion implies cardinal inclusion | 11,991 |
| Enumeration graph cardinality | 3,057 |
| Prefix cardinality specialization | 438 |
| Natural exhaustion bound | 1,641 |
| Nonempty raw universes contain all naturals | 13,431 |

These preparation rows include first-use helpers and must not be summed to
predict a dependency-pruned export from axioms.

| Final domain argument | Generated steps | Exported steps | Bytes |
| --- | ---: | ---: | ---: |
| 999999 | 9,424 | 7,296 | 95,438 |
| w | 6,407 | 4,569 | 59,491 |
| V | 2,045 | 1,518 | 19,450 |

Entire exports built from bare axioms, including all required library work,
contain 551,566 steps for 999999, 449,328 for w, and 107,877 for V. Zero needs
only 1,715 steps from axioms (479 after the ordered library preparation).
Finite conversion still rearranges the binary construction structurally;
no running-prefix numeral evaluation was added. Closed numeral metadata is
retained to avoid expanding the count alias during later substitutions.

`make check-universe-index` checks the domain proofs for 0, 1, 2, 999999, w,
V, and a 101-bit finite count. It tests bare-axiom builds for 0, 999999, w, V
as well as saved-state reuse. All certificates are independently replayed;
reusing a completed theorem exports four steps. Cardinal and rank suites also
check the new general library theorems.

Image insertion and image composition now keep general binder schemas in the
lemma store, independently of the bounded recipe cache. This prevents cold
builds from re-deriving these laws on intentionally folded recursion or
arithmetic bodies after that cache fills. No kernel changes or axioms were
required, and Mathematics.md is unchanged.

## Every set is covered in V

The V-only challenge `univ-rank-cover` proves

```text
X ∈ univ(ordSucc(rank(X)))
```

The reusable `univ-ordinal-subset` lemma establishes
`ordinal(A) -> subset(A, univ(A))` by membership induction. For b ∈ A,
ordering gives univ(b) ∈ univ(A), while the induction hypothesis gives
b ⊆ univ(b). Powerset closure and transitivity therefore put b in univ(A).
Applying this to rank(X), and then using the next indexed universe, puts
rank(X) in univ(ordSucc(rank(X))).

The general rank theorem `universe-rank-membership` proves the Boolean
identity `in(X,rawUniv(Y)) = in(rank(X),rawUniv(Y))`, including empty raw
universes. It follows from the hierarchy characterization and ordinal-part
membership. Transport across a selected-universe witness finishes the claim.

Additional exported steps after the ordered universe library:

| Law | Steps | Bytes |
| --- | ---: | ---: |
| Raw-universe rank-membership equivalence | 721 | 9,349 |
| Ordinal subset of its indexed universe | 1,996 | 25,993 |
| Rank-successor containment | 1,192 | 15,059 |

The complete rank-cover export from bare V axioms contains 176,127 steps.
The builder rejects these two indexed-universe challenges for non-V
configurations. The general raw rank-membership lemma needs no such restriction.

```sh
./build-axioms --universes V universe-axioms.umd
./definitions/build-universe-challenge univ-rank-cover universe-axioms.umd challenge.umd
./prover/prove-universes challenge.umd solution.ump
./check-solution challenge.umd solution.ump
```

## Number sets in the first universe

`definitions/number-sets.h` provides `require_natural_set`,
`require_integer_set`, and `require_rational_set`. Their definitions are:

```text
omega     = select (univ 0) (b0. natural b0)
integers  = select (univ 0) (b0. integer b0)
rationals = select (univ 0) (b0. rational b0)
```

The predicates and their encodings are reused from the existing library.
These additions define sets; they do not yet add membership-characterization
proofs for the three sets.

`definition_universe_zero` checks the foundation before constructing the
concrete application univ(0). A finite count must be positive; w and V also
provide a first universe. Each number-set getter calls this check before
looking up its recipe, so reusing a loaded definition does not bypass it.
This is a definition-construction precondition, not a new mathematical axiom.
The general total function `univ` remains usable at arbitrary arguments,
including in the zero-universe domain theorem.

`definitions/build-number-sets THEORY.umd OUTPUT.umd` appends all three
sets, accepting either file as standard input/output with `-`. It links only
the kernel, dump metadata, and definition code. It fails before opening the
output when the input has no guaranteed universe. The universe tests cover
positive finite, w, V, repeated loading, zero-universe rejection, and missing
universe foundations. Mathematics.md remains author-maintained.

## First-universe availability without cardinal arithmetic

`univ-zero-nonempty` proves `univ(0) != 0` for positive finite counts, `w`, and
`V`. Challenge construction rejects a zero-universe configuration.

The finite proof finds a base member structurally: an odd `UBD1` constructor
supplies its singleton marker immediately, and an even `UBD0` constructor
pairs zero with a member of its argument. It does not evaluate the represented
cardinality. Zero itself witnesses base membership for `w` and `V`.

The selected raw universe from that witness is unused by the empty enumeration
prefix. The next-universe specification therefore makes `univ(0)` selected and
nonempty. After the shared recursion and minimum machinery is loaded, this
adds 5,108 exported steps in the ordered real-library run with one universe.
The theorem supports the complete number-set characterizations documented in
[RealComplex.md](RealComplex.md).
