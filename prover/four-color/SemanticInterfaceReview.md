# Semantic interfaces after M2

Review date: 2026-11-26. The audit below is retained as the rationale.
The three interface changes are now implemented and tested on bounded fixtures;
this is **not** a completion of M3 or M7 mathematical soundness. Their remaining
fixed mathematical rules are still experimental assumptions. No full server
certificate was regenerated.

## Implemented redesign and measured gate

1. **Matching coverage:** `colorSemanticMoveCover(ticks,moves)` is exactly
   `matchingCover(length(ticks),colorMoveSelections(moves))`. The polynomial
   compiler closes its actual kernel equality universally, then uses one fixed
   input-independent reflection law. The result is cached by the exact shared
   cover node. Sufficient-flip rules consume this semantic predicate directly;
   the chosen counterexample-matching parameter and its compiler machinery
   have been removed. No per-matching or per-coloring interpretation pass.
   `colorMaskSelection` uses the mask entry as a selection predicate (hence
   rounded at the semantic boundary), not equality with true. The distinction
   matters for arbitrary Boolean weights in the polynomial reflection law.
2. **Predecessors:** the move condition now uses a mathematical mask action:
   index the normalized word, compute active-port rank, XOR the selected
   letters, then apply the palette. It does not interpret program states.
   Invalid letters are preserved, matching the evaluator's copy instruction;
   malformed lists become empty, and a short mask stops flipping. The compiler
   still uses the same shared finite-state programs and native predecessor
   equations. Their soundness now factors through one action-characterization
   lemma per direction/palette, rather than giving the predicate its meaning
   through the program. The raw AND fold remains unrounded. Its quantified
   counterpart shares the one-move condition; the required general law is
   `roundBool(fold) = all`, not unrounded equality for arbitrary goodness G.
3. **Presentations:** each node produces a guarded semantic claim using actual
   child/citation theorem handles. `presentationObligation` is a mathematical
   claim about hub, base, box and hypotheses, independent of instruction indices;
   `presentationProvedClaim` is its table-access view, retaining the source
   safety premises. The new fixed step and root rules replace whole-table
   induction. Geometric row conditions and scope-discharge conditions remain
   checked. Numerical backward-reference tests are host scheduling/rejection
   checks; they provide no proof evidence. The final root endpoint is unchanged.
   Local claim slots are released after the root is proved. Bound semantics and
   presentation semantics are separately enabled; neither implies the other.

The default native presentation path is direct. `UM4CT_PRESENTATION_TABLE=1`
is an explicit comparison control for both standalone and integrated runs;
`--legacy` retains the interpreter test path.

Same wheel, same flags (`diagram-replay.py --families --wheel`):

| | Generated calls | Exported steps | Certificate bytes |
|---|---:|---:|---:|
| Before | 1,803,056 | 1,025,000 | 10,363,838 |
| After | 1,804,133 | 1,025,756 | 10,371,260 |

The 756-step increase (0.074%) buys the semantic coverage boundary. Changing
predecessor interpretation adds no per-boundary conversion. Core assumptions
are now **153** (one new global polynomial reflection law), sparse prefix **163**.
The full combined inventory has not been regenerated.
Wheel slots: 239,215 → 239,376; measured peak RSS: 185.5 → 189.4 MiB.
CPU samples: 0.850 → 1.258 seconds. The after run overlapped other bounded
verification jobs; these are recorded timings, not a controlled speed comparison.

Presentation comparison uses the same current definitions and native backend,
with the table control versus direct semantic claims; fixed preparation is
included. Each fixture contains two copies to test reuse:

| Fixture | Table export | Direct export | Saved steps |
|---|---:|---:|---:|
| low-first split | 1,148,797 | 1,140,145 | 8,652 |
| match | 1,156,480 | 1,143,271 | 13,209 |
| scoped reuse | 1,163,914 | 1,155,246 | 8,668 |
| closed reuse | 1,159,447 | 1,150,797 | 8,650 |
| long fixture | 1,188,071 | 1,165,655 | 22,416 |

The integrated degree-5 run includes actual exclusions of cf001/cf002/cf005:
table composition takes 4,341,613 generated / 2,587,996 exported steps and
35,231,037 bytes; direct composition takes 4,336,377 / 2,578,112 and
35,097,516 bytes. Its admission inventory is 186 (table control: 185).
Both checkers accept it; omitting a needed configuration exclusion is rejected.

Raw streaming on the small reuse fixture grows by 1,778 steps (0.09%): the new
shared native-rule preparation is not all live in the final pruned proof.
This is an explicit abstraction tradeoff, not a claimed improvement in every
mode. A tiny intermediate template-sharing control also no longer improves
windowed export over its predecessor; the actual default still beats both
controls in generated calls, exported steps and bytes.

Verification: extension fixtures and cross-graph sharing; fresh/loaded prefix
byte identity; ordinary empty-predecessor fresh/continuation/reuse; scoped
presentation tests with native, semantic-bound and legacy backends; 183 typed
split cases; initial-root and malformed-root tests. Certificates were checked
by both checkers. Scoped tests reject 32 corruptions plus two warmed-cache
corrupt batches. Compact measurements are in
`build/four-color/semantic-redesign-summary.json`; ordinary proof report:
`build/proof-dev/semantic-redesign-predecessors/report.json`.

Remaining mathematical work: prove polynomial reflection, rounded fold
interpretation, mask-action/program characterization, the resulting sufficient
rules, and the local presentation inference rules. The weighted polynomial
fold is deliberately retained after the user's clarification: induction on
finite data is appropriate; replaying a reified proof table is unnecessary.

## Decision

Prefer a theorem about the mathematical object at every proof-composition
boundary. A host proof DAG normally needs no object-language validity predicate:
its edges can be actual kernel theorem dependencies. Keep compact evaluators
where their algebra, term sharing or partial evaluation makes certificates
smaller, but make their semantic characterization a reusable interface rather
than requiring a second mathematical proof of an entire proof program.

This does not mean eliminating induction on mathematical data. Proving a list
fold's constructor equation, decomposing a noncrossing matching, or proving
finite-sum aggregation can genuinely require induction. The avoidable induction
is over a reified sequence of proof instructions when the generator could
instead apply the corresponding inference lemmas directly.

## Original audit scope and debt (before redesign)

The checked wheel inventory has 152 remaining core assumptions. The declarations
in `experiment/sufficient-flips.cpp` partition them exactly as follows:

| Family | Equations | Assessment |
|---|---:|---|
| Mask/list/port access and matching coverage | 23 | Mostly ordinary data laws; matching interpretation needs review |
| Parameterized count recurrences | 48 | Already semantic; retain |
| Mask-to-flip-program constructors | 54 | Useful compiled representation; keep sharing, simplify its consumer |
| Predecessor goodness folds | 24 | Candidate for direct quantified semantic definition |
| Direction-specific sufficient-flip rules | 3 | Should consume semantic coverage and predecessor goodness |

The projected remaining full inventory is 360, hence 208 outside this core,
including structural, occurrence, bound, presentation and final-assembly laws.
That is accounting from the historical full inventory, not a fresh audit of all
360 server equations. The source review below follows the active implementations;
it does not treat every legacy validator still in the source as active debt.

## 1. M3: remove unnecessary matching enumeration machinery

Sources: [matching definitions](../../definitions/four-color/matching-code.c),
[semantic matching/flip definitions](../../definitions/four-color/words.c),
[Boolean cover definitions](../../definitions/four-color/covers.cpp),
[sufficient-flip compiler](experiment/sufficient-flips.cpp).

`colorMatchingFactor` is currently a natural-recursion OR over a
`choiceEnumeration` of the finite set of noncrossing matchings. Each term is a
product of chord weights and mask-compatibility weights. `colorMatchingPartners`
then defines a *different*, first-partner recursive calculation. The admitted
first-port law identifies the two. `colorMoveCoverage` adds a fold over moves.

This creates obligations about choice enumeration, cardinality, finite OR
independence and equality of two enumerations before reaching the useful fact:
**every noncrossing matching admits a move in the selected cover**.
The host compiler's actual factor recursion already splits at the first chord;
it does not execute that choice enumeration.

Recommended endpoint: the existing `matchingCover(n, selections)`, or a named
relation with exactly that meaning. Continue producing the efficient shared
Boolean polynomial cover theorem, then attach semantic coverage once per
(port count, canonical move set), shared across graphs. The three sufficient
rules should consume this fact directly.

A promising proof route is to fix an arbitrary noncrossing matching M and
instantiate the chord variables with `eq(M(i),j)`:

- the unrestricted polynomial is true (decompose M at its first chord);
- an accepted mask polynomial gives a selection invariant under M;
- the proved polynomial cover forces one such mask.

Thus the polynomial theorem proves semantic coverage without selecting a
counterexample family/matching or enumerating all matching objects by choice.
Make the recursive auxiliary predicate mathematical (compatible matchings on
an interval/carrier), and derive its first-chord rules. Existing carrier and
restriction lemmas are the starting point; interval relabeling remains real
mathematics and cannot be wished away.

**Keep the Boolean polynomial backend.** Replacing it by explicit quantified
case proofs per Catalan matching would sacrifice its sharing. The existing
polynomials also accept arbitrary Boolean weights. An existential is rounded,
so it is not an unconditional replacement for such a weighted OR. The proposed
interpretation specializes weights to rounded equality facts; retain the raw
weighted operation if a live consumer still needs its general equations.

Acceptance gate: same cover identities and sharing keys; semantic conversion
once per shared cover, not per boundary or matching; native sufficient-rule
applications no larger after preparation. Measure the fixed preparation and
cover application separately. There is no measured saving claim yet.

## 2. M3: make predecessor goodness semantic, keep compiled flips

Sources: `define_color_move_predecessors` in matching-code.c,
[mask programs and counters](../../definitions/four-color/masks.c),
[program evaluator](../../definitions/four-color/flips.c).

The predecessor definition currently recurses through the move list and uses
six equality tests against palette *programs* to decide which compiled run's
goodness to use. The mathematical consumer wants:

```
every listed move has a valid mask and
G(model, paletteAction(traceFlip(trace, direction, maskSelection)))
```

Define a named semantic move/result and predecessor predicate with that meaning.
An empty, singleton and concatenation law should assemble it directly. Keep
validity, active-port ranks, normalization and palette conditions explicit in
the reusable lemmas. A mask's indices are active-port ranks, not trace indices.
Totalization of malformed words and short masks must match the actual consumer.

The finite-state program representation earns its place: it shares suffixes,
block recipes and color permutations across many boundaries. Do not replace
that computation with repeated set/cardinality evaluation of `traceFlip`.
Prove its characterization once for a direction/palette and binary mask;
prepare the existing native predecessor rules from that theorem. No per-boundary
round trip through semantic and operational terms is needed. Prefer a direct
semantic recurrence when it can have the same application endpoints and cost.

There is a roundedness caveat here too: the current factory accepts an arbitrary
G. `allImpl` is not equal to a raw Boolean AND fold for arbitrary unrounded G.
The active compiler supplies semantic goodness; specialize to that rounded
predicate or state the required property. Do not assert an invalid generic
replacement merely to preserve the old factory signature.

The count family needs **no redesign**: `colorCountedTrace` already means valid
nonzero colors, specified length, active-port cardinality and XOR. Its 48 scan
rules are evaluation lemmas for this semantic statement. This is the model to
follow, not another interpreter that needs removing.

## 3. M7: compose presentation claims directly

Sources: [scoped definitions](../../definitions/four-color/presentation-scope.c),
[root definitions](../../definitions/four-color/presentation-root.c),
[generator](experiment/presentation-proof.h).

This is the clearest remaining proof-program layer. The generator checks
`PS_CHECK` / `PS_NODE_ALL`: kind tags, earlier-node indices, label-index ranges,
branch contexts, transformed boxes and referenced results. It then applies the
admitted `scoped-presentation-induction` from `PS_PREMISE` to `PS_CONCLUSION`.

The intended semantics already exists:

- `presentationSuccessful(box,hub)` excludes fitting positive-charge hubs;
- `presentationForced((base,box),hub)` says base fit implies box fit;
- `presentationScopedClaim` keeps the label hypotheses and forced-base premise.

Extract the claim as a function of **hub, base, box and actual hypotheses**,
independent of a proof-node table. Generate that theorem for each host DAG node.
Prepared inference rules handle hubcaps, configuration matches, ordinary/typed
splits, consequence, rotation, reflection and reuse. A citation must retrieve an
actual theorem with the exact claim and guard. The kernel then enforces proof
dependencies; there is no need to prove that each citation's numerical index is
earlier or to run a second induction over the table.

Preserve the current branch contexts: the second branch may assume the first
branch's exclusion, and a closed citation differs from a local hypothesis.
Do not flatten all labels repeatedly. Use a folded shared hypothesis predicate
with prepared weakening/discharge laws. The typed fan split and map symmetry
laws are substantive mathematics; direct composition does not remove them.

Keep the final root's real geometric obligation: its initial part covers the
valid hubs of the chosen degree. `PR_CHECK` contains such coverage data, not
just proof-order bookkeeping. Replace the proof-program bridge, not that fact.
The root's eventual conclusion can stay unchanged.

This is worth designing **before proving presentation induction**. Benchmark a
small scoped fixture exercising local and closed citations, typed splitting,
rotation and reflection. Compare shared steps/bytes and theorem retention before
scaling. Removing administrative checks suggests savings, but generic guard
transport could erase them if implemented carelessly.

## 4. Already direct: local discharging bounds

[semantic-bound.c](../../definitions/four-color/semantic-bound.c) defines
`localChargeBound`, `localCountUpper/Lower`, state refinement and box coverage
by their meaning over allowed degree observations. The generator already
combines actual child bound theorems, not search-program validity. The signed
integrated profile enables it through `bound-options.py`; the legacy validator
remaining in the source is not evidence of a problem on that path.

Retain it. The outer presentation still validates proof instructions; the
inner local-bound proof does not. Transport from observation-vector counts to
actual map charge, and weighted hubcap aggregation, are genuine mathematical
links. They should remain shared mathematical lemmas.

## 5. Retain structural witnesses and genuine mathematical bridges

[structure.c](../../definitions/four-color/structure.c) and
[encoding.c](../../definitions/four-color/encoding.c) validate concrete dart
permutations, orbit witnesses, incidence, spanning/rank witnesses, contraction
and the correspondence to the compact coloring graph. Their conclusions are
finite-map/patch properties and graph/ring/contraction equalities.

These are descriptions of mathematical data, not just a list of proof steps.
A generic witness-soundness theorem is appropriate. Parent/rank witnesses really
establish connectivity; orbit witnesses really establish permutation orbits.
Do not discard their hypotheses or identify independently defined graphs by
host assertion. The compact bit-descriptor graph is useful to color/SAT proof
size, so a single structural encoding theorem is justified.

Prefer semantic subclaims for permutation, orbit partition, embedding and
contraction, assembled from existing checked table facts. Avoid introducing a
second decoded graph or replaying the table checks. Merely renaming `Check` to
`Valid` would not eliminate the needed mathematics.

Likewise retain:

- minimality, exterior Kempe closure and contraction/gluing (M5–M6);
- count-to-charge, Euler cancellation and positive-charge existence (M7–M8);
- drawing-to-combinatorial-map/coloring transport (M9).

These relate genuinely different mathematical objects. They cannot be removed
by a better certificate vocabulary. In particular, a direct semantic Kempe
rule must still use exterior closure with the correct quantifier order.

## Work order and migration discipline

1. Before M3 proof work, design semantic coverage and move/predecessor contracts.
   Retain the existing cover algebra and flip-program sharing. Try one small
   complete seed/Kempe/SAT fixture, then an already prepared shared-cover fixture.
2. Prove M3 against those contracts. Keep unavoidable matching decomposition
   and flip characterization; avoid choice-enumeration and proof-DAG inductions
   that the consumer does not need.
3. Before M7 proofs, replace outer presentation validation by semantic claim
   composition, using the current local-bound generator as the precedent.
4. Leave structural formats, table layouts, SAT filters, and the public 4CT
   statement alone unless a measured bottleneck justifies a separate change.

For each change, compare the same prepared inputs and separate shared library,
per-shape preparation, and recurring per-boundary/per-node calls. Count exports
as well as generation. Reuse actual theorem objects and bound caches. Test
empty/malformed inputs, roundedness, short masks, local/closed assumptions and
fresh/saved-state construction. Definition changes need new metadata identities
or an explicit incompatible-prefix migration; old checked checkpoints cannot
silently acquire new semantics.
