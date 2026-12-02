# Compact encoding soundness (M4.12a)

The consumers are the four fixed implications in [MapAudit.md](MapAudit.md#native-structural-and-encoding-consumers).
Their antecedents and computational layouts are unchanged. All results here
are ordinary finitary theorems. Both structural and compact-encoding consumers
now use ordinary theorem getters; none of these four implications is admitted.

## Argument and dependencies

1. **Structural labels.** Ring rows identify a function by its length and
   values. Contract rows identify unordered edges in either orientation.
   Positive lengths establish that the raw output lists really are lists;
   silently replacing these outputs by `toList` would weaken the consumer.
2. **Incidence.** For indexed data, each listed neighbor has its stored dart
   witness, and each dart has its stored neighbor position. Two image/union
   inclusions identify the neighbor graph with the labeled dart graph. This
   uses neither dense adjacency reconstruction nor concrete searches. For
   dense data, count positivity supplies the corresponding witness in the
   face cycle; representative labels must be proved constant on that cycle.
3. **Structural assembly.** Combine the graph/ring/contract equations with
   M4.10 validity and M4.11 embeddability/contract validity. This is exactly
   `SC_CONCLUSION`, with no added hypothesis.
4. **Names.** Count-one fibers of the names list give injectivity. Its domain
   is its length, which the encoding check equates to the vertex ordinal.
5. **Encoding categories.** The inside and group rows cover each numbered
   vertex exactly once. Internal edges, cross edges and ring edges are
   distinct within their respective lists and disjoint between categories.
   Ring size exceeds two; the simple ring gives the needed distinct endpoints.
6. **Exhaustion.** Every category edge is a neighbor edge. Neighbor rows are
   duplicate-free. Count oriented positions, and use the checked degree equality
   to exclude omitted edges. The generic `natural-fiber-cardinality` theorem
   proves finiteness and cardinality of `(i,j)` with `i<n` and `j<length(i)`.
   `encoding-degree-cardinality` and `encoding-cross-degree-cardinality` already
   identify the two native sums with those cardinalities. Only after
   distinctness/disjointness is established is cardinal equality sufficient.
7. **Decode.** Transport the exhausted edge set through the names injection.
   The group and contract rows give the decoded ring and contract equations
   directly. Assemble `AD_CONCLUSION` in its original shape.

The native Boolean folds are conjunctions, not records of execution. Their
fixed quantified interpretations may be used to eliminate an arbitrary row.
No second pass over a concrete input or new per-graph proof format is needed.

## Incidence and uniqueness continuation

Seventeen further ordinary results pass fresh finitary construction and saved
reuse with both checkers in
`build/proof-dev/m412a-incidence-verify/report.json`. Their successful
continuation chain adds **385,510 generated calls, 243,689 exported steps,
3,145,437 bytes**, and **3.353 generation CPU seconds** to the previous
fourteen results. The cumulative successful development chain is therefore
1,090,387 generated calls, 695,421 exported steps and 9,013,891 bytes.
These are shared background costs, not costs per graph. Failed attempts and
fresh verification runs are not included in this continuation total.

| Consumer | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Dense ordered incidence labels | 99,582 | 62,195 | 816,331 |
| Indexed ordered incidence labels | 32,588 | 20,782 | 270,691 |
| Native count-one list injection | 8,264 | 5,849 | 75,224 |
| Neighbor row injection | 17,154 | 11,574 | 148,348 |
| Cross row injection | 17,951 | 12,328 | 158,289 |
| Dense neighbor symmetry/bounds | 19,352 | 12,348 | 159,576 |
| Indexed neighbor symmetry/bounds | 16,178 | 10,040 | 129,093 |
| Exact neighbor incidence cardinality | 35,008 | 23,183 | 295,642 |
| Internal match-fiber cardinality | 6,793 | 4,134 | 52,167 |
| Internal edge uniqueness | 11,844 | 8,035 | 101,351 |
| Cyclic index has no period two | 11,091 | 7,250 | 93,552 |
| Boundary edge uniqueness | 18,067 | 11,781 | 149,241 |
| Dense dart labels differ across an edge | 22,265 | 16,227 | 211,666 |
| Indexed dart labels differ across an edge | 10,309 | 6,914 | 89,614 |
| Dense neighbor endpoints differ | 11,820 | 3,699 | 46,241 |
| Indexed neighbor endpoints differ | 11,147 | 3,503 | 43,734 |
| Exact cross incidence cardinality | 36,097 | 23,847 | 304,677 |

The ordered-label proofs parameterize the existing graph-label derivation by
`pair` versus `upair`; they do not reconstruct sparse tables densely. Ordered
correspondence is essential: equality of unordered edge sets alone does not
prove symmetry of a neighbor table. Symmetry is obtained from the edge
involution. Loop exclusion uses the checked separation of face orbits.
The unchanged unordered consumers pass fresh/reuse regression in
`m412a-graph-regression`.

`set_fiber_membership` in the set algebra library characterizes dependent
position sets, explicitly preserving the pair-shape conjunct (no pair eta).
The neighbor and cross incidence cardinality proofs share one implementation.
Cross positions additionally cancel group heads using `encoding-group-injective`.
The new source is in `encoding-incidences.inc` and `encoding-uniqueness.inc`.
The 460-name challenge catalogue matches the regression list; the full 460-proof
suite was not run. No native certificate or admission inventory was changed.

## Current verification

`build/proof-dev/m412a-progress/report.json` checks fourteen consumer theorems
in continuation order, then fresh finitary construction and saved-result reuse
for each. All pass the kernel and independent checker. Starting from the four
M4.11 map/patch results (`m412a-preparation`), the cumulative M4.12a work so far
costs **704,877 generated calls, 451,732 exported steps, 5,868,454 bytes** and
4.73 generation CPU seconds. These are shared mathematical preparation costs,
not per-graph additions. The new work beyond the previous four consumers is:

| Consumer, in continuation order | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Group occurrence cardinality | 6,683 | 4,016 | 50,650 |
| Neighbor-position cardinality | 55,574 | 40,344 | 518,906 |
| Cross-position cardinality | 17,497 | 12,789 | 163,880 |
| Decoded vertex coverage | 56,143 | 39,777 | 515,201 |
| Decoded edge containment | 97,463 | 63,435 | 825,771 |
| Boundary-position injection | 51,367 | 34,877 | 446,385 |
| Dense contract endpoint bounds | 21,003 | 15,064 | 196,250 |
| Indexed contract endpoint bounds | 15,221 | 10,541 | 136,914 |
| Dense compact contract transport | 37,833 | 25,525 | 331,044 |
| Indexed compact contract transport | 33,793 | 22,253 | 288,585 |
| Total new work | 392,577 | 268,621 | 3,473,586 |

The generic indexed-position theorem is also independently tested by
`build/proof-dev/m412a-fibers-verify/report.json`, including fresh/reuse. Its
standalone certificate includes integer/recursion/cardinality preparation:
583,047 generated calls and 391,951 exported steps (3,899,580 bytes).

Object evaluation and lazy binder comparison now support primitive `iunion`
as they already supported `image`. This was necessary to compare row families
on genuine pair contexts without assuming pair eta. `test-fol` has two new
regressions; `check-coordinate-views` passes, including rejection of invalid
pair eta. The new generic `cardinal_subsingleton_members` recipe derives
member equality from `card(A) ⊆ 1`; group injectivity uses it to avoid arithmetic
zero/one case splits. No new admissions or native certificate changes were made.

## Completed consumer interface

**M4.12a is complete.** The two exact `encoding-soundness` implications
are ordinary finitary proofs and replace their native experimental providers.
The compact data layout, antecedents and `AD_CONCLUSION` are unchanged.

The final construction uses six semantic sets: internal, boundary and cross
edge incidences, each in both orientations. Their source index sets are finite.
The checked uniqueness lemmas prove each image map injective; name tags separate
categories, and endpoint distinctness separates the two orientations of a
single edge. The fifteen pairwise-disjointness proofs allow disjoint-union
cardinality to count the combined set. Associativity and three adjacent swaps
rearrange its six summands to the checked doubled edge count, without evaluating
any numeral. Each incidence is a neighbor incidence; the reverse orientation
uses symmetry. A proper subset of a finite set has smaller cardinality, so equal
cardinalities prove exhaustion.

`encoding-incidence-exhaustion` has an explicit semantic neighbor condition
(boundedness, symmetry and no loops) in addition to `encodingCheck`.
`encoding-neighbor-condition` and its indexed counterpart derive that condition
from the respective native structural hypothesis. `encoding-edges-equal` maps
the exhausted ordered pairs to named unordered edges. The two final soundness
builders combine it with the previously proved names, vertices, ring and
contract results. No pair eta, extra typing premise, trace predicate or second
concrete traversal is used.

Implementation: `encoding-exhaustion.inc`, `encoding-final.inc`, and
`encoding-soundness.inc`, included by `map-foundation.c`. Three ordinary semantic
definitions live in `definitions/four-color/encoding.c`: `encodingOrientedSet`,
`encodingNeighborSet`, and `encodingNeighborCondition`. They are not new native
checker operations.

### Completion verification (2026-11-27)

All six new results pass continuation, saved reuse and independent fresh
construction from the finitary axioms with both checkers. The final consumers
were rechecked after the native initialization fixes:
`build/proof-dev/m412a-provider-verify/report.json`.
The six-result report is `build/proof-dev/m412a-final-verify/report.json`.

| Consumer (fresh finitary axioms) | Generated calls | Exported steps | Bytes | Generation CPU s |
|---|---:|---:|---:|---:|
| encoding-soundness | 2,338,356 | 1,151,842 | 11,607,101 | 1.106 |
| indexed-encoding-soundness | 2,015,106 | 983,899 | 9,902,404 | 0.941 |

These fresh costs include all required library preparation. They overlap and
must not be summed. Once saved, either result reuses in 6 generated calls /
4 exported steps / 40 bytes. This is shared mathematical background, not
per-graph cost; native consumers still specialize the same fixed theorem.

The six actual graph regressions are cf001, cf002, cf004, cf006, cf110 and cf328.
For each native format, both checkers verify the generated certificates;
14 mutated encodings are rejected, while alternate list trees and reversed
contract orientation remain accepted. The inventory assertion now excludes
both `structure-soundness` and `encoding-soundness`. The compact native logs are
`m412a-provider-verify/native-dense.log` and `native-indexed.log`.
The full 466-theorem suite
was not rerun; its ordered catalogue is checked.

Fresh/native tests found two preparation-order dependencies: a row length can
be interned as `encodingCrossDegreeRow`, and a general cardinality helper may
be called under folded function predicates. Explicit proved row conversions
and local representation scopes fix these cases. `UM4CT_PROFILE=1` enables
bounded named-builder diagnostics in `structure-certificate` for future native
failures. No normalization budget was raised.

## Historical exact obligation

The category/disjointness and exhaustion argument described above was the
remaining obligation after the incidence/uniqueness continuation. It is now
closed; the measurements below describe earlier checkpoints.

## Previous verification

The final managed report is `build/proof-dev/m412a-final/report.json`.
All four consumers below pass continuation, fresh finitary construction and
saved-theorem reuse, with kernel and independent checking.

| Consumer, in continuation order | Generated | Exported | Bytes | CPU seconds |
|---|---:|---:|---:|---:|
| Dense structure soundness | 193,647 | 107,366 | 1,407,961 | 0.573 |
| Indexed structure soundness | 73,802 | 42,867 | 559,816 | 0.207 |
| Compact names injection | 23,344 | 16,850 | 217,762 | 0.197 |
| Compact ring equation | 21,507 | 16,028 | 209,332 | 0.235 |
| Total beyond M4.11 | 312,300 | 183,111 | 2,394,871 | 1.211 |

The starting state is rebuilt by `m412a-baseline`: the four complete M4.11
map/patch consumers. Preparation is shared down the table; rows are not
independent fresh costs. These are shared background proofs, not
per-configuration generation costs. Dense/indexed structural assembly itself
uses 496/630 own calls in this continuation, with the remaining work attributed
to its named prerequisites.

All 433 finitary challenges pass the full suite. The isolated native structural
library has 166 proved schemas and no experimental admissions; both checkers
accept its 2,312,190-step certificate. It includes the new indexed structural
soundness provider and the previous general computational library.

The concrete encoding regressions pass for both dense and indexed consumers on
cf001, cf002, cf004, cf006, cf110 and cf328. Each run uses both checkers, rejects
14 altered encodings, and checks alternate list trees and reversed contract
orientation. The tests also verify that `structure-soundness` is absent from
the experimental assumption inventory. They do not establish the still-admitted
`encoding-soundness` theorem.

At that checkpoint the category/exhaustion argument, decoded vertex coverage
and compact contract transport were still open. Vertex coverage and contract
transport are now proved as recorded above; category/exhaustion was subsequently closed by the completion above.
