# Hubcap assembly

Current default: [native component replay](NativeConsumers.md#native-component-assembly).
`--legacy` selects the historical evaluator used by the measurements below.
The checked semantic contracts are unchanged; current cost comparisons are in
[NativeConsumers.md](NativeConsumers.md).

Implemented and independently checked: the first reference hubcap assembled
from its five local count bounds, retaining configuration exclusions. This remains
an isolated fixed-schema experiment, not a proof of unavoidability.

## Argument and exact interfaces

Input `A=(H,(part,bounds))`, with `H=(hub,rows)` as in U1 and one guarded-bound
certificate per row. A finite alignment check requires the same hub and part,
exactly the same ordered sites (including multiplicity), and the same positive
and negative bound magnitudes. Both the row count and all data are checked.

1. Apply the existing `guardedBoundCheck -> guardedBoundIntermediate ->
   guardedMapConclusion` schemas to each supplied bound, by kernel rules.
2. Evaluate `hubcapCheck H`, and apply the existing U1 weighted-cover schema.
3. Evaluate alignment and combine those actual proved conclusions. This is
   the assembly premise; no whole assembly computation is assumed.
4. A fixed generic **count-to-score** schema derives the hubcap's signed-score
   premises at every minimal-counterexample map/anchor satisfying the part.
   All matched source exclusions remain outside the map quantifier. Incoming
   transfer is only upper-bounded by target counts; outgoing transfer equals
   source counts. The two-step face offset agrees with local rule alignment.
5. A separate fixed generic **score aggregation** schema applies the obtained
   U1 universal score theorem and identifies its charge with the map charge.
   It yields nonpositive charge, under the same map/part/exclusion guard.

Steps 4 and 5 are global mathematical obligations, admitted for now, as are
those already used in steps 1 and 2. Nothing may specialize an admission to
this hubcap, these configurations, or any computed result.

## Map score definitions

For a dart x of G, outgoing transfer counts the symmetrized base-rule multiset
with exact map fit at `face^-2(x)`. Incoming transfer is outgoing transfer at
`edge(x)`. Their integer difference is the signed dart score. The score list
walks `face` from the anchor for the face's cardinality. Charge is
`60 - 10*degree + sum(scores)`, using U1's existing integer charge operation.
All definitions are finitary and use the existing totalized map, function,
list and number interfaces. No injectivity or pair eta is assumed.

## Verification gates

- Independent replay of all five bounds and the combined conclusion.
- Reject missing/duplicated/misaligned rows, wrong part, hub, sites, signs or
  weights; reject omitted/mutated local certificates and source exclusions.
- Retain the original local-bound, guarded-bound and hubcap regression suites.
- Measure shared generation, exported steps/bytes, memory and theorem slots.
  Stream raw steps for the complete run if optimized retention exceeds 1.5 GiB;
  delete large artifacts immediately after both checkers finish.

## Checked result and implementation

`definitions/four-color/discharge-score.c` defines the actual map scores.
`hubcap-assembly.c` defines alignment, the component-fact premise, the score
stage and final conclusion. The final statement is:

```
all supplied configuration exclusions ->
  forall (G,anchor):
    minimalMapCounterexample(G) && anchor in darts(G) &&
    faceArity(G,anchor) = H.hub && dischargeMapFit(part,(G,anchor))
    -> mapDischargeCharge(G,anchor) <= 0.
```

`hubcap-assembly-certificate` applies the existing two local-bound schemas to
each of the five certificates and the existing U1 schema to H. Their resulting
kernel equations enter the evaluator's cache, with their endpoints checked.
The conjunction/fold over these facts is then proved by ordinary evaluation.
There is no new admission saying that the component conclusions hold.

The shared evaluator's optional `GroundCheckRule` list declares all component
schemas before reading input. `ground_check_derive` checks the premise, applies
the schema by kernel rules and retains the resulting equation. Constructor
inspection only selects inputs; it cannot add a fact. A normalized operation
first reuses any already proved cached equation, including one obtained by
such a derivation, before deciding whether to unfold its definition.

There are **172 fixed schemas**: 167 evaluation/fold equations and five
mathematical implications. Three implications are the existing local induction,
local map transport and U1 aggregation; two are the new generic count-to-score
and final score composition interfaces. No concrete graph, part, bound, match
or presentation branch is admitted. These remain mathematical proof obligations.

## Measurements

Report: `build/four-color/hubcap-first-assembly-v1/summary.json`.
One shared recording covers all five premises (305 DAG nodes, 31 matches,
14 distinct oriented sources), their alignment and actual-charge conclusion.

| Cost | Kernel calls |
|---|---:|
| Five local computations and induction applications | 34,934,791 |
| Weighted-cover computation and U1 application | 20,552 |
| Five local map-transport applications | 155 |
| Alignment and component dispatch | 12,067 |
| Final premise/composition | 324 |
| Input constants | 24,022 |
| Boolean preparation | 1,269 |
| Final output construction | 11 |
| **Total generated** | **34,993,191** |

`components.tsv` records the first three rows. `component_calls` includes the
first four rows and is a **subset of** `evaluation_calls`, not an additional
cost. `costs.tsv` gives operation-level evaluation costs, not exported ownership.
The application counts exclude proving the admitted mathematics.

Raw export: **34,993,197 steps /515,405,002 bytes** (six wrapper calls are
outside the reported generation interval). Generation/export: 6.78 s;
peak RSS 995,808 KiB; 6,713,670 slots. Each checker takes about 1.49 s.
The 1.5 GiB address-space and 1 GiB output-file limits are unchanged; temporary
proof and dump files are deleted on success or failure. This is a single-hubcap
measurement, not a full-presentation size forecast.

The offline regression uses a smaller fully checked forbidden part, with a
shared reflected cf111 match across four rows. It checks both export modes,
simultaneous row/bound permutation and whole-input reuse; 15 malformed cases
are rejected. Alignment is checked before expensive component construction.
The actual first reference hubcap is additionally checked by the bounded driver.

```
make -j2 check-four-color-hubcap-assembly
python3 prover/four-color/experiment/hubcap-assembly-replay.py \
  --output build/four-color/NEW-FIRST-HUBCAP
```

The existing local-bound, guarded-bound, hubcap, quiz-match, parts, discharge
and structural/coloring-assembly suites also pass. Logs:
`build/four-color/hubcap-assembly-regressions.log`.

The component API avoided unfolding interpreted universal conclusions into
ground evaluation. Bounded operator diagnostics located an enum-namespace
mistake in the new alignment code; the fix uses the structural indexing getter
directly. The remaining algorithmic work is U5 presentation coverage and U6,
not another proof of this first terminal hubcap. The
[presentation-subtree consumer](PresentationCertificates.md) now combines the
first three hubcaps with checked complementary splits. Configurations' exclusions and
the global geometric/arithmetic schemas still require mathematical proofs.
