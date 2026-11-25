# Remaining certificate costs: shared-session audit

Measured 2026-11-25, after the two optimizations in
[ExportCostAudit.md](ExportCostAudit.md). This is a study of the existing
experimental certificate, with its fixed admitted mathematical interfaces.
It is not an ordinary-theory proof or a new full-catalog size estimate.

## Controls and accounting

Two batches use existing inputs: cf017 → cf023 and cf017 → cf182. In each,
cf017 prepares the initial library; the second graph measures work after
that preparation. Both second graphs have boundary width 13, but different
workloads (11,159 versus 21,253 retained boundary states). Further library
shapes can still be prepared on the second graph. These are not marginal costs
with every possible template already prepared, nor representative averages
over all 633 graphs.

The new `PREFIX.phases.json` partitions generated calls exactly. The older
subtractive `seed_steps` subtotal also captured some earlier setup and should
not be used as an exclusive initial-coloring cost. Nested preparation belongs
to the phase that requests it. Template counters below are nested breakdowns,
not additional costs to add to the phase totals.

| Generated calls, second graph | cf023 | cf182 |
|---|---:|---:|
| Structure, candidate clauses, occurrence | 344,001 | 336,331 |
| Count/flip library | 105,320 | 128,070 |
| Sufficient-flip rules and matching covers | 1,289,969 | 1,570,667 |
| Initial witnesses and native scan preparation | 333,542 | 276,587 |
| Concrete Kempe derivations | 239,148 | 521,402 |
| Conversion, SAT replay, final assembly | 406,257 | 1,371,974 |
| **Total** | **2,718,237** | **4,205,031** |

Actual SAT replay within the last row is 177,819 / 791,502 calls. It is not
the dominant cost on cf023, but is substantial on cf182. Native observation
evaluation is another 40,091 / 268,798 calls. Do not describe the entire last
row as SAT unit propagation.

## 1. Matching-cover and predecessor composition: largest redesign target

The cover argument proves that the chosen recoloring alternatives cover every
permitted exterior matching. It computes a canonical Boolean union of matching
cases, then uses this equality in the sufficient-flips rule. The implementation
already normalizes incrementally and memoizes unions; it does **not** repeatedly
normalize every full cover from scratch.

| Nested generated work | cf023 | cf182 |
|---|---:|---:|
| Coverage recurrence interpretation (`polynomial_steps`) | 245,169 | 333,337 |
| Boolean cover library/normalization (`cover_steps`) | 187,159 | 334,482 |
| Closing the coverage equation (`coverage_steps`) | 37,939 | 72,577 |
| **Coverage subtotal** | **470,267** | **740,396** |
| Predecessor concatenation applications, elsewhere in rule construction | 106,034 | 195,642 |

The high-level operations explain the cost better than kernel opcode totals:

* Coverage concatenation: 4,161 / 7,802 applications, costing 174,107 / 307,170
  calls, about **40 per application**. These costs are inside the coverage
  subtotal.
* Predecessor concatenation: 4,801 / 8,892 applications, about **22 calls each**.
* The final generic sufficient-flips schema: 1,866 / 3,538 applications,
  98,683 / 185,807 calls, about **53 each**. These are reusable rule builds,
  not individual boundary recolorings.

The source of overhead is assembling arguments and interpreting the generic
template around already-computed child results. `SufficientFlips::eval`
instantiates the coverage recurrence; `CoverProofs::canonical_application`
then connects its output to a canonical union. `CoverProofs::unite` has its
own native union proofs and shape-specific exchange templates.

Recommended change: prepare a direct composition interface for each matching
width, taking the two existing child-coverage facts and the checked union fact
as inputs. Produce the canonical parent application directly. Do the analogous
thing for the predecessor conjunction. Reuse width/direction-specific recipes
across graphs. Closed-prefix specialization and cached projections already
exist; merely adding those again would not address this cost.

The semantic contracts remain:

```
child result = coverage(width, child moves, matching)
parent result = union(left result, right result)
parent result = coverage(width, concatenated moves, matching)
```

The third fact must follow from the first two and the generic recurrence;
host-side set equality cannot replace it. The same principle applies to
concatenating predecessor-goodness conjunctions. Count preparation, pair
packing, canonical-union work and applications together. There is no measured
replacement cost yet, and not all of the 740k subtotal is removable overhead.

## 2. Graph goodness compilation: another substantial target

Compiling the semantic graph/seed model into the folded goodness predicate
costs **532,710 / 330,861** calls. This happens once per graph, not once per
boundary. Model applications afterward are cheap. It is nested in the
sufficient-rules phase, so do not add it to that phase again.

On cf023 its largest exclusive operation groups are:

| Operation | Calls |
|---|---:|
| Compatibility | 197,766 |
| Neighbor colors | 86,050 |
| Interior edge checks | 72,072 |
| Boolean operations | 50,562 |
| Color extraction | 38,896 |
| Interior-check tree | 30,289 |

Fixed graph rows are already compiled before application. The next opportunity
is sharing the **semantic compilation results with witness validation and
native scan construction**, rather than independently constructing their
closely related Boolean views.

In particular, edge evaluation currently preserves the closed Boolean
proper-coloring expression (the `raw` branch in `ExtensionInterface::eval`).
Later, initial-witness validation evaluates that expression to true. A compiled
witness interface could carry the checked truth fact and compatibility scan
alongside its semantic equation. This must preserve the bridge to the original
model and reject invalid witnesses. Simply erasing the checks or changing
`goodExpected` by host computation would not be a proof.

This is a more substantial redesign than a larger cache. The previous cache
size experiments did not justify increasing the cache further.

## 3. Closed Boolean witness checks: clearest unnecessary repeated work

`truth_of_check` calls `bool_evaluate` for each used interior witness. Each call
prepares the six Boolean truth-table theorems again; the evaluator traverses
the expression as a tree without remembering shared subtree results.

Host-only instrumentation counts the argument DAG without supplying any proof:

| Interior checks | cf023 | cf182 |
|---|---:|---:|
| Used witness checks | 286 | 170 |
| Expanded operation occurrences | 32,070 | 19,839 |
| Distinct operation nodes | 601 | 686 |
| Generated kernel calls | 109,512 | 67,305 |

This is a clear target for a small, bounded optimization: prepare the truth
tables once, retain checked evaluation facts per distinct closed Boolean node,
and consume native child applications directly. `bool_evaluation_prepare` and
`bool_evaluate_with` already provide table reuse; they do not provide DAG reuse.
Derived connectives still need checked evaluation laws, and cached theorem
lifetimes must outlast their uses.

The visit ratios are **not kernel-step reduction measurements**. This group
accounts for only 4.0% / 1.6% of the warm graph totals, so fixing it alone will
not solve the full certificate-size problem. It is the most unambiguous
low-risk implementation, but not the largest expected certificate saving.
It can also support the larger shared witness compiler above.

## 4. Windowed export: broad size opportunity, separate from generation

Same inputs, same generated calls, different export policies:

| Whole batch | Generated | Full-pruned steps | Windowed steps | Full bytes | Window bytes |
|---|---:|---:|---:|---:|---:|
| cf017 → cf023 | 5,582,911 | 3,995,825 | 5,456,734 | 56,206,027 | 75,645,037 |
| cf017 → cf182 | 7,071,617 | 5,282,373 | 6,906,378 | 74,844,243 | 96,013,316 |

Full pruning is **25.7% / 22.0% smaller in bytes**. Full-history diagnostics
find 1,203,094 / 1,363,214 duplicate fact results, versus 384,021 / 426,059
unused unique facts. These are whole-history counts; the existing window
already removes some of them. They cannot all be added as further savings.

A promising bounded design is exact-fact aliasing across export windows:
map each current source-slot version to an emitted theorem representative,
and retain a bounded dictionary of exact theorem bodies. A duplicate can use
the existing emitted representative instead of emitting another derivation.
This does not require retaining the whole derivation graph.

Correctness details are essential: capture input versions before overwriting
a destination; keep live aliases valid when dictionary entries are evicted;
preserve symbol allocation/definition order; and ensure the final theorem is
actually the final emitted result, including when it was a duplicate.
Memory includes the source-slot map and live aliases, not just the bounded
dictionary. Initially leave definition emission unchanged. Test slot reuse,
in-place steps, eviction, and the final-fact case in both checkers.

The measured full-pruning gap is an opportunity, **not a promise** that a
bounded cache can recover it. First measure reuse distances and actual
certificate changes. This could reduce bytes across many phases without
reducing generator calls; mathematical-template improvements should do both.

## Other opportunities

Concrete Kempe reasoning is 8.8% / 12.4% of these warm totals. Existing input
conversion is already selective: cf182 has 3,843 once-used observations and
only 156 multiply-used ones. Its native scanner still costs roughly 11.5
calls per visited state (23,402 states), so a more direct transition recipe is
worth a later experiment. The earlier generic block mode is not automatically
an improvement; measure it against these actual consumers.

Structural/candidate preparation is 8–13% here, with about 114–117k calls
specifically building candidate clauses. The bulk shared structural startup
belongs to the first graph. Do not multiply that startup by 633. No new
structural redesign is currently justified ahead of the larger coloring
compiler targets above.

## Ordered experiment plan

Updated after inspecting sharing between subproblems. **This order supersedes
the earlier suggestion to start with the easiest Boolean evaluator change.**
The primary objective is fewer exported kernel steps in the bounded-memory
server pipeline, followed by fewer certificate bytes and generated calls.
Report all three: a generator saving that full pruning already achieves is
not an equivalent certificate saving. Memory must remain suitable for the
streamed run; an unbounded history cache is not a solution.

The ranking combines the measured addressable cost with confidence that it is
avoidable. The trial objectives below are **engineering targets, not measured
savings or a forecast for 633 graphs**. Different rows overlap; after retaining
each change, remeasure and rerank the remaining ones. Do not sum the targets.

| Order | Experiment | Measured opportunity / working outcome to test |
|---|---|---|
| 1 | Bounded reuse of exact facts across export windows | Full pruning saves 1.46M / 1.62M steps per two-graph batch. Try to recover a quarter to a half of that gap: roughly 0.36–0.81M steps, or 7–13% of the windowed batches. Generation need not improve. Recoverability is not established. |
| 2 | Direct coverage and predecessor composition | Concatenation alone costs 280k / 503k calls per warm graph. Halving that cost would save 140k / 251k calls, before any improvement to union/closure adapters. Aim for comparable exported reductions, not just eliminated scratch work. |
| 3 | Share graph-independent recursive subproofs | Existing caches miss a class of internal application results across graphs. Potentially substantial, but no defensible numerical saving yet; first measure the repeated work. Move this ahead of 2 only if that measurement establishes a larger benefit. |
| 4 | Share semantic goodness compilation with witness/scan preparation | Compiler cost is 533k / 331k calls per warm graph. A 25–40% reduction would save about 83k–213k calls. This is a redesign target, not evidence that those fractions can be removed. |
| 5 | Shared closed-Boolean witness evaluation | The affected cost is 110k / 67k calls with very high subtree repetition. Try to remove most repeated evaluation; expected benefit is much clearer for generation than for already-pruned export. |
| 6 | Direct native observation transitions | Evaluation costs 40k / 269k calls. A 30–50% reduction would save about 12k–134k calls; larger benefit on cf182, little on cf023. |
| 7 | Sharing up to symmetry or alternate move layouts | Additional overlap is unmeasured, and checked transport could erase the gain. Investigate only after exact sharing and direct composition are measured. |

### Common comparison and acceptance protocol

Experiments 1–6 are **implemented and checked on bounded samples**; experiment
5's closed witness evaluation is included and measured separately in 4.
Experiment 1 is opt-in; experiments 2–6 are generator defaults (results below).
Experiment 7 remains **pending**. Keep one candidate active at a time.

1. Use the same cached witnesses, LRAT, graph order, initial state and build
   options for before/after. Start with cf017→cf023 and cf017→cf182 in both
   full and windowed modes. Do not generate new coloring/SAT inputs.
2. Record batch generated calls, exported steps, bytes, peak RSS, retained
   theorem slots and producer time. Record the disjoint per-graph phases and
   the targeted operation counts. Include first-use template preparation.
   Separately record cross-graph cache hits and within-graph hits.
3. For a candidate with useful savings, add a bounded batch of distinct cached
   graphs sharing widths/patterns, plus a different graph order. Repeating the
   same graph is a cache correctness test, not evidence of catalog-wide reuse.
4. Keep the challenge hash unchanged unless an explicitly justified auxiliary
   representation change requires otherwise. Every positive certificate must
   pass both checkers. Run the relevant malformed-witness and lifetime tests;
   do not relax validation or add generated admissions.
5. Prefer a reduction in windowed steps **and** bytes with no material
   full-pruned regression. An export-only improvement may leave generated
   calls unchanged. A generation-only improvement needs measured runtime or
   memory value; fewer discarded calls alone do not justify slower generation.
   Record any tradeoff explicitly rather than silently making it default.
6. If the targeted repeated work is already shared, or its necessary transport
   exceeds the saving, stop that experiment and record why. Do not replace a
   failed idea with an unrelated larger cache. Keep successful changes one at
   a time, establish the new baseline, and continue down the list.

Use the bounded runner below, remove certificates after checking, keep only
compact measurements, and remain below 5 GB. No full-catalog export is needed
for these trials. Do not interrupt the ongoing server run.

### Experiment 1 — reuse emitted facts across windows

* First measure duplicate reuse distances and the number of live aliases on
  the small batches. Estimate how much of the gap a bounded dictionary can
  actually recover before implementing a new export path.
* Prototype an optional bounded exact-fact dictionary in the prover exporter,
  with versioned source-slot mapping. Preserve definitions and symbol IDs
  initially. Emit every step that cannot safely use a live representative.
* Test overwrites, input/destination aliasing, dictionary eviction, theorem-slot
  reuse, and a duplicate final theorem. Count mapping/alias memory as well as
  dictionary memory. Leave the kernel and independent implementations alone.
* Compare a few bounded capacities. Retain the smallest useful one; if reuse
  distances are too large or aliases make memory excessive, document that
  limit and proceed to generator-side improvements instead.

#### Experiment 1 result (2026-11-25)

Implemented optional `MICROMATH_PROOF_WINDOW_FACTS=N` in the window exporter.
It uses an N-entry direct-mapped exact-fact dictionary and reference-counted
output representatives. The dictionary survives window flushes. Source-slot
versions are remapped before destination writes; eviction does not invalidate
live aliases. Freed output slots are reused. Definitions preserve symbol IDs,
and the actual final theorem is emitted even when it is a duplicate. A final
allocation-only window may require a four-step ordinary-rule copy.

Recommended trial setting: **262,144 entries**, with the existing 262,144-step
window. The default remains disabled, so existing runs/options are unchanged.

| Cached-input batch | Before steps | After steps | Step saving | Before bytes | After bytes |
|---|---:|---:|---:|---:|---:|
| cf017 → cf023 | 5,456,734 | 4,482,967 | 17.85% | 75,645,037 | 63,033,500 |
| cf017 → cf182 | 6,906,378 | 5,838,095 | 15.47% | 96,013,316 | 82,638,475 |
| cf023 → cf182 → cf017 | 9,277,786 | 7,772,228 | 16.23% | 130,350,437 | 111,055,811 |

Generated calls and generator reserved slots are unchanged: 5,582,911 /
7,071,617 / 9,481,422 calls, and 1,049,558 / 1,236,903 / 1,402,035 slots.
Challenge hashes agree. Bytes fall 13.93–16.67%. These are complete sample
certificates, not sums of independently pruned per-graph certificates.

| Batch | Producer peak MiB, before → after | Kernel checker MiB, before → after | Independent checker MiB, before → after |
|---|---:|---:|---:|
| cf017 → cf023 | 237 → 290 | 46.9 → 46.9 | 46.9 → 46.9 |
| cf017 → cf182 | 294 → 350 | 45.4 → 45.4 | 45.4 → 45.4 |
| cf023 → cf182 → cf017 | 338 → 389 | 62.1 → 62.0 | 62.0 → 62.1 |

Producer CPU time increased in these runs: 3.13→3.64, 3.80→5.13 and
5.65→7.22 seconds. Keep this tradeoff explicit: the accepted benefit is fewer
exported/checkable steps and bytes, not faster generation. The machine is
loaded, so timing is secondary and not a reliable full-run forecast.

Capacity comparison on cf017→cf023:

| Dictionary entries | Exported steps | Bytes | Producer peak MiB | Kernel checker peak MiB |
|---|---:|---:|---:|---:|
| Disabled | 5,456,734 | 75,645,037 | 237 | 46.9 |
| 1 (compaction / immediate-repeat control) | 5,442,921 | 75,327,620 | 269 | 31.9 |
| 65,536 | 4,541,160 | 63,710,213 | 272 | 46.9 |
| 262,144 | 4,482,967 | 63,033,500 | 290 | 46.9 |
| 1,048,576 | 4,431,408 | 62,298,752 | 326 | 69.5 |

The 1M dictionary saves only another 51,559 steps relative to 256k and increases
both producer and checker memory, so 256k is the recommended compromise. A
one-entry control shows that slot compaction alone does not explain the gain.

Most of the savings are **within-window fact deduplication**, which the old
slicer did not perform. At 256k, cf017→cf023 has 973,767 skipped fact derivations;
38,428 hits retrieve a dictionary entry last touched in a previous window.
cf017→cf182 has 1,068,283 hits, including 55,899 across windows. These hit counts
are not an isolated counterfactual measurement of cross-window savings. They
explain why this broader bounded-sharing implementation beats the initial
trial target without claiming that distant reuse alone accounts for it.

Memory is bounded by the window, dictionary and theorem-slot high-water marks,
**not a fixed number independent of theorem slots**. The dictionary takes
48N bytes on this platform; captured window bodies add 32 bytes per buffered
step. Source maps, output reference counts and free-slot storage are growing
arrays (34,603,008 allocated bytes on the 256k two-graph runs). This can add
hundreds of MiB on a server proof with tens of millions of slots; a full-catalog
memory measurement is still needed. It does not retain the complete proof DAG.

Validation: 288 small cases over multiple window/dictionary capacities passed
both checkers, including in-place writes, eviction, randomized valid rules,
untouched zero-body sources, definitions, and invalid final conclusions after
a previously proved challenge. The 15 existing full-export scenarios pass.
All sample batches above pass both checkers. The coloring/reflection streamed
integration with 4k/64k/256k windows, reused inputs and corrupted-cache rejection
also passes with the dictionary enabled. Kernel and independent checker sources
are unchanged. Audit certificates were removed; workspace remains below 5 GB.

Reproduction: add `--window-facts 262144` to `experiment/phase-audit.py`.
Resources and check results are included in its JSON. Compact comparison:
`build/four-color/window-facts-comparison.json`; individual reports:
`window-facts-{baseline,64k,256k,1m,one,larger-256k,reordered-before,reordered-after}`
under `build/four-color/`. The integration report is `window-integration.json`.
The running server job is unchanged. No full-catalog size extrapolation follows
from these samples. Experiment 2 has subsequently been completed below.

### Experiment 2 — compose coverage and predecessor facts directly

* Start with coverage concatenation in `experiment/sufficient-flips.cpp` and
  its `covers.cpp` consumer. Write the exact native input/output contracts
  before implementing the recipe; keep width/direction fixed in the reusable
  template, not repeatedly packed at each node.
* Feed checked child applications and canonical union results directly to the
  parent recipe. Avoid materializing an intermediate result only to convert it
  immediately. Existing union memoization and sparse exchange cases remain.
* Measure that change alone, then apply the same approach to predecessor
  conjunctions. Include template derivation and lifetime management in the
  totals; a nominal one-step composition with expensive adapters is not a win.
* Only then investigate the final sufficient-rule specialization (about 53
  calls per build). Preserve its exact semantic premise and conclusion.

#### Experiment 2 result (2026-11-25)

Retained three direct generator changes, all derived from existing interfaces:

1. **Coverage concatenation:** derive the fixed-width recurrence once. Consume
   the two native child applications and a native canonical-union fact, then
   construct the parent application directly. `CoverProofs::canonical_union`
   supplies `joined = Or(left,right)` for checked canonical inputs, avoiding
   the intermediate ordinary disjunction followed by equation conversion.
2. **Predecessor concatenation:** derive a direct recurrence with the model and
   word supplied as one pair. Prove the reconstruction of that known pair once
   and its reconstruction function's independence from the unused argument;
   reuse those facts at subsequent move-tree nodes. This is **not** arbitrary
   pair eta. Each actual pair reconstruction is checked by kernel rules.
3. **Sufficient-flips application:** prepare a template with fixed direction,
   word length and matching width. Rule builds then supply only the paired
   model/word and moves, instead of repeatedly packing six parameters.

No assumptions, definitions of the challenge, or mathematical obligations were
changed. The direct operations still obtain coverage from checked Boolean
equalities, and incomplete covers still reject.

Main comparison uses the experiment-1 dictionary of 262,144 entries and the
same window size throughout:

| Batch | Generated calls before → after | Exported steps before → after | Step saving | Certificate bytes before → after |
|---|---:|---:|---:|---:|
| cf017 → cf023 | 5,582,911 → 5,480,987 | 4,482,967 → 4,384,143 | 2.20% | 63,033,500 → 61,799,114 |
| cf017 → cf182 | 7,071,617 → 6,906,444 | 5,838,095 → 5,678,774 | 2.73% | 82,638,475 → 80,682,128 |
| cf023 → cf182 → cf017 | 9,481,422 → 9,251,914 | 7,772,228 → 7,552,180 | 2.83% | 111,055,811 → 108,325,728 |

Whole-proof pruning also improves: 3,995,825→3,895,886 steps on cf017→cf023,
and 5,282,373→5,118,602 on cf017→cf182 (2.50% / 3.10%). The reduction is not
merely different collisions in the bounded export dictionary. Challenge hashes
and the admitted-interface inventory are unchanged; both checkers pass.

Producer RSS for the three windowed comparisons is approximately
291→289, 350→346 and 389→383 MiB. Retained generator theorem slots are
1,049,558→1,049,558, 1,236,903→1,198,824 and 1,402,035→1,365,266.
Producer CPU times in these runs are 4.19→3.89, 5.13→5.08 and 7.22→6.92
seconds; timings remain secondary on the loaded machine.

Warm-graph attribution:

| Work | cf023 | cf182 |
|---|---:|---:|
| Sufficient-rules/covers phase, before → after | 1,289,969 → 1,209,076 | 1,570,667 → 1,425,698 |
| Direct coverage applications | 4,161 | 7,802 |
| Direct coverage own calls | 74,551 | 139,894 |
| Coverage-template preparation | 130 | 130 |
| Direct predecessor applications | 4,801 | 8,892 |
| Direct predecessor own calls | 52,249 | 95,822 |
| Predecessor-template/pair preparation | 78 | 80 |
| Fixed-dimension soundness preparation | 618 | 618 |

Direct coverage composition averages about 18 calls, and predecessor
composition about 11, **excluding their child derivations and the checked
Boolean union**. These are separately recorded own-work counters. The older
40/22-call template counters excluded nested `instance` calls but could still
include nested cover normalization and other non-template work. Therefore
40→18 is not a clean per-operation saving, and the original trial target
overestimated the removable concatenation overhead. Full generated/exported
totals above are the decision criterion. Coverage work was already more
efficient than that original attribution suggested.

Incremental cf017→cf023 windowed results: coverage alone saves 26,652 steps;
adding direct predecessors with cached pair reconstruction saves another
38,128; fixed-dimension soundness saves another 34,044. These are sequential
comparisons, not independent savings to extrapolate across all graphs.

Validation includes the primary full/window batches, reordered graphs,
disabled/default/saturated compiler caches, repeated-graph reuse and direct
versus legacy composition. The Catalan-cover suite checks 1/3/7 matching pairs,
zero-call repeated lookup, unchanged ordinary axioms, integrated wheel proofs,
missing-mask rejection and corrupted interior-witness rejection. All positive
certificates pass both checkers. The maintained regression is
`make check-four-color-template-sharing`; cover checks use
`make check-four-color-covers`.

Controls for reproducing the legacy generator:
`MM4CT_DIRECT_COVER_CONCAT=0 MM4CT_DIRECT_PRED_CONCAT=0 MM4CT_DIRECT_SOUND=0`.
Each can be disabled separately for attribution. The direct implementations
are default; export fact sharing remains independently opt-in. No server job
needs interruption.

Reports: `build/four-color/direct-concat-comparison.json`,
`direct-concat-{before,final-first,final-larger,final-reordered}/results.json`
under the same root. Intermediate ablations are `direct-cover-trial`,
`direct-both-trial`, `direct-pair-trial`, and `direct-sound-trial`.
Certificates have been removed; only small reports/logs remain.
**Next planned experiment is 3: cross-subproblem sharing.**

### Experiment 3 — share recursive subproblems, not only complete rules (retained)

Before this experiment, batch-wide sharing included count laws, `CoverProofs` and selected
outer reductions. `SufficientFlips::Impl::eval` keeps recursive native
applications in a **per-graph** map. `reduce` publishes only selected outer
equations to `SharedInterfaces`. Complete-rule keys include direction, length,
matching width and the exact move tree; both measured batches had zero
complete-rule hits. This does not measure overlap between their smaller parts.

* Profile repeated application keys by operation across graph boundaries,
  including the cost of rebuilding each missed result. Distinguish results
  already covered by the persistent cover/count caches.
* Publish frequently reused graph-independent native facts, such as matching
  intervals, mask/move subtrees, and coverage recurrences. Reuse them in native
  form; avoid converting to an equation and back merely for cache storage.
* Share partial predecessor results only with the model left as a parameter,
  or with the exact model present in the key. Never merge results merely
  because different graphs happen to have the same dimensions.
* Share derived width/direction templates and their necessary argument facts
  when their dependencies are graph-independent. Bound retention; retained
  theorem/definition roots must survive graph retirement and slot reuse.
* A repeated complete graph is useful for testing invalidation. The decision
  to retain this optimization must use **distinct** graphs and include cache
  management overhead and saved exported steps.

#### Implementation and measured outcome (2026-11-25)

`SharedInterfaces` now retains a bounded dictionary of native application
theorems `result = operation(a,b)`. It covers coverage recurrences, matching
factors/partners/ports, code operations, flip programs, and generic predecessor
computations with a free model parameter. Concrete-model goodness and frozen
model applications are excluded. Keys contain the exact operation and argument
symbols, plus the active matching-normalization width where relevant. No
symmetry or semantic equivalence is inferred from matching dimensions.

Each hit is retained by the current compiler before use. The dictionary owns
its own reference, drops it on eviction, and releases all entries before the
final structural assembly. Retaining the theorem also roots its argument and
result definitions through graph retirement. The cache is bounded across the
whole batch, not separately per graph, and never crosses kernel sessions.

The default is **131,072 entries**. `MM4CT_SHARED_NATIVE=0` disables it;
values up to 262,144 are supported. The dictionary itself is about 6 MiB at
the default; retained theorem/term dependencies add memory. A zero limit with
`MM4CT_PROFILE_NATIVE_SHARING=1` instead tracks 32k keys without retaining or
reusing proofs. This shadow mode preserves certificate hashes. Reports include
occupancy, cross-compiler hits, evictions, and per-operation builds/own calls.
`reference_own_calls` describes the original exclusive work of cache hits;
it is diagnostic, not a total saving estimate (a root hit can skip descendants).

Same cached inputs, experiment 2 enabled, 262,144-step windows and experiment
1's 262,144-fact dictionary on both sides:

| Batch | Generated calls before → after | Exported steps before → after | Certificate bytes before → after |
|---|---:|---:|---:|
| cf017 → cf023 | 5,480,987 → 5,426,120 | 4,384,143 → 4,344,604 | 61,799,114 → 61,238,384 |
| cf017 → cf182 | 6,906,444 → 6,849,003 | 5,678,774 → 5,637,063 | 80,682,128 → 80,080,670 |
| cf023 → cf182 → cf017 | 9,251,914 → 9,028,750 | 7,552,180 → 7,375,244 | 108,325,728 → 105,765,212 |
| cf001 → cf004 → cf017 → cf023 → cf139 → cf182 | 11,211,435 → 10,844,771 | 9,209,459 → 8,927,694 | 131,111,553 → 127,129,987 |

Exported savings are 0.90%, 0.73%, 2.34%, and 3.06%. Full pruning also improves:
3,895,886 → 3,873,065 steps on the first batch and 5,118,602 → 5,095,392 on
the second. These are actual certificate savings, not just avoided scratch work.
All challenge hashes and the 414 shared admissions remain unchanged.

On the six distinct graphs, 32k/128k/256k entries export
8,973,152 / 8,927,694 / 8,919,689 steps. The last doubling saves just 8,005
more steps, so retain 128k. It gets 9,622 cross-compiler hits and ends with
36,175 occupied entries. Hits include 3,338 coverage and 4,024 generic
predecessor computations; the rest are matching, code and flip programs.
Most work is still not an exact repeated application. Do not extrapolate
these percentages to the full catalog.

Windowed peak producer RSS changes by +8.9 / +3.4 / +13.9 / +8.7 MiB;
reserved slot counts by 0 / +23,833 / +25,153 / +26,667, respectively.
Producer CPU seconds in these single runs are 3.89→3.58, 5.08→4.89,
6.92→6.72, and 8.81→8.26; timing is secondary and machine load varies.
No corpus-sized history or new proof assumptions were added.

Both checkers pass every positive sample. The maintained template-sharing
test additionally checks disabled/shadow/default/single-entry caches, repeated
graph retirement, runtime shapes and full/window exports. A one-entry cache
forces eviction while compilers retain local references. The shadow certificate
is byte-identical to the disabled control. Incomplete covers and corrupted
interior witnesses still fail in the covers regression. Changing the profiling
map to fixed enum counters also preserved the certificate hash.

Reports: `build/four-color/shared-native-comparison.json`,
`shared-native-{default-first,default-larger,reordered-128k,six-before,six-32k,six-128k,six-256k}/results.json`
under the same build directory, and `template-sharing-results.json`.
Certificates/dumps were removed after checking. Use `phase-audit.py` with
`MM4CT_SHARED_NATIVE=0` versus the default to reproduce.

This closes the bounded native-application sharing experiment. It does not add
another cache for derived width/direction templates: their direct preparation
is small compared with recursive applications (under 1k calls on these graphs).
Leave further template retention until a measured consumer justifies it.
Next is experiment 4, witness/goodness compilation; leave the ongoing server
run alone.

### Experiment 4 — one checked witness compilation interface (retained)

* Identify the shared subexpressions between `ExtensionInterface` goodness
  compilation and `diagram-certificate.cpp` validity/compatibility work.
* Compile a witness to reusable semantic, validity and scan facts together.
  Each consumer requests only the facts it needs; do not eagerly prove unused
  properties for all witnesses.
* Preserve a checked equation to the original goodness predicate. The raw
  interior check can disappear from later work only through its proved truth.
* If shared closed-Boolean evaluation is a necessary component, implement
  experiment 5 here as a separately measured prerequisite. Attribute its
  savings once, not again to both experiments.

#### Implementation and measured outcome (2026-11-25)

The former graph-row specialization still interpreted those rows afresh for
each interior coloring. Now `ExtensionInterface::eval` compiles a fixed
interior-check or neighbor-color operation with free coloring X once:

```
semantic_expression(X) = operation(fixed_graph_row, X)
semantic_expression(witness) = operation(fixed_graph_row, witness)
```

The second fact is a direct specialization of the first, traversing the shared
semantic expression rather than the graph/list interpreter. Preparation and
specialization use the existing generic equations: no new admissions. The
interior expression remains raw, exactly matching the check in the original
goodness predicate; neighbor-color expressions evaluate to their Boolean
values. Compatibility scans retain their existing interpretation and proofs.

`witness_check(coloring, predicate)` reuses that native semantic application,
checks that its result is exactly the supplied predicate, and obtains
`value = predicate(X,Y)`. A graph-local bounded DAG evaluator proves this value
using the native Boolean application facts already used during compilation.
Each new Boolean node needs one substitution combining its child values with
the connective's checked result. No truth is asserted from C evaluation.
False values remain false, and the seed consumer rejects them.

The DAG cache retains at most 32,768 facts, releases them with the graph, and
stops retaining new facts when full; uncached results use ordinary scratch
lifetimes. `MM4CT_WITNESS_VALUE_CACHE=1` tests saturation. The older explicit
admitted-observation/clause comparison modes do not prepare this interface and
keep their former Boolean validation. The ordinary compiled path requires the
prepared interface and validates exact endpoints; there is no silent fallback
on a failed semantic match.

Controls: `MM4CT_WITNESS_COMPILE=0` disables symbolic graph compilation;
`MM4CT_WITNESS_FACTS=0` restores the separate seed evaluator. Disable both for
the experiment-3 control. That control is byte-identical to the saved baseline.
All comparisons below include optimizations 1–3, identical cached inputs,
262,144-step export windows and 262,144 window facts:

| Batch | Generated calls before → after | Exported steps before → after | Certificate bytes before → after |
|---|---:|---:|---:|
| cf017 → cf023 | 5,426,120 → 5,201,489 | 4,344,604 → 4,157,708 | 61,238,384 → 58,538,349 |
| cf017 → cf182 | 6,849,003 → 6,686,567 | 5,637,063 → 5,504,509 | 80,080,670 → 78,175,017 |
| cf023 → cf182 → cf017 | 9,028,750 → 8,692,595 | 7,375,244 → 7,096,501 | 105,765,212 → 101,545,911 |
| cf001 → cf004 → cf017 → cf023 → cf139 → cf182 | 10,844,771 → 10,453,477 | 8,927,694 → 8,604,189 | 127,129,987 → 122,455,206 |

Windowed savings are 4.30%, 2.35%, 3.78%, and 3.62%. Full pruning also saves:
3,873,065 → 3,681,161 steps / 54,649,497 → 51,877,830 bytes on the first
batch, and 5,095,392 → 4,955,437 / 72,504,499 → 70,483,003 on the second.
Generated calls decrease in every sample. The six-graph run saves 391,294
generated calls, 323,505 exported steps, and 4,674,781 bytes.

The separate first-batch ablation (`witness-compile-first/results.json`) gives
5,344,442 generated / 4,159,754 exported steps / 58,579,782 bytes with only
symbolic graph compilation. Adding shared witness values saves a further
142,953 generated calls but only 2,046 exported steps / 41,433 bytes. Full
pruning saves another 810 steps from this part. Count these as experiment 5's
contribution here, not as another forecast. It primarily removes generation
that pruning previously discarded.

The detailed counters are in `diagram.witness_compilation`. Generic preparation
costs roughly 1–3k calls per graph. On cf023 there are 13,522 specialized
applications, costing 210,846 calls plus 2,919 preparation calls (inclusive
components of the existing compilation phase, not additive new phases).
Its 286 witness-validation requests reuse already compiled semantic facts
with zero additional semantic calls; proving their Boolean values costs 601
calls, versus 109,512 in the former separate evaluator. cf017 costs 368 versus
34,410. These values include only validation; symbolic compilation is charged
where it runs. Validity is requested lazily, not eagerly for unused families.

The major remaining goodness cost on cf023 is compatibility recurrence
construction: 197,766 calls, unchanged. Neighbor-color specialization costs
164,989 exclusive calls but now includes work previously charged to separate
color extraction; comparing that label alone would be misleading. Total
goodness compilation falls 534,980 → 472,538. The originally suggested
25–40% reduction of this phase was a target, not an achieved result.

Reserved slots are unchanged on the first batch and fall by 28,798 / 28,940 /
29,041 on the other three. Windowed RSS is roughly unchanged on the two-graph
samples and falls about 12 / 8 MiB on the larger batches. Producer timings are
mixed across the loaded-machine trials: no consistent speedup is claimed.
The contemporaneous first-batch control takes 4.01 CPU seconds versus 3.75
for the candidate; the historical six-graph comparison is 8.26 versus 8.60.
The retained improvement is in actual exported proof size, not discarded calls
alone. No full-catalog extrapolation follows from these samples.

All challenge hashes and 414 shared admissions remain unchanged. Both checkers
pass the full/window samples, reordered graphs, and the repeated-graph cache
regression. The tests cover compilation disabled, separate validation, a
saturated one-entry Boolean cache, and existing native-cache eviction. A
corrupted monochromatic interior is rejected through both the old and new
semantic witness paths, including a saturated cache; incomplete covers still
fail. Two initialization regressions in the explicit legacy comparison modes
were fixed by using the shared interface only where it is prepared.

Reports: `build/four-color/witness-compilation-comparison.json`,
`witness-{default-first,shared-larger,shared-reordered,shared-six,compile-first,control-first}/results.json`
under the same build directory, and `template-sharing-results.json`.
Audit certificates are deleted after checking. Experiment 6 is now recorded
below. Do not restart the ongoing server run.

### Experiment 5 — evaluate the closed Boolean DAG once (included in 4)

Implemented for the closed seed/witness predicates as part of experiment 4;
its separate ablation and bounded-cache tests are recorded above. There is no
separate remaining seed-DAG saving to add to the totals.

* Reuse the prepared truth tables and checked native evaluation facts for
  distinct nodes. Handle derived connectives by proved laws, not C evaluation.
* Scope the bounded cache to useful witness processing; retain its theorems
  correctly across scratch resets and release them afterward.
* Compare full and windowed certificates as well as generated calls. Much of
  the repeated work may already disappear in full pruning. Test false/invalid
  witness expressions as well as successful ones.

### Experiment 6 — shorten native observation transitions (retained)

* Profile the once-used observations first, preserving the LRAT-selected
  variable order. Prepare a transition recipe that consumes the existing tail
  fact and produces the exact filter form required by SAT.
* Account for ordering, insertion, diagonalization and uncons work together;
  do not move these costs to an unreported preparation phase.
* Compare cf182's 23,402 visited states with cf023's smaller workload. Retain
  a block variant only if its amortized preparation and application costs beat
  the ordinary direct transition on actual consumers.

#### Outcome and driver-default correction (2026-11-25)

Most of this experiment's certificate saving comes from enabling an **existing**
block compiler consistently, not from inventing a new mathematical lemma.
`diagram-replay.py` enabled `MICROMATH_DIAGRAM_BLOCKS=1`, but the direct batch
exporter and `phase-audit.py` previously left it unset, which disabled blocks.
The C exporter now enables blocks unless explicitly set to 0. Thus all drivers
have the same default. Earlier audit totals remain valid for the explicitly
measured single-label path; they did not measure the block-enabled path.

The retained implementation also:

* Uses ordinary transitions for a one-constructor prefix, avoiding an extra
  block wrapper. A real multi-label prefix uses the existing derived block law.
* Shares checked constructor applications at `(tail,Y)` across observer states
  and palettes. The key contains the actual list, constructor and tail symbols.
* Shares diagonal literal-filter applications in the exact SAT order. Keys
  include the filter, suffix and selected-prefix length. The requested LRAT
  order, once-used unit inputs and conflict-only inputs are preserved.
* Bounds each new graph-local cache to 32,768 entries. When full, it stops
  retaining entries and uses ordinary scratch derivations. All references are
  released before SAT replay. `MM4CT_NATIVE_CACHE=1` tests saturation;
  `MM4CT_NATIVE_TRANSITIONS=0` disables the new sharing.
* Releases block recipe laws and their owned first-step facts before SAT.
  Subsequent steps borrow child recipes and are not released twice. Previously
  those references survived graph retirement; enabling blocks throughout a
  large batch made fixing this retention important.

The native contract is unchanged: a checked tail application and checked
constructor application are substituted into the prepared transition/block
law, producing the exact filter tree required by `filter_native_input`.
No clause conversion, new SAT representation, new admission, or host-side
identification of unequal symbols was introduced.

For cf182, 3,843 of 3,999 consumed observations are once-used; 2,350 are
conflict-only and 1,494 use the specialized unit input. There are 155 reordered
observations. The old path visits 23,402 cells and spends 268,798 calls on
observation evaluation. The final path visits 7,027 cells and spends 169,759
calls (36.8% less), including 6,093 block-preparation calls. Its disjoint
evaluation costs are:

| Work | Calls |
|---|---:|
| Single-label unpacking | 1,213 |
| Filter composition, including block preparation and ordering | 96,263 |
| Applying transition/block laws, including head preparation | 25,132 |
| Connecting the known goodness theorem | 29,616 |
| Closing non-unit filter falsity | 17,535 |

Ordering (26,078), block preparation (6,093), head preparation (18,105), and
filter-application preparation (63,320) are **overlapping subcounters**, not
additional phases. Ordinary scan-law preparation is another 23,652 calls;
subsequent SAT input work is 60,874. Both are unchanged and included in the
complete totals below. New reports expose the enabled modes, limits,
occupancy, hit counts and preparation costs.

Same inputs and experiment-1 window dictionary; before is experiment 4/5's
batch default, after is the consistent block default plus retained changes:

| Batch | Generated calls before → after | Exported steps before → after | Certificate bytes before → after |
|---|---:|---:|---:|
| cf017 → cf023 | 5,201,489 → 5,173,461 | 4,157,708 → 4,130,415 | 58,538,349 → 58,204,094 |
| cf017 → cf182 | 6,686,567 → 6,567,699 | 5,504,509 → 5,395,965 | 78,175,017 → 76,770,973 |
| cf023 → cf182 → cf017 | 8,692,595 → 8,566,014 | 7,096,501 → 6,978,645 | 101,545,911 → 100,018,636 |
| cf001 → cf004 → cf017 → cf023 → cf139 → cf182 | 10,453,477 → 10,283,657 | 8,604,189 → 8,449,086 | 122,455,206 → 120,478,234 |

Windowed reductions are 0.66%, 1.97%, 1.66%, and 1.80%. Full pruning saves
26,484 steps on the first pair and 100,979 on the second. Six graphs save
169,820 generated calls, 155,103 exported steps and 1,976,972 bytes.
Reserved slots are unchanged for the first pair and fall by 14,547 / 13,930 /
14,750 on the other batches. Peak windowed RSS is roughly flat (+2.4, −1.9,
−1.1, −5.4 MiB). Generation timing varies with machine load; no reliable
speedup is claimed.

Separate ablations prevent attributing the old block compiler to the new code:
enabling it alone on cf017→cf182 reduced windowed export to 5,397,876 steps
before the other changes. On the **final** code with all other options fixed,
disabling only new sharing gives 6,589,324 generated / 5,397,700 exported steps;
sharing saves 21,625 generated calls but only **1,735 exported steps / 21,678
bytes**. Full pruning produces the same step and byte counts either way.
New sharing increases that block-only control's reserved slots by 30,649 and
peak windowed RSS by about 1.3 MiB; retention remains bounded and per graph.
This is a modest streamed-certificate benefit, not a major new transition law.

Skipping single-label wrappers alone saved 437 / 259 windowed steps on the two
pairs in its isolated trial. It is retained because a constructor already has
the direct law. Conversely, substantially reducing the remaining composition
work would require a measured redesign of the explicit literal-filter tree
or its SAT consumer. The present result does not establish optimality, and
there is no justification for claiming a large further saving from another
small adapter cache.

Both checkers pass full/window, reordered/repeated-graph, single-label/block,
sharing-disabled, saturated-cache, and malformed/corrupted-witness tests.
The exact/DAG/family diagram regression also checks the partition of evaluation
costs. Challenge hashes and 414 shared admissions are unchanged. Setting
`MICROMATH_DIAGRAM_BLOCKS=0 MM4CT_NATIVE_TRANSITIONS=0` reproduces the old
first-pair certificate hash exactly. The tiny template-sharing regression
keeps its generated/exported/byte gates after the final wrapper simplification.

Reports: `build/four-color/native-transition-comparison.json`,
`native6-retained-{first,larger,reordered,six}/results.json`, and
`native6-no-sharing-larger/results.json`. Earlier `native6-blocks-larger` and
`native6-shared-single` isolate block enabling and single-label sharing.
Certificates are removed after checking. No full-catalog percentage or size
forecast follows from these samples. The next untried experiment is 7; leave
the ongoing server run alone.

### Experiment 7 — graph symmetry closed without implementation

The full-catalog census in Sharing.md found too little symmetry, particularly
on large configurations. The user rejected further graph-symmetry work after
seeing those results. Palette normalization already exists. Do not implement
symmetry transport or treat arbitrary boundary rotations as equivalences.

### Refreshed costs and next candidates (2026-11-25)

Fresh bounded replays reuse existing inputs, with the retained defaults and
262,144-step windows / 262,144 exact-fact dictionary. Every successful run
passes both checkers; certificates are deleted. These are samples, not a new
full-catalog cost estimate, and exclude final unavoidability assembly.

| Batch | Generated calls | Window steps | Window bytes | Full-pruned steps / bytes |
|---|---:|---:|---:|---:|
| cf001 through cf015 | 7,621,337 | 6,149,780 | 85,800,243 | 5,020,867 / 70,180,015 |
| cf001, cf004, cf017, cf023, cf139, cf182 | 10,283,657 | 8,449,086 | 120,478,234 | not remeasured successfully |

The full-pruning mixed run hit its deliberately imposed 2 GiB address-space
limit at export; do not raise it just for this audit. Mixed window replay succeeds
at about 425 MiB RSS without the extra profiling, 436 MiB with it. Small-batch
generation is about 6 CPU seconds. Detailed scopes below count generated calls;
they must not be presented as exported per-phase costs.

| Work | cf001–cf015 total | cf023 (mixed batch) | cf182 (mixed batch) |
|---|---:|---:|---:|
| Structure, semantic input, occurrence | 4,746,888 | 341,630 | 332,399 |
| Count/flip library | 114,727 | 104,998 | 29,267 |
| Sufficient rules and covers, including goodness compilation | 1,084,730 | 1,088,980 | 951,641 |
| Seed witnesses and native preparation | 227,054 | 224,281 | 200,085 |
| Concrete Kempe applications | 177,612 | 239,148 | 519,075 |
| Observation conversion, SAT, assembly | 1,270,276 | 395,300 | 1,270,287 |

The first small graph pays 1,582,957 calls for structural schema preparation;
subsequent graphs pay 225 each. Do not mistake the cold cf001 phase for
per-graph overhead. Excluding the entire cold first graph, the other fourteen
cost 5,766,011 calls, of which 2,983,886 (51.7%) are non-color work. That share
ranges from 40.8% to 77.6%. In the full-pruned fifteen-graph proof, tag 11 keeps
3,181,213 facts (63.4% of the total), so the non-color dominance is not just
scratch work later discarded. This exported fraction includes cold preparation.

**1. Route coloring validation through sparse/indexed neighborhood certificates.**
The coloring entry point still uses the dense `structureCheck` input path;
the sparse/orbit source path already exists elsewhere. Dense `structurePairRow`
compares the stored neighbor list against adjacency separately for every ordered
vertex pair. `structureAdjacentRow` then compares each source dart's endpoint
with every possible target. It is not an inherently hard search.

* cf004: 144 pair rows + 600 adjacency rows cost 24,063 exclusive calls
  together in the mixed batch (10.6% of its whole generated proof).
* cf182: 441 pair rows + 1,974 adjacency rows cost 76,338 calls (2.3%).
* Across the fourteen warm small graphs: 554,505 calls, 9.6% of their total.
* Host-side counts over all 633 shapes: 278,339 pair rows and 1,259,442
  adjacency rows, compared with 13,199 vertices and 59,664 directed darts.
  These are operation counts from the definitions, not a measured full proof.

First inspect/reuse the existing sparse/position witnesses and their soundness
interfaces, preserving the final semantic graph and exclusion statement. Prove
neighborhood correspondence once per vertex using forward/backward dart
positions, then specialize a general soundness theorem. Include encoding,
consumer adaptation and the new shared preparation in the comparison. This
is a candidate to remove a structural scan, not another lookup cache. It will
not eliminate all structural costs: dart and orbit consistency remain necessary.

**2. Factor coloring compatibility through allowed-color masks.**
Goodness compilation remains 472,388 calls on cf023 and 290,545 on cf182,
included in the sufficient-rules phase above. Exclusive compatibility work is
197,728 / 123,714 calls. cf023 has 28,474 applications but only 7,697 distinct
output nodes; cf182 has 17,170 applications and 5,115 outputs. Applications
whose output node already occurred account for 117,078 / 70,078 exclusive calls.
Those are opportunity counters, NOT removable steps: the input equations differ.

Try a proved factorization: compute the four forbidden/allowed color bits of
each boundary group once for an interior witness, then compile the compatibility
scan from that mask sequence. Cache the scan equations by mask suffix and current
color; graph-specific work must prove the mask data and instantiate the bridge.
This can share semantic patterns even when graph/witness symbols differ, without
graph symmetry. Keep the same final folded goodness/filter nodes, or account for
every conversion. The cost of deriving masks and translating the result is the
critical acceptance test. Neighbor-color evaluation is another 164,946 / 95,896
calls in the corresponding goodness profiles; it overlaps witness specialization
accounting and is not to be added again to the whole compiler total.

**3. Compile palette prefixes with an appropriate shared interface.**
The fourteen warm small graphs spend 342,991 calls on palette clauses, 238,498
on edge clauses, and 219,760 on input context compilation. In PaletteCompiler,
requesting `range(0,i,c)` for each prefix i recursively constructs every interval
`[lo,i)`, not just the requested prefixes: three colors give n(n+1)/2 * 3
intervals. At n=21 this is 693 intervals. Cache lookup prevents repetition of
the *same* interval; it does not remove this quadratic family.

Do not promise linear cost from a prefix lemma alone: DiagramInput::build fixes
right-associated clause disjunctions, so the prefixes themselves do not form a
linear shared DAG. Either compile a reusable fixed-length palette interface,
or change prefix association with a checked, inexpensive connection to the
exact SAT consumer. Rebuilding a linear prefix then reassociating every clause
could simply reintroduce the cost. Start with a bounded prototype and measure
both definition/semantic input work and SAT conversion. Existing input files
and LRAT variable identities must remain usable.

**4. Pursue further cover/transition fusion only after the above evidence.**
cf182 still spends 100,714 calls on direct coverage concatenation and 63,748 on
predecessor concatenation (overlapping subcounters of sufficient rules). Those
are already prepared native laws, so another wrapper is not a clear saving.
SAT replay itself is 177,814 calls on cf023 and 791,331 on cf182. Any proposal
to reduce that part needs a new LRAT profile or a measured theory-clause consumer
improvement; the phase total alone does not establish wasted work.

**Additional exact cross-graph caching is a low priority.** A new host-only
shadow census records identical `(operation,arg1,arg2,raw-mode)` requests in the
extension interpreter. Across the mixed batch it finds 16,302 exclusive calls
repeating earlier graphs; across fifteen small graphs, 81,072. Even before cache
ownership/preparation costs these are only 0.16% / 1.06% of generation, and some
already disappear on export. No profile saturation occurred (161,108 / 115,907
keys, limit 262,144). This does not rule out mask-based sharing of *different*
input expressions. Do not implement a broad cache expecting a major reduction.

Instrumentation changes no proof operations: the mixed and small profiled runs
have byte-identical challenge and window proof hashes to their controls.
`phase-audit.py` now preserves compact structural consumer/operation reports
before deleting temporary certificates. For the additional profiles set
`MM4CT_PROFILE_DIRECT=1 MM4CT_PROFILE_ROUTING=1
MM4CT_PROFILE_EXTENSION_SHARING=1`. The latter records no proof handles and
does no actual sharing; its global dictionary is bounded and reset with the
kernel session. Compatibility output statistics are graph-local.

Reports: `build/four-color/cost-refresh-small-detail/results.json`,
`cost-refresh-mixed/results.json`, `cost-refresh-overlap-small/results.json`,
and `cost-refresh-pattern-mixed/results.json`. Structural `.consumers.tsv`
contains disjoint consumer attribution; `.native-costs.tsv` has both exclusive
and inclusive counters, and must not be added to the consumer totals.

### Experiment 8 — sparse incidence validation retained

The coloring entry point now defaults to the existing sparse structural
interface. `MM4CT_COLOR_SPARSE=0` restores dense checking. It continues to read
the existing `MM4CT-STRUCTURE-1` files: the host proposes a dart for each stored
neighbor and a neighbor-list position for each dart. Kernel proofs check lengths,
bounds, source/target labels, and both incidence inclusions. The existing global
`sparse-structure-soundness` theorem then yields the *original* dense checker
conclusion, so encoding, candidate, occurrence, reflection and bound consumers
keep their semantic contracts. The source-checking witness proposer shares the
same incidence construction; there is no separate new input generator.

This reuses a **previously existing fixed admitted mathematical theorem** from
the sparse interface; it is not a claim to have proved that theorem now. The
coloring batch prefix therefore has 415 rather than 414 fixed assumptions,
independent of graph count, and no new concrete/generated admission. There are
two additional proved schema instances. The cold structural schema preparation
increases by 409 calls; subsequent graphs add two calls. All these costs are
included below. Ordinary axioms, kernel and independent checker are untouched.

| Scope / export | Generated before → after | Exported before → after | Bytes before → after |
|---|---:|---:|---:|
| cf001–cf015, window | 7,621,337 → 7,133,571 | 6,149,780 → 5,636,932 | 85,800,243 → 78,430,664 |
| cf001–cf015, full | same | 5,020,867 → 4,557,291 | 70,180,015 → 63,530,907 |
| cf001, cf004, cf017, cf023, cf139, cf182, window | 10,283,657 → 10,010,472 | 8,449,086 → 8,172,476 | 120,478,234 → 116,493,331 |

Windowed steps fall 8.34% / 3.27%; small full-pruning steps fall 9.23%.
Small/mixed batches retain 10,995 / 2,614 fewer theorem slots. Final window RSS
is approximately 315 / 425 MiB. CPU timings vary with concurrent machine load
(the retained reruns took 8.34 / 11.59 CPU seconds versus earlier controls
5.99 / 7.57; first sparse trials took 5.15 / 7.70). No generation-time speedup
is claimed. Kernel calls and certificate cost are the acceptance criteria here.

Actual structural computation falls 103,756 → 84,258 calls on cf004,
224,182 → 156,063 on cf023, and 219,330 → 150,421 on cf182. On cf182 the
76,338-call pair/adjacency consumer family disappears; the complete structural
saving is 68,909 calls after witness checking and all adapters. The remaining
largest consumers are dart validation (38,006), sparse base checks (31,486),
cycle validation (23,488) and encoding-vertex checks (10,749). Thus the scan
was removed, not hidden in a renamed adapter.

Verification covers both checkers, full/window exports, repeated graphs,
actual/reflected exclusions, live bound closure, arbitrary X/Y color inputs,
fresh versus saved-prefix replay, and malformed input. Missing neighbors and
invented non-loop neighbors fail kernel-evaluated structural checks; wrong
ring/contract/encoding data and corrupted prefixes are still rejected.
`tests/test-four-color-template-sharing.py` also compares the dense control
with sparse checking on a repeated batch and requires fewer calls, steps and
bytes. A tiny older intermediate comparison can save 74 steps while increasing
bytes by 3,593 after slot-width changes; its generated/exported-step gates
remain, and the retained default must beat both legacy variants on all metrics.

The non-semantic assembly regression exposed an existing schema ownership bug:
an evaluator could release a reserved schema when clearing its cache, before
StructureProof's destructor attempted to retain/release it. StructureProof now
holds its own reference from allocation to destruction. The non-semantic,
semantic and indexed-source paths are checked. This adds no kernel operations
and does not change the retained sparse measurements.

Prepared witness/diagram/LRAT/structure inputs remain reusable. A new sparse run
needs a new experimental prefix, since the fixed assumption inventory changed;
do not pass an old dense prefix to the new default. The existing running server
process is unaffected. No large certificate is retained locally.

Reports: `build/four-color/sparse-color-comparison.json`,
`sparse-color-small-retained/results.json`, `sparse-color-mixed-retained/results.json`;
consumer profiles: `sparse-color-mixed-trial/window/*.structure.consumers.tsv`.
Next proposed optimization is allowed-color-mask factoring (candidate 2 above),
not further structural redesign without a new measured consumer obligation.

### Experiment 9 — shared mask-branch compilation: rejected

Candidate 2 was tested at the existing compatibility scan's branch boundary.
The definitions already hash-cons mask suffixes and compile their scan nodes;
there is no missing host-side suffix cache. The proof still has to connect each
different graph/interior witness to that shared output. Equal outputs do not
make those different native equations interchangeable.

Two bounded prototypes factored this proof work, deriving their replacement
recurrences from the existing four compatibility laws. Neither added an
assumption (the inventory remained 415), changed a semantic exclusion, or
identified inputs on the host. Both kept the exact existing compiled goodness
node as their consumer:

1. A defined binary combiner took three child predicates packed in a tuple and
   the trace. Its checked applications were cached by these mask-dependent
   children rather than graph/witness data. This shared the whole three-way
   Boolean scan, but introduced tuple packing/projection work.
2. Three defined binary guards each took one child and the trace. Their checked
   applications were shared separately, avoiding that tuple. The original
   recurrence was folded through these definitions with kernel equalities.
   Rejected colors still short-circuited on proved Boolean values; the trial
   did not eagerly evaluate unnecessary colors.

All preparation, folding, witness checks and connection back to goodness are
included. Inputs and exporter settings match experiment 8 (262,144-step windows
and 262,144 exact-fact entries):

| Batch / export | Version | Generated | Exported steps | Bytes |
|---|---|---:|---:|---:|
| Mixed six / window | retained baseline | 10,010,472 | 8,172,476 | 116,493,331 |
| Mixed six / window | packed combiner | 10,137,043 | 8,349,751 | 118,747,713 |
| Mixed six / window | separate guards | 10,002,809 | 8,215,095 | 117,031,920 |
| Small fifteen / window | retained baseline | 7,133,571 | 5,636,932 | 78,430,664 |
| Small fifteen / window | separate guards | 7,128,966 | 5,668,106 | 78,828,537 |
| Small fifteen / full | retained baseline | 7,133,571 | 4,557,291 | 63,530,907 |
| Small fifteen / full | separate guards | 7,128,966 | 4,576,439 | 63,779,686 |

The packed version increases mixed exported steps 2.17%. Separate guards save
7,663 generated calls but increase exported steps 42,619 (0.52%); small window
and full exports grow 0.55% and 0.42%. cf023 goodness generation only falls
472,388 → 468,458; cf182 falls 290,545 → 289,001. The new intermediate equations
remain dependencies of the final native result, whereas some old construction
work was discarded. Saving discarded calls is not sufficient.

Both checkers passed every completed trial. Mixed final reserved slots increase
1,580,656 → 1,584,731 for separate guards (1,599,582 packed); small slots stay
1,067,847. Separate-guard window peak RSS is 316/426 MiB for small/mixed; small
full pruning is 823 MiB. Generation CPU is 5.19/7.54 seconds (small/mixed
window), 5.78 seconds (small full). Older controls were measured under different
machine load; no timing improvement is claimed. No full mixed export or full
catalog job was attempted. Certificates were removed after checking.

The prototypes were removed from production code; experiment 8 remains the
default. A fresh mixed-batch rerun reproduced the baseline challenge and proof
SHA-256 hashes, generated calls, exported steps, bytes and reserved slots exactly;
both checkers passed again. This rejects these two branch-factoring implementations, **not** a
mathematical impossibility of mask sharing. A fully materialized mask-sequence
bridge is not implemented or measured: it would additionally need checked
extraction and a general transport theorem. Do not claim the duplicate-output
counters as savings, or hide that new bridge's cost in an admission.

Reports: `build/four-color/mask-choice-mixed/results.json`,
`mask-cases-mixed/results.json`, `mask-cases-small/results.json`;
compact comparison and the separate-guard prototype patch:
`build/four-color/mask-factoring-comparison/`. The restored baseline is checked
in `build/four-color/mask-factoring-restored/`. Candidate 3 (palette-prefix
compilation) remains the next bounded trial; do not pursue a larger mask
redesign without a cheaper, explicit extraction/transport contract.

### Experiment 10 — compiled palette prefixes: retained

The default palette compiler now derives a prefix equation with free order X
and coloring Y once for each length/color. Its existing interval recurrence
proves the numeric bounds, successor and clamped-color reductions during this
preparation. For a concrete graph, the only additional inputs to prefix
specialization are the checked vertex reads. The existing native batch
instantiation API shares color observations across all these prefixes.
The unchanged transport law then produces the exact original SAT clauses.
There are no new assumptions, opaque symbols, mathematical definitions or
clause-association conversions. Prepared inputs and LRAT IDs remain usable.

Only complete prefixes remain cached across graphs, with exact native theorem
keys and retained handles; the session's proof-cache cleanup releases them.
Intermediate intervals are scratch, not a quadratic family of retained proof
handles. For n vertices there are 3n complete prefixes; supported inputs have
n <= 100. The right-associated expanded clauses still have quadratically many
literals, and the one-time template derivation still traverses their intervals.
This is shared arithmetic/semantic preparation, not a claim of linear total
CNF size or linear specialization of all expanded clauses.

Compared with experiment 8 on the same inputs and export settings:

| Batch / export | Generated before → after | Steps before → after | Bytes before → after |
|---|---:|---:|---:|
| Small fifteen / window | 7,133,571 → 6,874,331 | 5,636,932 → 5,415,584 | 78,430,664 → 75,447,065 |
| Small fifteen / full | 7,133,571 → 6,874,331 | 4,557,291 → 4,391,097 | 63,530,907 → 61,272,992 |
| Mixed six / window | 10,010,472 → 9,892,721 | 8,172,476 → 8,071,948 | 116,493,331 → 115,146,730 |

Windowed steps fall 3.93% / 1.23%; small full-pruning steps fall 3.65%.
Palette generation itself falls 357,520 → 98,291 calls (72.5%) on the small
batch and 190,579 → 73,893 (61.2%) on the mixed batch. These are included in
the totals, not additional savings. The fourteen warm small graphs fall
342,991 → 83,081 palette calls. Detailed mixed costs:

| Graph | Previous palette calls | New total | Prefix preparation | Prefix application | New / reused prefixes |
|---|---:|---:|---:|---:|---:|
| cf001 | 14,431 | 15,212 | 11,698 | 370 | 30 / 0 |
| cf004 | 16,803 | 7,877 | 4,435 | 473 | 6 / 30 |
| cf017 | 33,748 | 21,676 | 16,332 | 896 | 18 / 36 |
| cf023 | 44,259 | 17,161 | 10,855 | 1,139 | 9 / 54 |
| cf139 | 37,212 | 5,673 | 0 | 975 | 0 / 57 |
| cf182 | 44,126 | 6,294 | 0 | 1,136 | 0 / 63 |

The first graph pays 781 extra palette calls. Only newly encountered lengths
need subsequent preparation. Preparation/application are subcounts of the
new total; remaining calls include transport, current-color observations and
the exact implication/disjunction clause interface. The small batch builds
54 prefixes and reuses 609; the mixed batch builds 63 and reuses 240.

Final reserved slots are 1,068,064 small (+217), 1,576,387 mixed (-4,269).
Peak RSS is 319 / 422 MiB for small/mixed windows and 804 MiB for small full
pruning. The final producer CPU measurements were 7.78 / 19.13 seconds for
windows and 9.90 seconds for small full pruning; concurrent load varies, so
no host-time speedup is claimed. An earlier unbatched prototype retained all
generic intervals: it exported 903 fewer small-window steps and 3,625 fewer
small-full steps, but generated 38,275 more calls and retained 135 more slots.
The retained batch version also saves 394 mixed-window steps versus that
prototype. This small tradeoff is recorded rather than presenting every
component of the refinement as a certificate saving.

`MM4CT_PALETTE_COMPILE=0` selects the old implementation. The repeated-graph
regression requires the default to improve generated calls, exported steps
and bytes versus that control. It also verifies that repeated compilers build
no new prefixes after their predecessors have been destroyed. Completed tests:

- `test-four-color-template-sharing.py`: 17 modes, repeated graphs, exact
  challenge hashes, cache controls and full/window exports, both checkers.
- `test-four-color-semantic-input.py`: cf001/cf004/cf219, arbitrary X/Y color
  data, exact clauses, candidate consumers, corrupted prefix rejection and
  unchanged fixed assumption inventories, both checkers.
- `test-four-color-prefix.py`: saved-prefix versus fresh byte-identical proof,
  both checkers, altered/incompatible prefix rejection.
- The small and mixed bounded audits above: unchanged challenge hashes and
  415 fixed admissions, both checkers. No full catalog run was attempted.

Reports: `build/four-color/palette-prefix-comparison.json`,
`palette-prefix-small-retained/results.json`,
`palette-prefix-mixed-retained/results.json`. All audit certificates were
deleted after checking. Workspace remains 2.9 GB. The server run is unaffected.
Candidate 2 was dropped at the user's request; candidate 4 remains a possible
future study, not an implemented or measured additional saving.

### Deferred targets

The refreshed audit above identifies a concrete structural target: the dense
pair/adjacency scan in the coloring entry point. Avoid unrelated structural
redesign or broader SAT search without similar consumer measurements.
Any later catalog-wide estimate must account
for shared preparation once, changed symbol/slot widths and final
unavoidability assembly; the trial objectives above cannot supply that estimate.

## Baseline audit verification and reproduction

All four batch/export combinations passed both checkers. Producer runs took
3–6 seconds here. Windowed peak RSS was 238–294 MiB; full pruning used
768–927 MiB. Time is secondary on the currently loaded machine.
The additional seed-DAG instrumentation preserved both challenge and proof
hashes exactly for the cf017 → cf023 windowed run. No proof algorithm,
assumption, or challenge changed in this audit.

The runner retains reports/logs and removes dumps/certificates after checking:

```
python3 prover/four-color/experiment/phase-audit.py \
  --input-root PATH_TO_EXISTING_INPUTS \
  --configurations cf017 cf023 \
  --output build/four-color/NEW_AUDIT
```

Defaults: full and 262,144-step windowed export, 30 seconds / 2 GiB /
12 million generated calls per producer. It does not generate colorings or
invoke a SAT solver. Use a fresh output directory.

Reports: `build/four-color/remaining-shared-cost/results.json`,
`remaining-seed-cost/results.json`, `remaining-larger-cost/results.json`,
and `remaining-larger-full/results.json` (the last three under the same
`build/four-color/` root). Workspace remains 2.8 GB; no audit certificates
are retained. The ongoing server run need not be interrupted.
