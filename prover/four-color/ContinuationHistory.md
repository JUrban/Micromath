## M4.12a completed (2026-11-27)

The combined incidence exhaustion, reverse decoded edge inclusion and the two
native encoding-soundness implications are now ordinary finitary proofs.
Six new named results; no new admissions or consumer-layout changes. Fresh
costs and native test coverage are in EncodingSemantics.md's completion section.
Final report: m412a-provider-verify; six-result report: m412a-final-verify.

The decisive interface was six actual semantic sets with injective image maps
and disjoint-union cardinality, followed by the existing proper-subset theorem.
No recursive check trace or per-input induction was introduced. The shared
background cost is about 1.15M exported steps for dense or 0.98M for indexed
from bare axioms, including prerequisites; these overlapping totals are not
per-graph costs. Native specialization uses the same theorem shape as before.

The managed fresh/reuse loop and independent checker exposed an alias-order
bug in row extraction; the native regression exposed a folded-predicate leak
into a general cardinal recipe. Both were fixed locally with proved conversions
and explicit scopes. Bounded profile diagnostics were added to the standalone
native wrapper because its previous failure omitted the active builder chain.
The full 466-result suite and full catalog coloring run were not executed.
No protected files changed; token usage unmeasured.

## M4.12a incidence and uniqueness continuation (2026-11-27)

Seventeen new ordinary finitary results are independently checked, including
fresh/reuse. See EncodingSemantics.md#incidence-and-uniqueness-continuation for
all costs and the exact still-open combined incidence argument. Successful
continuation adds 385,510 generated /243,689 exported /3,145,437 bytes and
3.353 CPU seconds. Fresh/reuse report: m412a-incidence-verify; existing unordered
graph regression: m412a-graph-regression. No admission was removed this turn;
encoding-soundness is still open. Workspace ~3 GB, no full coloring run.

The useful workflow was a single shared proof for ordered/unordered adjacency,
and a single neighbor/cross dependent-position counting proof. Binder-aware
set membership preserved pair shape. Fixes were scoped named/raw graph views
and a C expression-lifetime issue; none required stronger assumptions or larger
normalization budgets. Token usage was not measured.

# Archived four-color continuation entries

Historical notes, not the current task. See [Current.md](Current.md).

2026-11-27 M4.12a compact fields and counting progressed; exhaustion still open.

Ten further checked consumers establish group occurrence cardinality,
neighbor/cross-position cardinality, decoded vertex coverage and edge
containment, boundary-position injection, dense/indexed contract endpoint
bounds and compact contract transport. All fourteen M4.12a results pass
continuation/fresh/reuse with both checkers (`m412a-progress`). Beyond M4.11,
the chain costs 704,877 calls / 451,732 steps / 5,868,454 bytes, 4.73 CPU seconds;
the ten additions cost 392,577 / 268,621 / 3,473,586, respectively.

The general cardinal library now counts dependent finite position families;
its fresh/reuse tests pass independently. `cardinal_subsingleton_members`
shares the cardinal-one argument and avoids zero/one case splitting in group
injectivity. `set_image_upair` handles unordered endpoint transport.

The proof exposed missing primitive-iunion cases in object evaluation and
binder matching. Added them using existing proved context and membership
laws, with two FOL regressions. The coordinate suite and all 166 ordinary
native structural schemas plus their specialization tests pass. Profiles and
bounded mismatch reports localized named/raw alias conversions; gdb was
unavailable under ptrace restrictions. No new admissions, no native layout
changes, no full coloring run; workspace about 3 GB. Incidence uniqueness
across the three categories, exhaustion and final encoding assembly remain
unproved. See EncodingSemantics.md for the exact outstanding contracts.

2026-11-27 M4.12a structural half completed; compact encoding remains open.

Twelve new challenges prove both complete structural soundness implications,
their graph/ring/contract identifications, face-label invariance, adjacency
fiber counting, compact names injectivity and the compact ring equation.
The native compiler now fetches the proved structural soundness provider;
its dense/indexed metadata keys are distinct. No new admission was added.
The separate encoding-soundness implication still needs vertex/category
coverage, disjointness, degree-sum exhaustion and contract transport.

`build/proof-dev/m412a-final/report.json` checks continuation, fresh finitary
construction and reuse with both checkers. Beyond the rebuilt M4.11 state:
312,300 generated calls, 183,111 exported steps, 2,394,871 bytes, 1.21 CPU
seconds. The full 433-challenge finitary suite passes. The isolated native
library now proves 166 schemas, with no experimental admissions, and both
checkers accept its 2,312,190-step / 23,417,272-byte certificate.

Fresh checks exposed lazy recursion preparation under graph folds. Native
schema integration exposed named length/count aliases absent from standalone
theory builds. Prerequisite preparation and narrow proved alias conversions
fixed these; no broad unfolding or validation relaxation was needed. Failure
messages in the finitary suite now include the challenge name. Managed output
retention kept the workspace near 3 GB; no full coloring computation was run.

2026-11-27 M4.11 completed.

Both original dense/indexed checks now imply `mapEmbeddable` and
`mapValidContract`. Fourteen further finitary challenges close radius,
endpoint identity, sparsity and triad obligations. `list_graph_snoc` is an
ordinary cached list recipe (2,880 generated calls); ring/endpoint orbit
injections share one implementation. No axioms, native certificate interfaces,
or semantic contracts were changed. The full structure-soundness admission
still awaits M4.12a's labeled encoding conclusions.

`build/proof-dev/m411-complete/report.json`: all four final implications pass
continuation, fresh finitary and saved-state reuse with both checkers.
`build/proof-dev/m411-chain/report.json`: the shared chain from finitary axioms
uses 2,049,640 generated calls, 1,186,425 exported steps and 13,154,632 bytes,
1.87 generation CPU seconds. This includes M4.10 and shared prerequisites;
it is not a per-graph computational cost. Individual fresh costs and exclusive
builder costs are in PatchSemantics.md. All 421 finitary challenges and the
raw/binder/normalization/stream regressions pass (`m411-complete-finitary.log`).

The managed runner and bounded mismatch diagnostics caught interface errors
without broad unfolding or larger budgets. `funImage`/`graphApply` need scoped
named/raw conversions; graph bodies need binder-preserving rebasing; the
`Tables.number` field is a normalization equality rather than naturalness.
Improved guarded-connective diagnostics expose the last class of mismatch.
Workspace stayed about 3 GB; no large computational jobs ran. Tokens unmeasured.

2026-11-27 M4.11 geometry milestone (stage remains incomplete).

23 ordinary finitary statements added: cycle bijections and indexed coordinates,
count/image and intersection/disjointness interfaces, table-cycle adapters,
plainness/connectedness, bridgelessness, simple rings, arities, and the combined
patch geometry. General cardinality-zero/one helpers live in the cardinal
library. Neither axioms nor native experimental certificates changed.

`build/proof-dev/m411-final-geometry/report.json`: fresh dense geometry
1,196,797 generated / 733,539 exported / 7,363,036 bytes / 0.599 CPU seconds;
indexed 1,212,115 / 720,489 / 7,232,068 / 0.608 seconds. The three-result
continuation chain from axioms (including intersection-disjointness) totals
1,523,704 generated / 902,430 exported / 9,575,561 bytes. Fresh, continuation,
reuse and both checkers passed. `m411-verify` separately verifies seven earlier
conclusions in those modes. Costs include mathematical library preparation;
they do not scale per diagram. The final geometry assembly takes about 1,200
calls. See PatchSemantics.md for unfinished radius, endpoint and contract work.

Scoped named/raw conversions were needed at the function-graph interface.
A first version of the cardinality-one helper tried to rewrite an expanded
existential; directly transporting the image of its bijection witness made the
argument simpler. Fixed successor bounds are prepared in one shared sequence.
No computational-trace soundness layer was introduced. All 407 finitary
challenges passed fresh/reused proofs, both checkers, and the existing raw,
binder, normalization and stream regressions (`build/four-color/m411-finitary.log`).
Workspace remained about 3 GB. Token use is unmeasured.

2026-11-27 M4.10 partial milestone: structural raw validity and connectedness.

Fifteen new finitary results checked in continuation, fresh construction and
saved-result reuse. `build/proof-dev/m410-verify/report.json`: 984,740 generated,
679,083 exported, 7,546,855 bytes, 1.36 CPU seconds for the continuation chain
from axioms. Own targets 225,464; named preparation 759,182; outside 94.
Preparation includes old theory and new helper recipes, not only old theory.
Full 373-statement suite passed with both checkers and no admissions; log
`build/four-color/m410-finitary.log`. No native computational interface changed.

Raw map validity uses finite function cancellation. Connectedness uses
membership-minimal rank in a closed component complement. Further proved
interfaces give orbit invariance, sequence reachability, representative
cardinality, singleton components, selected-index counting, and dense cycle
index reachability. See [StructuralSemantics.md](StructuralSemantics.md).
M4.10 is not complete: the native orbit witnesses must still instantiate those
semantic representative laws before the Euler equation can be closed.

Fresh checks and bounded mismatch diagnostics were useful for binder-aware
graph congruence, raw cycle-fold roundedness, and explicit named/raw equation
alignment. No generic evaluator or recursive checker soundness layer was added.
Workspace stayed about 3 GB. Token use was not measured.

2026-11-27 M3.9 weighted interval transport.

New `matching-weights.c` proves local chord translation for arbitrary port data
and a permutation of a natural interval, then lifts it through bounded raw
conjunction congruence. The slice need not lie within the original word's
domain: both sides observe the same totalized word. Graph conjugation requires
the local index and its mate in the permutation domain; these are proved.
Reverse-index offset invariance is direct additive cancellation.

`m3-weighted-transport` verifies fresh/continued/reuse with both checkers.
Fresh chord: 671,706 generated / 453,643 exported / 4,519,785 bytes,
0.373 CPU seconds; own target 13,969 calls.
Fresh product: 700,372 / 471,555 / 4,701,906 bytes,
0.399 CPU seconds; own target 3,700 calls.
Continued product after chord: 36,702 / 22,382 / 290,228 bytes.
Reuse is 6 generated / 4 exported / 40 bytes for each.
These are fixed library costs, not per-configuration applications; no native
schema changed, so the admission count remains five in the core experiment.
`make check-four-color-finitary` also passes: all 287 fresh/reused proofs,
both checkers, no admissions, binder/normalization/stream regressions;
log `build/four-color/m3-weighted-finitary.log`. Workspace remains 3.0 GB.

Workflow: the bounded mismatch diagnostic located one named/raw graph adapter
at once. Narrowly opening `functionGraph` and `graphApply` at that boundary
fixed it; integer arithmetic and the graph being relabeled remain folded.
The target/prerequisite report separates the small assembly from shared
recursion/cardinality preparation. No new automation or larger search budget
was needed. The first-factor theorem and M3.10–11 remain open.

2026-11-27 M3.9 semantic first-chord equations installed.

The partner iterator audit below is superseded. Proving its saturation and
accumulator soundness made the mathematics harder without reducing native
application costs. The compiler now uses `colorMatchingChoices`, the raw
disjunction of possible first chords with their inside/outside factors.
The old partner state/run definitions, seven iterator lemmas, obsolete
constructor challenges and `partner-iteration.c` were removed.

The new next-choice proof is a direct disjunction decomposition. Two head
splits expose the first candidate and the odd offset; the odd term vanishes
by parity. A pointwise semantic equality translates the remaining terms by
two ports. Function extensionality, list prefix/cons/concatenation, parity,
chord-row shift and reverse-interval cardinality laws justify that equality.
No execution invariant or proof of equivalence to the old iterator is used.

Fresh/continued/reuse reports, each checked by both kernels:

| Report | Fresh generated | Exported | Bytes |
|---|---:|---:|---:|
| `m3-semantic-suffix` | 676,761 | 459,966 | 4,583,922 |
| `m3-semantic-choice-shift2` | 759,912 | 498,001 | 4,969,042 |
| `m3-semantic-choice-next-final` | 839,227 | 539,567 | 5,394,998 |

These standalone costs include shared library prerequisites and must not be
summed. Next-choice target assembly owns 17,831 calls. Reuse is 6 generated
calls / 4 exported steps / 40 bytes. Fresh next-choice generation took
0.419 CPU seconds in the final report.

Controlled integrated two-wheel comparison: `m3-semantic-before2` ->
`m3-semantic-clean`. Generated 3,829,713 -> 3,831,700; exported 1,647,988 ->
1,630,456; bytes 16,708,876 -> 16,526,565; slots 647,253 -> 655,779.
Producer CPU 1.768 -> 1.804 seconds, peak RSS 417,480 -> 412,232 KiB.
Matching application own calls 1,877 -> 1,876; second-graph constructor
preparation stays zero. Both checkers pass; fixed core admissions remain 5.
This is not a full-catalog size estimate or removal of the first-factor axiom.

All 284 remaining finitary challenges pass fresh/reused proofs, both checkers
and binder/normalization/raw-stream tests (`m3-semantic-finitary2.log`). The
parity two-step proof exposed an existing unary-alias preparation-order bug;
both composition joins now prove their local view equality before transitivity.
The regression covers standalone definition construction and the populated
experimental compiler prefix. No ordinary axiom, kernel or independent checker
was modified. Workspace remains about 3.0 GB.

Workflow: the exact named consumer and bounded fresh runs worked well. The
remaining friction was small representation alignment (successor-zero,
normalized unary aliases, and explicit guards); none required a larger search
budget. Direct interval algebra reused the list/function/cardinality library.
The experimental batch script does not rebuild the producer: explicitly run
`make build/four-color/flip-certificate` before measuring changed compiler code.
An initial stale-binary comparison was rejected, not counted as evidence.

2026-11-27 M3.9 next-partner recurrence completed.

`color-matching-partner-next` proves the compiler's five-input equation with
arbitrary Boolean weights. It separates the first candidate chord from all
remaining odd partners. `nat-recursion-head` is reusable arithmetic/library
infrastructure. List tail length bounds prove decrease of the matching scan;
natural induction then proves saturation. A separate raw-OR homomorphism moves
the initial accumulated disjunction through the scan. The final assembly
uses these global facts and constructor equations; it does not enumerate ports
or revisit a concrete certificate. Malformed remaining lists are handled through
the ordinary toList convention, without a hidden list-typing assumption.

Representation audit prompted by the user's question: the matching factor
already has a semantic definition (raw finite join over noncrossing matchings).
The partner scan is an auxiliary evaluator. An indexed-sum replacement would
remove saturation but require prefix/suffix and reindexing algebra. No measured
benefit justified changing definitions or the optimized native equations.
The remaining factor-first proof still must connect this evaluator to M3.8's
matching decomposition; the iterator proof alone is not that graph theorem.

Reports: `build/proof-dev/m3-recursion-head2`, `m3-tail-decrease7`,
`m3-partner-decrease2`, `m3-partner-saturation`, `m3-partner-accumulate3`,
`m3-partner-last-step`, `m3-partner-next`. All pass fresh, continuation and saved
reuse with kernel and independent checking. The next-partner standalone proof
has 387,997 fresh generated calls / 265,468 exported steps / 2,614,609 bytes;
its assembly owns 4,889 calls. Saturation owns 6,822 calls. These numbers include
the shared recursion/list background when stated as total certificate sizes.

The integrated two-graph comparison is
`build/four-color/m3-next-shared3/summary.json` against `m3-partner-shared`:

| Measure | Before | After |
|---|---:|---:|
| Generated calls | 3,786,840 | 3,829,713 |
| Exported steps | 1,617,749 | 1,647,988 |
| Certificate bytes | 16,401,398 | 16,708,876 |
| Reserved slots | 642,808 | 647,253 |
| Core admissions | 6 | 5 |

Second-graph constructor preparation is zero. New shared generation used
4.376 CPU seconds, peak RSS 418,512 KiB; timings are observational under the
current machine load. Per-instance recurrence and polynomial evaluation code
are unchanged. The experiment still assumes factor-first, reflection and three
sufficient-flip rules; this is not a completed M3 or ordinary 4CT proof.

Regression checks: 280 finitary four-color challenges, 101 lists and 136
arithmetic challenges; cover/rejection integration passes. The arithmetic
inventory's exact count was updated for the new head-recursion theorem. Native
admission audits in the batch runner and exporter were updated to reject any
inventory other than the new exact counts. This caught stale expectations
during integration; no validation was bypassed. The explicit theorem shapes
and shared recursion helpers kept the complete next-partner assembly to one
successful fresh/continuation/reuse development run. Workspace 3.0 GB, no full
catalog run or large certificate export. The full sharing regression subsequently
passed (`m3-next-sharing5.log`): single and mirrored sources, raw/pruned/pipe
replay, zero repeated constructor preparation and manifest rejection. Separate
cf001 semantic imports pass for both sparse and dense structural views, with
14 and 13 exact fixed admissions. Their previously stale combined-count audit
now explains expected/actual counts on failure instead of a bare assertion.
The shared sparse exclusion prefix has 15 admissions (one occurrence-transport
schema in addition to semantic-candidate exclusion).

2026-11-27 M3.9 finite matching carrier and two native bases completed.
Finite powerset closure uses finite induction and the exact equation
`P(A union {x}) = P(A) union image(P(A), b. b union {x})`. The equation has
no freshness requirement. Matching-set finiteness follows by finite product,
powerset and subset closure, without enumerating matchings. Membership in the
matching set is exactly the noncrossing-matching predicate. Empty function
properties, the empty matching set and an exact bounded-universal singleton
equation are reusable library results.

The raw singleton join gives the empty factor. The last-partner proof performs
one natural-recursion step, leaving all inside polynomials and raw Boolean
weights folded. These two native admissions are removed, leaving core **6**:
factor-first, partner-next, polynomial reflection and three sufficient-flip
rules. Sparse semantic prefix **16**. No new assumptions were introduced.

Standalone finitary verification (all fresh/continuation/reuse, both checkers):

| Result | Fresh generated | Fresh exported | Bytes | Target-owned calls |
| --- | ---: | ---: | ---: | ---: |
| finite powerset | 545,425 | 384,533 | 3,817,954 | 2,148 |
| finite matching set | 611,468 | 425,128 | 4,230,924 | 825 |
| matching-set membership | 34,379 | 23,570 | 219,941 | 3,094 |
| empty matching | 37,104 | 26,526 | 248,496 | 1,282 |
| empty matching set | 54,990 | 38,621 | 361,632 | 1,228 |
| raw singleton fold | 598,281 | 411,882 | 4,100,447 | see profile |
| empty matching factor | 672,437 | 440,616 | 4,389,654 | 559 |
| last matching partner | 314,728 | 214,156 | 2,093,269 | 1,138 |

Do not sum the standalone certificates: they share substantial preparation.
Reports: `m3-finite-powerset2`, `m3-matching-set`, `m3-factor-empty4`,
`m3-fold-singleton3`, `m3-partner-last2` in `build/proof-dev`.
The continued empty matching/set/factor chain took 0.542 CPU seconds; the
standalone last-partner continuation took 0.167 CPU seconds. Saved theorem
reuse needs four exported steps. `m3-singleton-integration` also verifies the
singleton law with the previous upper-bound/image/union/product algebra.

Controlled two-graph compiler comparison:

| Native constructors | Generated | Exported | Bytes |
| --- | ---: | ---: | ---: |
| Before (8 admissions) | 3,745,070 | 1,597,445 | 16,194,510 |
| Empty factor proved (7) | 3,780,232 | 1,616,272 | 16,386,296 |
| Last partner proved (6) | 3,786,840 | 1,617,749 | 16,401,398 |

Final run: `build/four-color/m3-partner-shared/summary.json`, 3.163 CPU seconds,
344,060 KiB peak RSS, 642,808 reported slots. Constructor preparation is
2,618,319 calls on graph one and zero on graph two. Application shapes are
unchanged. The extra 20,304 steps / 206,888 bytes are shared background, not a
new charge per matching or coloring. The preliminary `m3-factor-shared` used
the old binary and is only a baseline; `m3-factor-shared3` is the rebuilt
empty-factor measurement.

Regressions: 272 finitary four-color challenges (both checkers), 99 list
challenges (fresh/continuation/reuse, both checkers), 84 cardinality milestones
(fresh from recursion, continuation and saved reuse), cover rejection and
cross-graph/raw/pruned/pipe sharing tests. Logs:
`build/four-color/m3-finite-fold-{finitary2,lists,covers,sharing}.log` and
`m3-finite-powerset-cardinals.log`. Workspace 2.9 GB. No full catalog replay.

Workflow friction was localized to exact interface orientation: the existing
singleton helper only supplied an implication, and an empty-quantifier recipe
returned an application theorem rather than a kernel equation. The new exact
singleton equation is reusable; explicit `proof_equation` conversions fix the
other boundary. Bounded diagnostics found both without broad unfolding.
The proof runner also caught the newly added challenge inventory's ordering
and the last-partner display arity; both are corrected. No speculative tooling
was needed. The remaining next-partner proof must account for the iterator's
extra budget after consuming two ports; use recursion splitting and the
fixed-point law rather than silently treating the budget as irrelevant.

2026-11-27 M3.9 raw weighted-fold algebra checked. `finiteOrFold` names the
existing natural disjunction over the choice enumeration. Its common-upper-bound
law, image reindexing, union, product and common-weight distribution are exact
raw Boolean equations; no argument rounds a weight to infer raw equality.
The Cartesian-product argument uses both bounds and explicit pair shape,
without enumerating matchings or requiring injectivity of image maps.

`m3-raw-finite-algebra`, all fresh/continued/reused and both checkers:

| Continued result | Generated | Exported | Bytes | CPU seconds |
| --- | ---: | ---: | ---: | ---: |
| natural join upper bound | 210,996 | 144,166 | 1,383,994 | 0.107 |
| finite join upper bound | 402,830 | 285,649 | 3,740,213 | 0.328 |
| finite image reindexing | 5,117 | 3,744 | 47,678 | 0.052 |
| finite union | 8,653 | 6,214 | 77,980 | 0.056 |
| natural common weight | 9,288 | 5,555 | 71,281 | 0.052 |
| finite common weight | 467 | 418 | 5,162 | 0.048 |
| finite Cartesian product | 96,816 | 65,162 | 849,816 | 0.102 |
| Total | 734,167 | 510,908 | 6,176,124 | 0.745 |

These are incremental certificates with shared background, not per-coloring
costs. Product's own fresh proof is 10,121 calls; its standalone certificate
has 450,553 steps / 4,493,334 bytes including prerequisites. Most of the
continued product increment prepares the existing finite-product cardinality
theorem. The two bounded-universal transport recipes live in logic/set algebra.

`color-matching-factor-fold` connects the literal raw factor recursion to this
interface. `m3-fold-matching-integration` checks it together with native coverage
cons/concat/definition and the two M3.8 reconstruction results: 1,090,266 generated
/ 527,928 exported / 6,381,418 bytes for that chain. A standalone factor view
exports 144,338 steps / 1,385,770 bytes including recursion preparation. No
compiler hot-path equation or admission count changes in this milestone.

Regression checks: all 98 list challenges (fresh/continuation/reuse, both
checkers), all 135 arithmetic challenges, 397 quantifier and 102 Boolean checks.
Logs are `build/four-color/m3-raw-fold-{lists,arithmetic,quant,boolean}.log`.
The final focused seven-law run also checks the small dependency-preparation
cleanup made after the full lists run. Workspace is 2.9 GB; no large experiment
or catalogue run was needed.

Workflow: bounded mismatch diagnostics localized a preparation-order bug in
integer multiplication's recursion-step proof. A successor expansion could use
an expanded `toInt` body while the original iteration retained its named body;
the proof now closes that small view before folding the old recursive call.
The product fresh run exercises exactly this order, and the arithmetic suite
checks the ordinary order. The factor view also needed unary preparation before
forming its exact lemma-store key. Neither issue required broad normalization,
larger proof-search budgets or new assumptions. The existing tools were enough.

M3.9 remains open: prove finiteness of the matching set, split the weighted
chord product on the two intervals, then derive the native factor/partner
recurrences. In particular finite powerset closure is a missing general
cardinal-library prerequisite, not a host-side fact. Core admissions remain 8;
sparse semantic prefix remains 18 from the previous integrated experiment.

2026-11-27 M3.8 completed; first M3.9 consumer integrated. The exact relabeled
matching round trip and paired reconstruction are ordinary finitary proofs.
General function conjugation round trips (both orientations) and restriction
union/full/singleton laws were added to the set/function library. Empty
intervals need no special matching enumeration.

`m3-reconstruction-complete2` checks fresh/continuation/reuse with both checkers:

| Continued result | Generated | Exported | Bytes |
| --- | ---: | ---: | ---: |
| matching-first-round-trip | 805,396 | 335,944 | 3,322,790 |
| matching-pair-reconstruction | 127,908 | 88,514 | 1,148,925 |
| Total | 933,304 | 424,458 | 4,471,715 |

Fresh standalone: round trip 810,863 calls / 335,944 steps / 3,322,790 bytes;
paired reconstruction 484,452 / 327,538 / 3,242,229. Their fresh target-owned
calls are 21,925 and 6,618. These inclusive background costs overlap. Every
saved-result reuse is four steps, six calls. The 262-challenge four-color and
set-theory regression suites passed at this milestone.

M3.9 adds raw list-OR empty/cons/concat by De Morgan duality and an indexed
fold view. `m3-raw-or-constructors3` checks all four fresh/continued/reused.
The direct move-coverage accumulator is identified with this fold once, then
the native empty/cons/concat/definition laws use it. The exhausted-partner
law already had a proof and now reaches the native compiler too. Thus five
fixed admissions disappear: **13 -> 8** core, **23 -> 18** sparse semantic.
M3.9 remains open for factor empty/first and partner last/next; polynomial
reflection and sufficient-flip rules remain M3.10/M3.11 work.

`m3-coverage4` (same fresh/continuation/reuse checks):

| Continued result | Generated | Exported | Bytes | CPU seconds |
| --- | ---: | ---: | ---: | ---: |
| coverage cons | 348,872 | 234,627 | 2,299,637 | 0.191 |
| coverage concat | 79,703 | 52,816 | 684,684 | 0.076 |
| cover definition | 430 | 312 | 4,048 | 0.033 |
| Total | 429,005 | 287,755 | 2,988,369 | 0.300 |

This includes global recursion/list preparation. Fresh concat is 420,084 calls /
277,311 steps / 2,733,170 bytes; it is not a per-family computation cost.
`m3-coverage-bases` checks both empty cases independently.

Controlled four-port core wheel, same witness and flags, before/after replacing
the five admissions (`m3-coverage-{before,after}.json`):

| Metric | Before | After |
| --- | ---: | ---: |
| Generated calls | 1,051,717 | 1,108,645 |
| Exported steps | 591,941 | 630,028 |
| Certificate bytes | 5,938,488 | 6,324,642 |
| Constructor preparation | 670,712 | 727,640 |
| Polynomial / coverage / rule calls | 2,156 / 954 / 823 | 2,156 / 954 / 823 |
| Direct coverage-concat calls | 18 | 18 |
| Generation seconds | 0.465 | 0.493 |

All extra calls are one-time preparation. New-prefix proofs pass both checkers;
the obsolete prefix is not interchangeable after admissions are removed.
Temporary binary artifacts were pruned after comparison.

Integrated two-graph wheel: `m3-coverage-shared3/summary.json`, **3,745,070 calls,
1,597,445 steps, 16,194,510 bytes**, 3.17 CPU seconds, 340,472 KiB peak RSS.
Second graph constructor preparation is zero. Both checkers pass. The full
sharing test additionally checks single/mirrored semantic sources, raw/pruned
and streamed exports and exact admission counts. All 265 finitary four-color
and 91 list challenges, and the cover/corrupted-witness suite, pass. Logs are
`build/four-color/m3-coverage-{finitary,lists,covers,sharing}.log`. Larger catalogue
tests were not run; their exact aggregate admission expectations were decreased
by five without changing validation predicates.

Workflow: fresh tests plus continuation exposed a cached intAdd body that
needed a narrow checked conversion, fixed in `sum_interval`. The raw OR bridge
similarly needs explicit wrapper closure, not indiscriminate recursive unfolding.
Native-shape validation caught these boundaries before experiment integration;
cross-graph reuse confirms the new mathematical work is shared. No new tooling
or speculative cache was needed. M3.9's remaining raw-weight algebra is a real
mathematical obligation: rounded existential equality alone cannot close it.
Workspace stayed around 3.0 GB; no catalogue-sized job ran.

2026-11-27 M3.8 partial milestone: relabeled first-chord decomposition and
original-label reconstruction are checked. M3.8 remains open for the composed
reconstruction from initial segments and the graph recovery identity. No
admissions were added/removed; the core experimental count stays 13.

Reusable graph union, matching union (explicit cross-block noncrossing),
separated/enclosed union, single chord, and forward natural shift all have
ordinary proofs. Set theory supplies ordinal-positive-tail and
ordinal-difference-separation. These are global lemmas, not generated proofs
per port, coloring, graph, or matching. Empty intervals are included.

`build/proof-dev/m3-decomposition-chain` checks each main consumer fresh,
continued and reused, with kernel and independent checker. The continuation
sequence is:

| Result | Generated | Exported | Bytes | CPU seconds |
| --- | ---: | ---: | ---: | ---: |
| matching-first-decomposition | 758,647 | 306,726 | 3,027,052 | 0.424 |
| matching-first-reconstruction | 118,714 | 81,085 | 1,052,737 | 0.116 |
| matching-shift-forward | 5,079 | 3,255 | 41,193 | 0.071 |
| Total | 882,440 | 391,066 | 4,120,982 | 0.611 |

These are consecutive certificates against saved states, not a newly exported
single optimized certificate. Fresh standalone reconstruction is 204,733
generated / 139,455 exported / 1,332,932 bytes; fresh decomposition is 763,528 /
306,726 / 3,027,052; fresh forward shift is 365,417 / 248,341 / 2,439,038.
Standalone costs overlap and must not be summed. Their own generated calls
are respectively 6,863 / 10,211 / 3,564. Saved-result reuse is four steps,
six calls, 40 bytes each.

Other fresh checked reports (shared costs included, overlapping):

| Result/report under build/proof-dev | Generated | Exported | Bytes |
| --- | ---: | ---: | ---: |
| ordinal-positive-tail / m3-positive-tail | 52,011 | 36,349 | 341,334 |
| ordinal-difference-separation / m3-ordinal-separation | 44,864 | 31,934 | 299,875 |
| graph-disjoint-union / m3-graph-union4 | 20,044 | 13,627 | 127,668 |
| graph-union-projections / m3-graph-union4 | 10,213 | 7,133 | 66,328 |
| matching-disjoint-union / m3-matching-union3 | 75,074 | 52,083 | 489,544 |
| matching-separated-union / m3-separated-union | 84,512 | 57,674 | 542,507 |
| matching-single-chord / m3-single-chord2 | 78,093 | 56,109 | 524,663 |
| matching-enclosed-union / m3-enclosed-union2 | 138,162 | 95,546 | 897,207 |

All 259 finitary four-color tests pass fresh/reused with both checkers, including
existing binder/normalization/stream checks. The full set-theory regression
passes, including continued recursion. Logs:
`build/four-color/m3-decomposition-{finitary,sets}.log`. Workspace 2.9 GB;
managed retention used, no catalog-sized workloads or new assumptions.

Friction: fresh composition exposed a preparation-order bug in M3.7 transport:
cached conjugation recipes can retain a named functionGraph instead of the raw
image graph. Explicit, checked endpoint alignment fixes it. Arithmetic and
quantified operations require binder-aware object congruence; direct ite
congruence wrongly attempts to descend into recursive iunion. The paired
existential must keep conjugate/shift/inverse/restriction folded. Smaller
raw-application aliases were handled by explicit local conversion rather than
unfolding larger graph definitions. No new general tooling was necessary:
fresh/reuse checks, bounded failure excerpts and profile ownership were useful.

The generated/exported gap is preparation, not all assembly: decomposition
builds the existing first-split odd-parity conclusion although it only consumes
the restrictions. The recurrence will also need admissible-partner reasoning;
decide whether to split that getter at its exact consumer boundary, rather
than adding a broad cache or optimizing every small helper now.

External goal-counter measurement (after initial source inspection, spanning
all edits, failed attempts and verification): 2,448,850 to 2,736,169,
delta 287,319. Source: get_goal.tokensUsed, recorded in the chain report's
tokens.json. It is external telemetry, not kernel cost.


2026-11-27 M3.7 complete: order-preserving matching transport and interval
relabeling. Core admissions remain 13. No new assumptions; ordinary finitary
proofs throughout. These are shared prerequisites for M3.8, not per-boundary
certificates and not yet used to remove the factor/partner admissions.

New general library: graphConjugate, its unconditional function/domain facts,
pointwise conjugation under injectivity, disjoint-union difference, and
naturalShift with exact interval range and order preservation. Invariance of
an arbitrary target mask is equivalent to invariance of its pullback; the
mask need not be contained in the carrier. The matching proof itself does not
need finiteness or ordinalness. Natural shifts normalize count and offset.

Fresh/continuation/reuse, both checkers (standalone costs overlap):
| Result/report under build/proof-dev | Fresh generated | Exported | Bytes |
| --- | ---: | ---: | ---: |
| Conjugation value (`m3-conjugate2`) | 26,531 | 19,252 | 179,056 |
| Conjugation domain (same report) | 15,810 | 11,052 | 102,299 |
| Conjugation function (same report) | 17,042 | 12,204 | 113,091 |
| Matching transport (`m3-matching-transport1`) | 72,664 | 50,884 | 476,361 |
| Mask transport (`m3-selection-transport3`) | 52,162 | 35,739 | 334,147 |
| Inverse transport (`m3-inverse-transport2`) | 95,990 | 67,750 | 633,887 |
| Natural shift (`m3-natural-shift2`, arithmetic) | 322,301 | 216,624 | 2,118,156 |
| Interval matching consumer (`m3-shift-transport2`) | 385,521 | 262,995 | 2,586,159 |

Interval matching generation: 0.184 CPU seconds fresh, 0.196 continuation.
Its wrapper owns 3,253 calls. Natural shift owns 15,106 in its standalone run;
matching transport 43,235, selection transport 22,329, inverse transport 18,838.
Most of the interval export is shared arithmetic/recursion preparation. No new
induction was needed: natural-add-interval and natural-add-membership already
supply the substantive arithmetic. Reuse is four exported steps/six calls.

Regressions: all 252 fresh/reused finitary four-color challenges with both
checkers, and all 135 arithmetic challenges with replay/continuation checks.
Logs: build/four-color/m3-transport-{finitary,arithmetic}.log. Arithmetic's
hard-coded expected count was stale for two earlier recursion results as well
as the new shift result; updated it without weakening any proof checks.
Workspace remains 2.9 GB. No catalog workloads or large proof dumps.

Workflow friction: raw application and explicit-unary aliases required narrow
checked alignment; direct ite congruence through a matching predicate reached
ctxComp, so carrier rewriting now correctly uses binder-aware object
congruence. Fresh verification caught both. The consumer contracts, existing
interval theorem search, and profile separation were useful; no new generic
workflow tool was needed. Next is M3.8, relabeled first-chord decomposition and
converse gluing, with endpoint/count identities still explicit obligations.


2026-11-27 M3.6 complete: positive-length semantic count rows proved and
integrated. Core admissions 37 -> 13; sparse semantic prefix 47 -> 23.
All 48 count rows and 24 predecessor rows now use ordinary theorem getters.
No new assumptions, changed hot endpoints, or per-word validity proofs.

Shared proof structure: normalized trace XOR, support-cons, one combined cons
view, XOR cancellation/target transport, natural successor cancellation,
72 fixed-head equations, one positive-head decomposition, and 24 native rows.
The impossible active-count branch exits before unnecessary size/XOR work.

Fresh/continuation/reuse and both checkers, under `build/proof-dev`:
| Result/report | Fresh generated | Exported | Bytes |
| --- | ---: | ---: | ---: |
| XOR target (`m3-xor-target1`) | 67,360 | 28,751 | 275,331 |
| Count cons components (`m3-count-cons3`) | 678,324 | 440,363 | 4,389,589 |
| All 72 fixed heads (`m3-count-heads2`) | 771,311 | 458,479 | 4,577,269 |
| Positive decomposition (`m3-count-positive2`) | 727,985 | 463,427 | 4,623,451 |
| All 24 native positive rows (`m3-count-positive-native2`) | 826,227 | 482,595 | 4,825,558 |
Standalone costs overlap. The native aggregate takes 0.3903 CPU seconds;
reuse is four exported steps/six calls/40 bytes. Exclusive builder costs:
72 fixed heads 71,165; positive decomposition 8,646; 24 native adapters 7,074;
cons components 909; XOR target 1,634. These are shared preparation.

Same individual-clause wheel: `build/four-color/m3-count-complete-individual`:
3,963,088 generated / 1,589,635 exported / 16,115,291 bytes. Previous zero-row
baseline: 3,768,667 / 1,537,401 / 15,575,581. Delta: +194,421 generated,
+52,234 exported, +539,710 bytes. Producer 1.630 CPU seconds, peak RSS
292,964 KiB, reserved slots 395,964. Count applications unchanged: 25 / 558
calls; sufficient-rule application 823, model-goodness application 93,
predecessor application 60. Fixed admission fingerprint 1264815660522695166.

Tests passed: all 245 fresh/reused finitary results (both checkers), individual
wheel, cross-graph sharing (including zero-call constructor reuse and raw/pruned
controls), prefix reload (byte-identical proof and corruption rejection), four
uniform extension shapes, and structural assembly with rejection controls.
Logs: `build/four-color/m3-count-complete-*.log`. No full catalog run.
Workspace 2.9 GB at milestone; managed reports may later be compacted.

Workflow: theorem cards, scoped folds and fresh checks were useful. Main friction
was legacy explicit-unary aliases and object evaluation crossing large named
function-image/select definitions; narrow folds and checked normalization laws
resolved these without widening global unfolding. Explicitly simplify selector
AND false before Boolean OR reasoning, avoiding irrelevant selector atoms.
Next consumer is M3.7, order-preserving matching transport; M3.7–M3.11 remain open.


2026-11-26 M3.6 semantic counters: shared components and all 24 zero-length
native rows proved and integrated. Core admissions 61 -> 37; sparse semantic
prefix 71 -> 47. Positive-length forms 2/3 (24 equations) remain admitted.
No new assumptions, concrete-coloring rewalks, or hot conversion steps.

Shared preparation added:
- bit-based XOR associativity, commutativity and zero, avoiding color triples;
- generic XOR prefix head theorem and bounded congruence, then trace XOR
  empty/cons/closedness;
- full-list filtered natural count, from the existing bounded prefix-rank
  theorem by dropping redundant intersections, and active-count empty/cons;
- one semantic zero-length characterization, specialized into native rows.

Fresh verified reports under `build/proof-dev` (both checkers and reuse):
| Result | Generated | Exported | Bytes | CPU seconds |
| --- | ---: | ---: | ---: | ---: |
| trace-XOR cons (`m3-trace-xor1`) | 401,103 | 246,033 | 2,421,604 | see report |
| trace-XOR closed (`m3-trace-closed3`) | 224,778 | 146,844 | 1,411,926 | 0.114 |
| full-list filter count (`m3-list-full-count2`) | 564,157 | 383,704 | 3,814,418 | 0.268 |
| active-count cons (`m3-active-count2`) | 565,931 | 384,843 | 3,823,151 | 0.253 |
| count zero length (`m3-count-zero4`) | 268,145 | 187,815 | 1,828,056 | 0.115 |
| all 24 zero rows (`m3-count-zero-native1`) | 377,557 | 254,581 | 2,504,702 | 0.174 |
These standalone costs overlap heavily in shared library preparation. The full
list-count adapter owns 3,709 calls, the semantic zero-length law 5,402, and
all 24 native adapters together 4,566. Reuse takes four exported steps/six calls.

Same individual-clause wheel, `build/four-color/m3-count-zero-individual2`:
3,768,667 generated / 1,537,401 exported / 15,575,581 bytes, compared to
3,761,331 / 1,535,009 / 15,551,107 before this removal. Thus +7,336 generated,
+2,392 exported and +24,474 bytes to remove 24 assumptions. Producer 2.003 CPU
seconds under concurrent testing (prior 1.52 is not a timing comparison),
286,560 KiB peak RSS, 385,333 retained slots. Count application remains
25 instances / 558 calls; sufficient-rule 823, model-goodness application 93,
predecessor 60. New core fingerprint: 4970074179623733410.

Validation: all 238 finitary four-color challenges, all 87 list laws, cross-graph sharing,
zero-call second-graph constructor preparation, prefix reload/byte-identical
fresh export, extension fixtures, and cover/corrupted-witness checks passed.
The matching/order laws themselves are not newly claimed proved. No full
catalog run. Workspace remained 2.9 GB.

Friction: the natural-recursion successor law exposes an older defining
membership-recursion node; explicitly closing that one wrapper avoids broad
unfolding. XOR congruence also needed explicit constant preparation for every
color digit (not merely fourColors). The native empty predicate is a named
alias of the length test, so Boolean simplification now uses the canonical
test and then a checked alias equation. The theorem card/diagnostic scopes and
fresh/continuation/reuse checks found these precisely. No additional workflow
tooling was necessary. Goal telemetry for this milestone: 1,827,966 ->
2,068,925 cumulative tokens (240,959; includes failed attempts/tooling),
recorded using `proof-dev.py tokens` on `m3-count-zero-native1`. This is external
M3 goal telemetry, not a kernel-cost estimate. Remaining count recurrences now have their expensive
component laws ready; support, XOR target transport, and selector assembly
are the next consumer obligations.

2026-11-26 M3.6 predecessor half completed and integrated: removed all 24
empty/concatenation/palette admissions. Core inventory 85 -> 61; sparse prefix
95 -> 71. Generic raw predecessor folds retain arbitrary Boolean goodness;
only the quantified interpretation rounds. Six palette tables are separated
using one differing projected output, then M3.5's compiled-run/action equation
supplies each palette move. The constructor consumer is ordinary `listConcat`,
not matching-code append. An initial adapter targeted the latter; it was removed
rather than adding a pointless conversion to the live compiler.

`build/proof-dev/m3-predecessors-verified/report.json` passed fresh,
continuation and saved-result reuse, both checkers. Standalone fresh exports:
- round: 172,637 steps / 1,678,693 bytes / 261,537 generated; 0.134 CPU seconds;
- cons: 249,156 / 2,451,157 / 370,214; 0.173 CPU seconds;
- append: 296,901 / 2,935,506 / 457,155; 0.219 CPU seconds;
- all eighteen palette rows: 1,253,993 / 12,668,692 / 2,537,752;
  1.118 CPU seconds. The actual palette wrappers own 3,720 calls, condition
  selection 15,344, table comparison 11,226; most work is shared prerequisites.
Reuse is four exported steps / six calls / forty bytes. The final fol helper
regression build rechecked palette fresh/reuse with identical costs:
`build/proof-dev/m3-predecessor-final/report.json`.

The same individual-clause wheel grew from 993,020 to 1,535,009 exported steps,
10,046,191 to 15,551,107 bytes, 1,829,710 to 3,761,331 generated calls. This
is new proved library preparation replacing assumptions. Hot sufficient-rule
application stays 823 calls, model-goodness application 93, predecessor 60;
no concrete-coloring proof rewalk was introduced. Producer 1.52 CPU seconds,
288,044 KiB peak RSS, 384,852 retained slots. Report:
`build/four-color/m3-predecessor-individual2/summary.json`.

Cross-graph reuse initially performed six unused view-definition calls before
looking up the native theorem. Lookup now precedes construction and reuse costs
zero calls. The shared recording test, prefix load (byte-identical fresh/loaded
certificates), extension graph variants, covers and corruption controls pass.
All 226 finitary four-color challenges and 86 list challenges pass both checkers;
list tests include fresh/continuation/reuse. Template-sharing controls also
pass. Direct-composition-only generated work is 73 calls above its legacy
control on cf001/cf004 with repeats, but exports 281 fewer steps / 3,810 fewer
bytes. Its regression compares the certificate benefit; the full default still
improves all three metrics over both controls. Full default: 5,686,921 generated,
2,529,242 exported / 33,748,232 bytes; windowed export 5,435,784 / 70,304,810.
These are a small repeated-graph fixture, not catalog estimates.

Workflow friction: a fixed predicate binder was lost in `fol_ite_argument`.
The helper now retains its binder signature, weakens via `ctxKeep`, and closes
rebasing back to its promised endpoints. Both fixed-binder positions are covered
in `test-fol` (196 checks). New raw conjunction laws are in the list library,
not a second four-color recursion implementation. The single-family plan tool
cannot attach list/cardinal theorem names to the four-color binary; those DAG
obligations remain linked contracts, with actual verification in their own
family reports. No manual proof status was inserted into the DAG. The count
half of M3.6 and M3.7–M3.11 remain open. Workspace 2.9 GB; no full catalog jobs.

2026-11-26 M3.5 completed: `color-mask-program-action` proves all eighteen
compiled program/semantic action equalities for arbitrary lists and masks.
New shared interfaces: compiler normalization and decomposition, 72 transition
rows, empty-mask tail equality, emit/advance, nonzero-color membership, exclusive
color tests, program empty/normalization and action normalization. The list
induction quantifies over the mask; its active transition applies the hypothesis
to the tail. No validity assumption or admitted semantic step is used.

Fresh/continuation/reuse, both checkers:
- `m3-program-rows3`: 491,066 exported / 4,907,512 bytes; 770,758 fresh calls.
- `m3-program-advance3`: 514,620 / 5,154,499 bytes; 823,599 fresh calls.
- `m3-program-emit2`: 546,318 / 5,473,514 bytes; 1,006,591 fresh calls.
- `m3-run-normal1`: 27,129 / 253,483 bytes; 40,591 fresh calls.
- `m3-program-action3`: 1,112,434 / 11,216,761 bytes; 2,263,146 fresh calls,
  1.102 CPU seconds. Continuation: 2,223,936 calls / 1.445 CPU seconds.
Reports are under `build/proof-dev`; these certificates share prerequisites,
so their sizes must not be summed. Reuse is four steps / six calls.

Fresh generated exclusive costs across the fixed families: the 18 run/action
induction builders 91,678; emit 216,126; advance 27,473; the 72 row builders
54,072; action normalization 40,972. These are once-per-theory costs, not work
per coloring. The raw semantic action recurrence remains the largest existing
preparation (about 970k inclusive calls, overlapping the other library costs).

The full finitary suite passed all 222 fresh/reused challenges and both checkers,
including binder, normalization and streaming tests. The uniform-extension
fixtures passed all graph shapes, reuse, admission counts and comparison
controls. Same individual-clause wheel as the previous milestone:
1,829,710 generated (21 fewer), 993,020 exported and 10,046,191 bytes (unchanged).
The separate family-clause wheel checks too: 1,914,026 generated / 1,040,565
exported / 10,531,049 bytes; it is a different SAT input and is not a regression
against the individual-clause baseline. Core admissions remain 85.

Workflow: fixed-row views made emit/advance straightforward; the final
induction passed on its first mathematical run. Fresh checks caught a unary
length alias captured before prerequisite preparation, while explicit endpoint
alignment resolved the normalized tail alias. Both were representation issues,
not missing mathematics. Prerequisites now load before expected shapes are
captured. No generic unfolding-budget increase or expensive catalog job.
Workspace remained 2.9 GB.

2026-11-26 M3.5 constructors integrated: removed all 54 mask-program constructor
admissions, preserving the native empty/bit application endpoints. Core fixed
inventory is now 85, sparse semantic 95 (reflected 96, dense 94). The full
server inventory was not regenerated. The semantic run/action theorem is still
open; these constructor proofs do not substitute for it.

The reverse-index last/step/bound equations use natural filtered counts and
finite proper-subset cardinality. The generic cons proof applies the existing
natural-recursion congruence to the first n steps, then exposes the last step.
It owns 5,711 fresh calls, once for arbitrary templates; there are no eighteen
separate inductions. The new reusable `natural-filter-successor` theorem lives
in the cardinal library and `set_difference_self` in set algebra. Named
prerequisites of the three reverse-index getters were narrowed so the zero case
does not prepare finite proper-subset cardinality.

Fresh/continuation/reuse, with both checkers:
- `build/proof-dev/m3-reverse-index6/report.json`: all three index laws.
- `build/proof-dev/m3-program-cons3/report.json`: 664,205 fresh calls,
  453,488 exported steps, 4,520,370 bytes, 0.302 CPU seconds.
- `build/proof-dev/m3-program-bits2/report.json`: all 36 native bit equations,
  685,915 fresh calls, 459,605 exported steps, 4,582,808 bytes, 0.332 CPU seconds.
  Each reused challenge exports four steps / six calls / 40 bytes.
These standalone counts include overlapping recursion/cardinality preparation;
do not add them as independent contributions to a full proof.

Integrated wheel (`build/four-color/m3-program-wheel/summary.json`) versus the
M3.3 wheel: generated 1,784,986 -> 1,829,731; exported 1,004,932 -> 993,020;
bytes 10,158,988 -> 10,046,191. Constructor preparation is now 451,641 calls
(previously 81,876); it also prepares library facts formerly charged to the
later semantic-model preparation. The hot mask application costs are identical:
two empty applications take four calls; five cons applications take 63 calls.
Cross-graph tests verify zero constructor preparation after the first graph.

All 213 finitary results passed the full fresh/reuse regression with both
checkers and binder/normalization/stream tests. Covers (including corrupted
witness rejection), shared graphs, prefix reload/fresh identity, uniform
extension and structural assembly passed. Fixed-count audits were updated by
exactly 54; tests explicitly reject either removed program admission name.
Template-sharing controls also pass. With four small graph instances, native
sharing saves 2,224 generated calls. Whole-proof pruning exports 1,855,660 steps /
24,804,722 bytes versus 1,856,803 / 24,820,352 with native sharing disabled.
Windowed pruning instead retains 229 extra steps / 1,796 extra bytes after the
constructor-library work moves window boundaries (3,413,358 versus 3,413,129).
The performance test now includes a fully pruned disabled control for the net
certificate comparison, while preserving generated-call, cache lifetime,
shadow identity and both-checker assertions for the windowed runs. This is not
a claimed improvement in the windowed certificate size.

Workflow: theorem cards and the existing recurrence-congruence consumer made
the proof direct. One failed attempt used pointwise equality congruence for
graphApply; binder-aware object congruence fixed it without new mathematics.
Another attempted to let the matcher simplify fixed ite flags; four explicit
row selections replaced that unnecessary matching task. No new assumptions,
full-catalog jobs or large dumps; workspace approximately 3 GB.

2026-11-26 M3.4 completed: the eighteen semantic cons action equations passed
fresh/continuation/reuse and both checkers; the full finitary suite passed all
207 results. `build/proof-dev/m3-action-cons3/report.json`: 838,535 exported /
8,423,905 bytes; 1,544,879 continuation calls (947,977 target, 596,892 named
preparation, 10 outside), 1,553,696 fresh calls, 0.760 fresh CPU seconds.
Reuse: 4 steps / 6 calls / 40 bytes. No input-validity assumption or new axiom.
Body and tail proof scopes now identify the cost of this fixed preparation.
Conditional transport through set successor/cons uses binder-aware object
congruence; trying the pointwise-only helper had correctly failed on upair.
Rounded selection values use `logic_round_result` directly rather than asking
the matcher to unfold a roundBool/ite spelling mismatch. These were interface
fixes; neither required more search or a mathematical case split.

M3.5 started with the eighteen empty-mask program equations, each behind an
exact named getter. `build/proof-dev/m3-program-empty2/report.json`: 107,824
exported / 1,018,536 bytes, 151,483 fresh calls, 0.068 CPU seconds, checked
fresh/continuation/reuse. These standalone costs overlap M3.4's library
preparation and must not be summed as a full certificate estimate. Remaining
compiler admission inventory is unchanged until the constructor family is
migrated. Workspace 2.9 GB; no full catalog job or large export was run.

2026-11-26 M3.4 preparation: shared selected-prefix count/rank interfaces and
semantic action bases checked; cons action recurrence remains unproved.

| Consumer | Fresh generated | Exported steps | Bytes |
|---|---:|---:|---:|
| list-prefix-rank-cons | 563,130 | 383,107 | 3,808,379 |
| all eighteen empty action laws | 31,312 | 20,733 | 193,506 |
| all eighteen action shape laws | 39,008 | 26,250 | 244,731 |

Each passed fresh, continuation and saved-result reuse with both checkers.
Standalone costs overlap through shared library prerequisites; do not sum them
as a combined proof. The action-base continuation chain costs 46,464 generated /
31,515 exported / 293,390 bytes. The rank wrapper owns 1,966 calls.
Full regressions passed all 81 list laws (fresh/continuation/reuse) and 206
four-color finitary laws (fresh/reuse plus raw/binder/stream coverage), both
checkers, without experimental admissions. Workspace remains 2.9 GB.
Reports: `build/proof-dev/m3-list-rank/report.json`,
`build/proof-dev/m3-action-bases3/report.json`. No assumptions added or removed.

Workflow friction was concrete: arbitrary predicate bodies need function-data
fold scopes in selection transport; defined length aliases need checked endpoint
alignment. An unconditional action-definition rewrite initially went through
conditional equality congruence, requesting irrelevant ite propagation through
context composition. Direct kernel congruence fixes that and avoids the detour.
The count induction now retains its finiteness conclusion as a named shared
result rather than discarding and reproving it. No generic unfolding budgets
were increased. The next proof should use these interfaces directly, not add
another counting theory.


2026-11-26 M3.3: fourteen mask/code/list/port native constructor admissions
replaced by ordinary finitary proofs, built once during recording and fetched
across graphs. Core inventory 139, sparse semantic inventory 149; full-server
inventory not regenerated. All 79 list challenges passed fresh/continuation/
reuse and both checkers. New mathematical consumer reports (same finitary
base, shared prerequisites included in standalone counts):

| Consumer | Exported steps | Generated calls | Bytes |
|---|---:|---:|---:|
| mask-port cons, continuation | 240,261 | 348,654 | 2,356,726 |
| mask-port cons, fresh | 240,261 | 353,388 | 2,356,726 |
| mask-port cons, reuse | 4 | 6 | 40 |
| integrated wheel | 1,004,932 | 1,784,986 | 10,158,988 |

The mask-port builder owns 4,647 calls; its prerequisite work must not be
attributed to a single port instance. Native preparation of all fourteen
constructors in the wheel is 81,876 calls, shared once; the repeated-graph test
asserts zero calls. Wheel generation 0.87 s; producer CPU 0.93 s; peak RSS
191,452 KiB. Report: `build/four-color/m3-mask-wheel/summary.json`.
Ordinary reports: `build/proof-dev/m3-code-append/report.json`,
`m3-row-shift3`, `m3-mask-constructors`, `m3-tail-bounded2`, `m3-graph-cons3`,
`m3-mask-ports4` under the same managed tree (older artifacts may be retired).
Fresh/loaded prefix certificates are byte-identical. Extension, cross-graph
sharing, covers (including missing-mask and corrupted-interior rejection), and
prefix regression tests passed both checkers. No full-catalog computation.

The principal friction was named/raw function and projection aliases after
unary-law registration, not the mathematics. Explicit alignment at native
getter boundaries preserves the hot loop. Integration also exercised the
optional admitted-rule comparison path, finding two older cardinal predicate
alias mismatches; the consumer now aligns inverse-injection and restricted
function-domain premises before composition. No theorem assumptions changed
in those fixes. Function-graph cons and bounded-tail lookup now belong to lists;
general graph congruence belongs to set functions. Debugging used bounded
mismatch excerpts and an exit backtrace (ptrace was unavailable), without
increasing unfolding budgets. Workspace remained 2.9 GB.

2026-11-26 full computational gate: the user reports completion through stage
10 and final assembly, extraction and checking of the full certificate against
the experimental prefix. The server inventory has 613 distinct fixed
assumptions. This closes the pending full-run gate on that reported evidence,
not their mathematical proofs. Next work is proving those interfaces and
integration/re-export from ordinary axioms. See
[MathematicalDebt.md](MathematicalDebt.md) for counts and difficulty. Artifacts
remain on the server; no full proof was rerun locally. The older status entries
below record earlier development stages.

2026-11-26 degree-7 crash: the server's own addr2line resolves the repeated
frames to DirectGround run/program/use_law and the generic prefix-fold step.
Stack limit was 8 MiB. Replaced deep accumulator recursion with bottom-up
cache scheduling; bit-comparison short-circuit scans are excluded. No changed
definitions, assumptions, or checkpoint formats. Matched length-128 regression:
both paths 5,640 benchmark calls / 2,928,285 total raw steps / 36,338,782 bytes.
Old length-4096 path exceeds depth 512; fixed path passes on an 8 MiB stack,
3,102,877 raw steps / 38,822,750 bytes, both checkers. Three outcomes tested:
Boolean true, Boolean false, and natural count. Temporary proofs removed;
report build/four-color/fold-stack-regression.json. Full degree-7 probe was
limited to 20 seconds and did not reach proof export; no full-degree claim.
Next consumer gate: resume server stage 5 and complete degree 7 (then 8..11).
Commands and caveats in ServerRun.md; test: make check-four-color-fold-stack.
Checkpoint regression also passes when creating the saved prefix with the old
recursive schedule and resuming with the iterative schedule, with fact-cache
sizes 0/4096/262144; both checkers replay the whole stream in each case.

2026-11-25 fresh-clone launch support: `server-run.py --check-inputs` reports
missing reference files, degree archives, tools, run manifests and all 633
cache entries before search/replay. It checks presence/sizes, not proof validity;
normal hash verification is unchanged. `--input-cache` can use the old checkout
without copying it; `--checkpoint-dir` relocates a saved journal. CLI wrappers
report the cause once with a bounded native log tail; full Python diagnostics
are saved in an existing run's `error-details.txt` or enabled by `MM4CT_DEBUG=1`.
Exact copy/rebuild commands and reusable-file inventory are in ServerRun.md.
Regression: `make check-four-color-server-setup`, input-cache and FIFO lifecycle
tests. No full-server proof launched or certificate-cost change claimed.

2026-11-25 server restart support: the reported 55,480,606,720-byte run ended
with producer SIGSEGV (-11), after two presentation reports; checker SIGKILLs
were runner cleanup. The original fault is **not diagnosed or claimed fixed**.
Producer now logs the degree before starting it and has a best-effort alternate
stack crash backtrace. Next server run should use `--checkpoints`; subsequent
retries use `--resume-run`. See ServerRun.md for exact commands and disk costs.
Stages: all coloring, reflection, cap, then degrees 5..11. No per-graph restart.
Private kernel/registry/lemma/export-map checkpoints retain named results and
definition lookup names; compressed proof frames are journaled durably. Both
unchanged checkers replay from the original prefix, never from an assumed
checkpoint. Input/prefix/state/frame hashes and an exclusive journal lock guard
reuse. Latest two states retained; all committed proof frames remain necessary.

Bounded verification: interruption/resume after coloring with fact caches
disabled/4096/262144; changed identity/corrupt state rejected. Live nine-graph
integration interrupted after cap and degree 5, then independently checked to
the conditional final assembly (degrees 6..11 still explicit hypotheses).
Resumed total: 11,542,277 generated calls, 10,224,708 exported steps,
144,926,051 bytes; noncheckpoint control: 11,567,069 / 10,229,109 /
144,970,965, identical challenge hash. Final restart generated only 1,240 calls;
that is **not** the total proof cost. Report: checkpoint-comparison.json in
build/four-color. Checkpoint tests caught prepared-but-unproved coloring roots
outliving their owners; destruction now handles that path. Full server replay
and its original segfault remain the next consumer obligation. Kernel,
implementations and axioms unchanged.

2026-11-25 refreshed candidate 3 retained: palette prefixes are compiled with
free order/coloring, shared across graphs, and instantiated together with
checked vertex reads. Only complete prefix theorems survive; temporary interval
proofs are released. No new assumptions/definitions; exact SAT clauses, prepared
inputs, LRAT IDs and challenge hashes unchanged. `MM4CT_PALETTE_COMPILE=0` is the
old direct-interval control. Fifteen small graphs: 5,636,932 → 5,415,584 window
steps (3.93% saved), 78,430,664 → 75,447,065 bytes; full pruning 4,557,291 →
4,391,097 steps. Mixed six: 8,172,476 → 8,071,948 window steps (1.23%),
116,493,331 → 115,146,730 bytes. All preparation included; palette generation
357,520 → 98,291 / 190,579 → 73,893 calls respectively. Both checkers,
repeat/destruction, arbitrary X/Y colors, wrong-prefix rejection, full/window
and saved-prefix/fresh replay pass. See RemainingCosts.md experiment 10 and
`build/four-color/palette-prefix-comparison.json`. Workspace remains 2.9 GB;
no large certificates retained. Mask factoring was dropped at the user's
request; do not resume it as the next task.

2026-11-25 refreshed candidate 2 tested: mask-dependent branch factoring did
not reduce certificates. A packed three-child combiner adds 2.17% mixed window
steps; three separate guards add 0.52% mixed / 0.55% small window steps, and
0.42% small full-pruning steps, despite slightly fewer generated calls. Both
checkers pass; fixed admissions stay 415. All folding and witness work counted.
Removed both prototypes; sparse validation (experiment 8) remains the default.
No complete materialized-mask bridge was implemented, so this is not a claim
that all mask factoring must fail. See RemainingCosts.md, experiment 9, and
`build/four-color/mask-factoring-comparison/summary.json`. Next proposed bounded
trial is palette-prefix compilation (candidate 3). No large artifacts retained.

2026-11-25 sparse coloring validation retained (refreshed candidate 1).
The coloring path now proposes and kernel-checks both sparse incidence
directions, then applies the pre-existing sparse-to-dense soundness interface.
Existing prepared inputs and final semantic exclusion are unchanged; the
experimental prefix gains that one existing fixed mathematical assumption
(415 total, no generated admissions). `MM4CT_COLOR_SPARSE=0` is the dense control.
Fifteen small graphs: 6,149,780 → 5,636,932 window steps (8.34% saved),
85,800,243 → 78,430,664 bytes. Full: 5,020,867 → 4,557,291 steps.
Mixed six graphs: 8,449,086 → 8,172,476 steps; 120,478,234 → 116,493,331 bytes.
Both checkers, repeat/reload/full/window, semantic/reflection/bound consumers
and malformed neighbor/ring/encoding cases pass. Also fixed pending-schema
ownership exposed by non-semantic assembly. All preparation is included;
slot counts fall, timing varies with machine load. See RemainingCosts.md,
experiment 8 and `build/four-color/sparse-color-comparison.json`.
Next candidate: allowed-color-mask factoring, if requested. Prepared inputs
remain reusable, but rebuild the prefix for sparse mode. Leave the ongoing
server run alone; workspace remains below 5 GB.

2026-11-25 refreshed optimization priorities: graph symmetry dropped at the
user's request. Fifteen small graphs cost 7,621,337 generated / 6,149,780 window
steps (85,800,243 bytes); full pruning gives 5,020,867 steps. Non-color work is
51.7% of the fourteen warm graphs, versus 10–14% on cf023/cf182. First inspect
routing coloring validation through the existing sparse/indexed neighborhood
interface: dense pair/adjacency scans cost 554,505 calls across those fourteen
small graphs. Next investigate allowed-color-mask factoring in compatibility
compilation, then palette prefix compilation (beware exact clause association).
Extra exact cross-graph extension caching has little measured overlap: 16,302
calls in the six-graph batch, 81,072 in the small batch. Optional shadow profiling
preserves proof/challenge hashes; both checkers pass. Detailed costs, caveats and
next experiments: RemainingCosts.md, “Refreshed costs and next candidates”.
Full-pruning mixed audit exceeded its 2 GiB cap; no expensive retry needed.
Window runs stay below 450 MiB RSS; workspace 2.9 GB. Do not touch the server run.

2026-11-25 full catalog graph-symmetry census: 565/633 graphs have no
nonidentity boundary-preserving automorphism; 613/633 have none preserving
the marked contraction as well. Only five of the 137 boundary-size-14 graphs
have a nonidentity graph symmetry, and none preserves the contract. cf110,
cf219, cf238 and all 50 graphs with 24–26 vertices are asymmetric. VF2/VF2++
enumerations agree on every permutation (1.17 seconds total). This narrows
experiment 7: do not expect broad gains from geometric symmetry. Details and
reproduction: Sharing.md, “Full catalog symmetry census”; machine report
`build/four-color/graph-symmetries.json`. No proof interfaces changed.

2026-11-25 experiment 6 retained: all exporters now enable the existing block
observer by default (`MICROMATH_DIAGRAM_BLOCKS=0` disables it). Earlier batch
audits left blocks off, unlike diagram-replay.py. This default correction is
the main saving; do not attribute it to a new mathematical lemma. New bounded
graph-local sharing reuses constructor and exact ordered filter applications;
single-label prefixes skip unnecessary block wrappers. Block recipe ownership
is now released before SAT rather than surviving graph retirement.
Six-graph window export: 8,604,189 → 8,449,086 steps; 122,455,206 →
120,478,234 bytes. Across four batches, savings are 0.66–1.97%. cf182 observation
evaluation falls 268,798 → 169,759 generated calls, with all preparation counted.
Sharing alone saves only 1,735 exported steps on cf017→cf182; full pruning
already removes those duplicates. No reliable timing gain or full-catalog
forecast is claimed. Challenges and admissions are unchanged; both checkers,
repeated/reordered graphs, saturation, block/single-label paths and corrupted
witnesses pass. Controls and attribution: experiment 6 in RemainingCosts.md.
Report: `build/four-color/native-transition-comparison.json`.
The subsequent symmetry census and refreshed audit above supersede the former
experiment-7 next step. Leave the ongoing server run alone.

2026-11-25 experiment 4 retained as default: compile fixed graph operations
with a free coloring once, then specialize the resulting semantic expression
for witnesses. `ExtensionInterface::witness_check` shares these actual checked
applications with goodness compilation and supplies checked Boolean values.
Its bounded graph-local value cache also implements experiment 5's seed-DAG
evaluation; do not count that saving twice. No new assumptions or challenge
changes. Against experiment 3, exported window steps fall 2.35–4.30% across
the four batches. Six distinct graphs: 8,927,694 → 8,604,189 steps,
127,129,987 → 122,455,206 bytes; 391,294 fewer generated calls and 29,041
fewer reserved slots. Full pruning saves 2.75–4.95% on the two-graph samples.
Both checkers, repeated/reordered graphs, saturated caches and corrupted
interior rejection through the new semantic path pass. Timings are mixed;
the benefit is actual certificate reduction, not just discarded generation.
Controls: `MM4CT_WITNESS_COMPILE=0 MM4CT_WITNESS_FACTS=0` restores the
byte-identical experiment-3 baseline. See RemainingCosts.md for the ablation,
cost attribution and initialization fixes in legacy comparison modes.
Report: `build/four-color/witness-compilation-comparison.json`.
Experiment 6 is now completed above. Experiment 5's closed witness evaluation
is already included. No full-catalog forecast or server restart is justified
by these samples.

2026-11-25 experiment 3 retained as default: bounded native-application sharing
across graph compilers (`MM4CT_SHARED_NATIVE=131072`; 0 disables it).
Reuse covers graph-independent coverage/matching/code/flip computations and
model-parametric predecessor facts, with actual retained kernel theorems.
Against experiment 2, windowed exported steps fall 0.73–0.90% on the two-graph
samples, 2.34% on the reordered three-graph batch, and 3.06% on six distinct
graphs (9,209,459 → 8,927,694; 131,111,553 → 127,129,987 bytes).
The six-graph run saves 366,664 generated calls, uses 8.7 MiB more peak memory
and 26,667 more reserved slots. Full pruning also improves. Both checkers,
repeated graphs, single-entry eviction, byte-identical shadow instrumentation,
and corrupted-witness rejection pass. See experiment 3 in RemainingCosts.md;
report: `build/four-color/shared-native-comparison.json`.
Experiment 4 is now completed above. No full-catalog estimate or server restart
is warranted.

2026-11-25 experiment 2 retained as default: direct coverage/predecessor
composition, cached reconstruction of known model pairs, and fixed-dimension
sufficient-flips templates. With the experiment-1 dictionary enabled, the
three sample batches save another 2.20–2.83% of exported steps (98,824 /
159,321 / 220,048 steps). Full pruning saves 2.50–3.10% too. Generated calls
decrease; memory/retained slots stay flat or decrease. All input challenge
hashes and admissions are unchanged. Both checkers, repeated/saturated-cache
tests, and incomplete-cover/corrupted-interior rejection pass. The older
template counters included some nested normalization, so the original
concatenation-only savings estimate was too high; see RemainingCosts.md for
the corrected attribution. Reports: `build/four-color/direct-concat-comparison.json`.
Experiment 3 is now completed above. No further full-catalog estimate or server
restart is justified by these samples.

2026-11-25 experiment 1 retained as opt-in: bounded window fact sharing with
`MICROMATH_PROOF_WINDOW_FACTS=262144` reduces exported steps 15.5–17.8% and bytes
13.9–16.7% on the two shared batches and a reordered three-graph batch. Generated
calls/slots and challenge hashes stay unchanged. Producer RSS rises 50–56 MiB;
checker RSS is essentially unchanged at this capacity. Generation is slower.
Most hits are within-window duplicates, with additional cross-window reuse.
The dictionary is bounded; slot mapping memory still scales with slot counts.
Both checkers pass 288 slot/eviction/final-result cases and the real streamed
coloring/reflection integration. See experiment 1 results in RemainingCosts.md
and `build/four-color/window-facts-comparison.json`. Default behavior remains
unchanged; do not interrupt the ongoing server run. Next: experiment 2, direct
coverage/predecessor composition. No full-catalog saving is claimed.

2026-11-25 remaining-cost study: [RemainingCosts.md](RemainingCosts.md) separates
disjoint generated phases in shared cf017→cf023/cf182 batches. Matching-cover
and sufficient-rule construction remains the largest phase (1.29M/1.57M);
goodness compilation inside it costs 533k/331k. Closed seed-check evaluation
revisits 32,070/19,839 Boolean occurrences despite only 601/686 distinct nodes.
The outcome-ranked experiment plan in RemainingCosts.md now starts with bounded
cross-window exact-fact reuse, then direct cover/predecessor composition and
sharing recursive subproofs across graphs. This supersedes the earlier
easy-first Boolean-evaluation suggestion. Full pruning removes 22–26% of
windowed bytes; recovering that gap with bounded memory is not an established
saving. `experiment/phase-audit.py` reproduces the bounded
study from cached inputs. Both checkers pass, instrumentation preserves proof
hashes, and audit certificates are removed. No further algorithm optimization
was made in this study; do not interrupt the ongoing server job.

2026-11-25 second optimization pass: compile fixed graph rows before coloring
applications and share structural preparation within a bounded 262144-fact
scope. cf017/cf023 windowed certificates are now 2,769,839 / 4,452,319 steps,
37,498,874 / 61,592,774 bytes: another 11.89% / 9.24% smaller than the first
pass below. Full pruning also saves 1.49% / 3.16% in bytes. Goodness preparation
is now 152,915 / 532,650 calls. No new admissions or changed challenge hashes.
The extra sharing raises sample peak RSS by 18–33 MiB and can slow generation;
it ends before coloring-rule compilation.

First-use structural sharing saves about 385k calls in the six-graph test;
later graphs save only about 2.8k structural calls. Combined recurring savings
are 6.6–8.0% of generated calls per later graph. Full/window samples,
default/disabled/saturated caches, runtime-shape comparisons, repeated-graph
reload, corrupted witnesses, and degree-5 final assembly pass both checkers.
Reports: `build/four-color/compiled-shapes-final/results.json`,
`build/four-color/compiled-shapes-lazy-{before,after}.json`, and
`build/four-color/compiled-shapes-final-live.json`. See the second-pass section
of [ExportCostAudit.md](ExportCostAudit.md) for disjoint operation costs and
comparison controls. The remaining goodness target is compatibility/neighbor
and edge evaluation, not a giant trace-rebasing operation. No full-catalog size
forecast is justified from these samples. Workspace: 2.8 GB, no audit proofs
retained. Do not interrupt the running server job.

Previous first-pass sharing measurements and the corrected preparation versus
application attribution are preserved in [ExportCostAudit.md](ExportCostAudit.md).
The maintained regression is `make check-four-color-template-sharing`.

2026-11-25 runtime-witness retention repair: the server reached all 633 coloring
exclusions and the degree-5 root, then failed with `direct index natural` after
49,898,493,008 streamed bytes. A reduced live run reproduced it at degree 6,
hubcap 129, bound 1 (zero-based). Definition collection had removed a cached
`(orbit-table data, row index)` witness. The direct evaluator now asks its owning
structural prover for roots of both runtime witness caches at collection time.
This retains data definitions, not temporary derivations; no extra proof rule
applications or admissions are introduced.

`make check-four-color-witness-retention` checks subsequent count queries after
collection in both kernels (1,915,170 generated calls; 1,915,176 raw exported
steps; 24,192,880 bytes; about 70 MiB producer RSS). Temporarily disabling the
new root callback makes this regression reject a collected witness. Signed
consumer tests, six-graph eager/sequential/reload tests, and stream failure
reporting pass. The full 633 run is still unverified. Retry from existing
untrusted inputs, not the partial proof. See ServerRun.md; update bundle:
`build/four-color/witness-retention-update.tar.gz`.

2026-11-25 preparation-memory repair: closed-consumer batches now prepare and
prove one coloring input at a time. The first graph and fixed interface shapes
form the prefix; later concrete definitions are recorded, temporary theorems
are released and unrooted definitions collected at graph boundaries. Shared
scan/flip/cover facts remain reusable. Scan proof caching is sparse (visited
scan expressions only), not seven arrays sized by all kernel symbols. Final
uniform/degree input terms are built only when their consumer is reached.
Assumptions are sealed before recording; a new schema request fails.

Checked: six graph instances including repeats, eager/sequential comparison,
byte-identical prefix reload, corrupted late witness rejection, and existing
raw/windowed two-checker tests. The nine-graph signed final-consumer fixture
also passes both checkers, with degrees 6–11 explicit hypotheses. Detailed
measurements: `build/four-color/lazy-preparation-results.json`,
`build/four-color/lazy-final-live.json`, and `eager-final-live.json`.
The full 633-graph proof remains a server test, not a checked result here.

Keep the failed server run and `server-input-cache`: `--reuse-inputs` validates
and reuses those untrusted inputs across producer changes. The earlier two
attempts failed near 14.65 GiB RSS before export because all coloring inputs
were materialized together. The FIFO failure-reporting race is also repaired.
See [ServerRun.md](ServerRun.md) for restart instructions and remaining limits.

Server preparation fix: cf238 exposed the obsolete `family-blocks` pilot cap
of ten interior vertices. The 633-shape audit finds twenty configurations above
it, with a maximum of twelve (26 total vertices, boundary at most 14). Interior
storage is dynamic, so the cap was removed; the runner retains memory/time
limits. The internal 120-second selection deadline was also removed in favor
of the runner's configured deadline. Cheap 11/12-interior family regressions
and the existing exported-witness checks pass; full cf238 selection/replay is
still a server verification task. Portable patch:
`build/four-color/family-limit-fix.patch`. Changing the producer binary/source
changes the exact-provenance input-cache key, so earlier cached preparation is
not automatically reused under this revision.

Server handoff: [ServerRun.md](ServerRun.md). All seven archives have now passed
a streamed host audit of 34,060 bounds / 541,270 local nodes; no unsupported
command kind or scalar allowance was found. This is not kernel evidence.
`server-run.py` supplies inventory/bounds/prefix/prove stages, preserves server
resource controls, and reuses only hashed untrusted coloring inputs. The full
kernel replay remains a server test. `check-proof-window` and
`check-four-color-window` exercise the bounded exporter and cached inputs in
both checkers. The 262144-step window uses about 24 MiB of export history and
saves about 4% on the small matched integration, not a full-run forecast.

Coverage, rather than another graph-validation optimization, is now the priority.
[Coverage.md](Coverage.md) records the implemented signed-bound integration,
checked constructor/consumer tests, exact replay gates and size qualifications.
The full proof remains unverified: all required coloring exclusions, complete
closed roots 7–9, and final combined replay must still pass. Only fixed
input-independent mathematical interfaces may remain admitted.

Latest bounded checks: 19 real local bounds in degrees 7–9, their three complete
first hubcaps, all scoped/typed presentation constructors, complete conditional
degree 5, and live cf001 coloring-to-bound integration. Separate prefix reload
is byte-identical to fresh replay. The hubcap recipe initialization and negative
allowance at an excluded root are fixed; no new admissions. Reproduce
`make check-four-color-semantic-integration check-four-color-signed-live`.
Use `--signed-bounds` consistently when preparing/loading full-driver prefixes.
The ~30 GB forecast is coloring-only, not a total; see Coverage.md.

The earlier H/Y pilot below is optional optimization work, not the next
coverage obligation. Do not resume it instead of closing replay gaps.

## Goal and limits

Complete computational 4CT replay relative only to fixed mathematical interfaces;
hard mathematical proofs remain deferred. All non-coloring computation together
should cost at most 10% of coloring, counting shared preparation once. **Neither
that target nor an unavoidable-cost obstruction has been established.** The
final 4CT replay is not checked. Do not infer full cost from small samples.

No expensive jobs. Use bounded probes: 20 seconds per subprocess, 1 GiB RAM,
32 MiB per artifact, 6M generated calls. No unbounded degree/unavoidability
replay; small complete consumers may be tested within those same limits. The
user authorized a complete 633-graph cost survey in these bounded batches. Workspace is
2.6 GB; keep it below 5 GB. Scripts delete temporary dumps/certificates after
both checkers. Do not modify ordinary axioms, kernel, implementations or
Mathematics.md. Fixed input-independent experimental schemas are authorized;
instance admissions are not. Do not launch agents or stage unrelated work.

## Latest checked interface

**All 633 graph costs are now measured and checked**, in bounded batches of
six. Existing validation plus encoding: 396,042,549 generated / 222,770,322
exported / 2,537,453,778 bytes. Generated schema preparation accounts for
308,669,957 calls (106 cold starts); the remaining work is 87,372,592 calls.
The numeric construction component: 35,157,726 generated / 32,152,078 exported /
427,439,429 bytes. It is not a replacement validator yet, so do not add or
subtract the two workloads. Both checkers passed every batch; no certificates
retained. Report: `build/four-color/all-graphs-cost-20261124/summary.json`.
See the opening of SourceCostRedesign.md for exact attribution, reproduction,
resource measurements and comparison to the 1.853–1.969B-step coloring forecast.
Degree-dependent unavoidability remains outside this measurement.

**Cyclic-position sharing is now default.** The exact original orbit row is
reassociated by a kernel-proved Boolean equation; positions depend only on
(k,next,length), so 2,704 rows reuse 79 grouped evaluations. No new admissions.
Two-root complete cost: 2,876,092 generated / 2,092,776 exported / 28,932,643
bytes / 1,339,277 slots. Source checking is 800,188 calls (was 818,075).
This is a modest saving, not the 10% goal. One-root bytes increase slightly.
`make check-four-color-orbit-positions` passes both checkers, fresh-evaluator
reuse, three standalone graphs and twelve bad-position rejections.
`MM4CT_ORBIT_POSITIONS=0` is the control. Full report and tradeoffs:
SourceCostRedesign.md, shared cyclic-position section.

Cycle-cover and per-model compiler trials were implemented, checked, measured,
and removed: neither reduced complete cost. The cover's new link/chain argument
transport outweighed its simpler mathematical contract, even with native facts
and per-model specialization. Specializing the existing orbit/dart programs also
regressed. See SourceCostRedesign.md, rejected source-validation trials. Do not
repeat these designs unchanged or leave the slower paths enabled.

**The persistent pair-tree transport pilot is now checked.** cf219's concrete
construction trace uses 3,896 native read calls and 10,634 batched-update calls
(single updates: 4,214 + 20,490). Including separate equality claims, the pilot
exports 20,154 steps / 183,642 bytes. Dump construction is counted separately:
4,342 calls, including 871 for shared projection/patch definitions; dump 148,089
bytes. `make check-four-color-tuple-patch` passes both checkers, symbolic/edge
cases, cf001/cf110/cf219, a shared three-graph batch and six bad inputs. There
are **no extra mathematical admissions** in this pilot. Definitions and native
proof code are in definitions/four-color/tuple-patch.* and
prover/four-color/tuple-patch.*; the standalone driver is tuple-patch-pilot.cpp.

This does NOT prove the H/Y invariant or replace the validator. The graph trace's arrays agree with
the independent old producer; that host comparison is only a test. The kernel
proofs certify the actual projection/replacement equations.

**Numbered reads and canonical final table views are now checked too.**
`make check-four-color-tuple-numbering` supplies the same 23 fixed table rules
already used by StructureProof (not graph/index admissions). A shared native
accessor connects a symbolic list view/index to a projection; the concrete
read substitutes its actual pair tree without expanding that list. The final
view materializes directly into the validator's canonical balanced list shape.
Both checkers pass cf001/cf110/cf219, a shared batch, symbolic/empty/truncated
prefixes and five bad witnesses. cf219: 6,271 native numbered-read calls,
10,634 updates, 1,865 final-list calls; 2,436 fixed preparation plus 22,933
reusable accessor preparation. Including separate test equality claims:
52,327 generated / 45,859 exported / 442,569 bytes. Three graphs together:
88,599 generated / 76,669 exported / 731,634 bytes; accessor preparation is
26,435 once, not the 56,563 sum of separate runs. Report:
build/four-color/tuple-numbering-regression.json; details in SourceCostRedesign.md.
These are the earlier read-only measurements. Numeric writes are now checked
as well, using four additional fixed listSet equations and a symbolic law
prepared once per patch pattern/capacity. Sharing the view of an unchanged
subtree reduces cf219's numeric-write test from 150,195 to 116,723 exported
steps (same diff-based trace). All construction instructions, including no-op
writes, are retained in the new full-catalog measurement. Both tuple regression
suites pass, including symbolic writes and seven corrupt numbered witnesses.
See SourceCostRedesign.md, numeric-write section.

Next consumer: connect these native facts to ONE H/Y transition interface,
justifying repeated-address assignment order, capacity growth, and the graph
invariant. Numeric-write semantics and canonical final table views are ready.
Do not charge only native updates and omit these bridges. Preserve only
properties invariant at H/Y boundaries; radius/ring/contract obligations still
need their own exact consumers. This remains a candidate, not a full saving.
Shared library setup is acceptable when amortized (latest user clarification).
Neither goal stopping condition is established.
After removing the trials, `make check-four-color-orbit-positions` passed again
with exactly the retained step/byte counts above, both checkers, reuse and bad
position tests. Workspace remains 2.6 GB; no experimental dumps/proofs retained.

**Source-graph redesign is now the priority; shared preparation is amortized.**
The source-part diagnostic preserves proof/challenge hashes and both checkers
pass: two roots still cost 2,890,529 generated / 2,108,287 exported /
29,163,659 bytes. Actual 17-graph structural checks cost 818,075 calls. Orbit
rows/wrappers own 246,723, radius 123,169, ring 80,310; permutation/connectivity
own only 64,845. Do not assume that replacing just map construction removes
most graph validation. See SourceCostRedesign.md's source construction audit.

The local-update H/Y/R prototype agrees with the old producer on exact maps,
rings and contract darts for all 633 graphs, including short-ring/update-alias
tests. This is host-only; no kernel source proof was replaced. A later step is
to price a batched persistent-table update/correspondence pilot before wiring
construction invariants into source certification. Preserve H/Y invariant
preconditions and all final ring, orbit, radius, contract and graph obligations.
Reproduce `make check-four-color-construction-trace` and
`make check-four-color-source-profile`; reports are small and artifacts removed.

The canonical table-hull summary trial was checked and removed: only 588
exported steps saved on two roots, no generated saving. Ordinary table-band
facts already capture its proposed sharing. Neither goal stopping condition
is established.

**The fixed catalog is now transported to a balanced tree once.** Its literal
definition, order and duplicates are unchanged; a kernel equality precedes
symmetrization and constructor-based extraction. Three fixed experimental
concat identities remain admitted. Empty concat outputs use those same
checked identities. The default is scoped to constructor catalog extraction;
`MM4CT_BALANCED_CATALOG=0` is the control. Complete one-root export saves only
339 steps (1,484,614 total); two roots save 4,582 (2,108,287 total). This is a
useful representation refactor, **not** a substantial total reduction. Root
pruning itself does not improve. See the first audit section in
SourceCostRedesign.md and `build/four-color/balanced-catalog-regression.json`.

Both root-independent coordinate-filter prototypes were checked and removed:
multiple passes and one-pass subtree reuse both increased complete exported
cost. Do not retry them unchanged. The bounded site census confirms seven
site tables reused across 56 distinct root/site combinations; ordinary row
order beats the tested spatial partition. These are host counts, not a proof
estimate.

Do not continue tuning balanced-site filtering without new evidence of
substantial reuse: the subsequent canonical summary trial above did not help.

Verification: `check-four-color-balanced-catalog`, `check-four-color-signed-counts`
and `check-four-color-guarded-scalar` pass with the new default. Temporary
certificates were deleted; the workspace remains 2.6 GB.

**Euler now follows from the already certified cardinalities.** The default
native indexed/source path checks `darts + 2*ring + 6 = 6*representatives`
instead of traversing all darts three more times to count node, face and edge
heads. All other structural conditions are shared with the original checker;
one fixed experimental mathematical implication returns its original conclusion.
That global implication remains admitted, not proved. No instance admissions.
`MM4CT_CARDINAL_EULER=0` selects the comparison implementation.

One-root export: 1,494,644→1,484,953 steps / 16,594,691 bytes; two roots:
2,140,798→2,112,869 / 29,221,958 bytes. Source work falls
304,121→294,614 and 845,976→817,737 generated calls. The three counting
loops disappear entirely. This is a proof-contract simplification, but a modest
total saving, not evidence of near-optimality. `make check-four-color-cardinal-euler`
checks both implementations, the default policy, fresh-evaluator reuse, three
standalone graphs, and corrupt representatives/ring/position witnesses.
See [the contract and costs](SourceCostRedesign.md#euler-from-certified-cardinalities-2026-11-24)
and `build/four-color/cardinal-euler-regression.json`.

**Checked orbit partitions now supply occurrence counts directly.** One fixed
experimental `orbit-count` mathematical lemma (still unproved) replaces scans
of a certified cycle with bounded representative comparisons. Each graph
proves its two existing orbit-table certificates first; the original full
structural conclusion is unchanged. No instance admissions or ordinary-axiom
changes. Enabled by default for lightweight source checks; full sorted
encodings keep their existing count queries, which are cheaper there.
`MM4CT_ORBIT_COUNTS=0` is the control; `=1` forces the experimental comparison.

One-root export: 1,517,206→1,494,644 steps / 16,724,669 bytes; two roots:
2,174,791→2,140,798 / 29,650,116 bytes. Source structural work:
324,034→304,121 (five graphs), 877,218→845,976 (seventeen graphs).
Ring-row work falls 44,890→23,982 calls on the first fixture. All preparation
is counted; orbit-validation work is moved earlier and reused, not free.
`make check-four-color-orbit-counts` covers same-binary comparisons, a fresh
evaluator, raw reference counts, and rejection of corrupt node/face positions.
See [the audit](SourceCostRedesign.md#reusing-checked-orbit-partitions-2026-11-24)
and `build/four-color/orbit-count-regression.json`.
The current semantic profile is `build/four-color/orbit-count-default-profile.json`:
indexed dart rows 87,894 calls, orbit rows 63,099, base 39,338, orbit-table
wrappers 28,456, ring rows 23,982. Moving orbit checks earlier moves their
first-use table-view costs too; do not interpret changes in individual owners
as independent savings/regressions. The total source cost is the comparison.

The constructor-only intersection prototype regressed and was removed. The
user explicitly prioritizes principled refactors over small gains. Next address
repeated root preparation/filtering through shared restriction or separator
certificates, as described at the end of SourceCostRedesign.md. Do not spend
another iteration tuning individual Boolean gates or merge applications.
Source invariants from the H/Y/R producer are a separate possible redesign;
they still require correspondence to the numbered consumer tables. Neither
goal stopping condition is met.

**Shared table lengths are now the default.** Prove length of each generic
balanced table shape once, then instantiate through the same concrete view
needed by indexed reads. No new mathematical operations or assumptions; no per-table traversal
to count its elements after its view has been established. `MM4CT_TABLE_LENGTHS=0`
is the old control. Complete cap6/b4 export falls 1,550,362→1,517,206 steps;
two distinct roots 2,273,811→2,174,791 steps / 30,096,096 bytes. Source checking
on the single bound falls 356,687→324,034 generated calls. All preparation and
early view construction are included. The default certificate is byte-identical
to the explicitly enabled candidate. This is progress, not the 10% target.

`make check-four-color-table-lengths` covers three graphs under all three
sorting paths, a raw diagnostic proof, independent checkers, two-root sharing,
fresh-evaluator reuse and false-bound rejection. Workspace remains 2.6 GB.
See [the length audit](SourceCostRedesign.md#shared-table-lengths-2026-11-24)
and `build/four-color/table-length-{default,catalog,structure}.json`.

**Opt-in sorted-view experiment:** `MM4CT_REARRANGED_VIEWS=1` proves preservation
of all occurrence counts by structural partitions, avoiding forward/inverse
index arrays. It adds eleven fixed generic experimental schemas; these are
not yet ordinary-theory proofs. cf001/cf110/cf328 and raw multiplicity/layout
diagnostics pass both checkers. Roughly 0.5M cold exported steps disappear,
mostly shared preparation; actual graph evaluations rise slightly. Keep it
opt-in. The guarded-bound path does not enable full sorted queries by default;
even the improved sorted path is still larger than that default on one cold
cap6/b4 bound. See [the comparison](SourceCostRedesign.md#structural-rearrangement-experiment-2026-11-24).

User's indexed-containment alternative is now implemented and checked with
`MM4CT_INDEXED_COVER=1`: prove **enumerate(l) in ll**, equal lengths, then
project second components. Reverse containment alone is insufficient. The
native cover traverses the original tree, uses shared containment witnesses,
and avoids generating unused concrete indexed-access theorems. On these small
lists it is still more expensive than structural partitioning (cf110 sorting
preparation 11,752 vs 7,916 calls; full exported 1,146,402 vs 1,142,837).
Keep both experimental interfaces opt-in; neither justifies enabling sorted
queries for guarded bounds by default. `make check-four-color-rearrangement`
compares all three paths and raw-checks missing/duplicate/wrong tags, extra
entries, repeated values and shifted offsets. Reports and limitations are in
SourceCostRedesign.md. A cache bug exposed by the new route is fixed: open
constructor shapes must not be registered as closed literal data.

**Earlier retained extraction change:** constructor catalog traversal is the default
on the semantic lazy-box path. Degree-7 cap6/b4 table preparation falls
137,683 → 90,485 generated calls; its complete certificate falls
1,586,273 → 1,550,362 exported steps / 17,435,449 bytes. This uses twelve
fixed generic experimental constructor schemas; no instance admissions or
ordinary axiom changes. Mathematical proofs of those schemas remain deferred.
Distinct cap6/b4 + cap0/b4 also improve (2,273,811 exported steps). Fresh
evaluator table reuse costs 130 calls; fixed catalog construction is not
repeated per bound. Source structural validation remains expensive and
unresolved. Do not call this attainment of the 10% goal.

Reproduce: `make check-four-color-catalog-extraction` (bounded fixtures, no
archive needed). Both checkers, reference indexed folds, reuse, and negative
bound tests pass; existing signed-count regressions pass. See
[the extraction audit](SourceCostRedesign.md#constructor-catalog-extraction-2026-11-24)
and `build/four-color/catalog-extraction-regression.json`. Set
`MM4CT_INDEXED_CATALOG=1` only for the control. Next investigate source
structural preparation before changing the bound-search algorithm.

`MM4CT_SIGNED_COUNTS=1` handles source credit gained below a split. It keeps
target indicators plus complemented selected-source indicators in one fixed
sum, with observation Y free until closure. A checked pointwise count inequality
allows omitting irrelevant source-table occurrences. The isolated experiment
adds 15 fixed generic schemas (164 admitted / 190 proved); no instance fact is
admitted. See ScalarCounts.md for exact semantics and outstanding mathematics.

Do not replay redundant archived splits: follow child hints under the EXACT
same state/guard and prove the original bound. No host fact enters the proof.
`MM4CT_REPLAY_REDUNDANT_SPLITS=1` is the control; `MM4CT_FULL_SIGNED_SOURCES=1`
retains all sources. Both new choices are compared on identical dumps.

Degree-7 cap 0/bound 4, cold cost including all preparation:

| Metric | All sources/splits | Selected/direct hints |
|---|---:|---:|
| Generated calls | 3,015,265 | 2,951,455 |
| Exported steps | 2,229,599 | 2,180,406 |
| Bytes | 30,706,514 | 30,028,458 |

Branch tally falls 74,541→19,071; merges 912→312. Selecting 3 of 80 sources
costs 153 calls. Root-credit-only cannot close this fixture. Against the old
semantic upper/lower consumer, generated calls are still 4,521 higher and
exported steps only 4,837 lower: **not a profound total saving**.

Both cap 0/bound 4 and cap 6/bound 4 together in one challenge pass both checkers:
3,105,510 generated / 2,329,751 exported / 32,167,571 bytes / 1,567,733 slots.
Report `build/four-color/signed-count-two-roots.json`. Reproduce the smaller
fresh/reuse/negative regression without an archive:

```sh
make check-four-color-signed-counts
```

Reports `signed-count-{regression,unsigned-regression,source-regression}.json`
include the mixed-count test, ten unsigned fixtures and distinct source roots.
Every positive certificate passes both checkers; temporary dumps/proofs removed.

## Latest redesign audit

Removed spatial target regrouping and two separation-template prototypes:
their preparation outweighed savings in checked joint/cold comparisons. Details
and reports are in ScalarCounts.md; do not resurrect them as untried ideas.

Retained padded-coordinate separation: missing coordinates are universal
intervals, so the fixed experimental upper-zero lemma needs only range
disjointness, not two extra index-bound premises. Ordinary axioms unchanged.
`MM4CT_BOUNDED_DISJOINT=1` selects the prior interface for comparison.
Signed/unsigned regressions (including new padding/empty-range boundary cases)
and the joint cap-0/6 bound-4 challenge pass both checkers.
Latest joint cost: **3,103,638 generated / 2,327,938 exported / 32,140,192 bytes**,
1,565,894 slots, 534,584 KiB RSS, 3.95s. This is only a small saving.
Reports: `build/four-color/padded-disjoint-{two-roots,signed-regression,unsigned-regression}.json`.

## Further checked audit (2026-11-24)

The shared Boolean-coordinate prototype was implemented and rejected. Eager
whole-box views raised cap 6/b0 from 854,056 to 986,681 exported steps. Lazy
coordinate facts reduced the regression, but the complete proof still grew
to 862,468 steps after fusing the range-to-zero interface. All three versions
passed both checkers; none is retained. The complete table-count view and
per-target count consequences outweighed the saved geometric filtering.
Do not repeat this as an untried design. Details: ScalarCounts.md.

Retained **opt-in** `MM4CT_ALIGNMENT_READERS=1`: compile the rotated-coordinate
reader once per hub/site/index, leaving the source box free. Applications use
three explicit kernel substitutions plus cached arguments. No new schema.
Same-binary joint cap-0/6 b4: 3,103,638 → 3,103,309 generated;
2,327,938 → 2,325,644 exported; 32,140,192 → 32,106,574 bytes.
This is a small saving, not the sought redesign. Preparation is 4,438 calls
for 30 readers; 316 applications cost 1,699, plus 12,460 underlying readback
calls. Cache capacity is bounded and correctness does not require insertion.
Unsigned/signed regressions, padding/empty-range diagnostics, reuse and
negative witnesses pass; both checkers run on positive certificates.
Reports: `build/four-color/alignment-reader-{native-control,native-two-roots,regression,signed-regression}.json`.

`experiment/analyze-match-support.py` is a bounded **host-only** diagnostic.
On cap 6/b0, 6/b4 and 0/b4 it still needs all 1, 8 and 26 supplied matches.
It gives no basis to remove those structural proofs and is not a minimality
proof. No match-pruning interface was added.

## Exact next consumer obligation

Do not mistake this coverage improvement for the efficiency goal. On the
cap-0 fixture, evaluation is 1,178,764: source-map validation 965,276, initial
source/target tables 136,456, root pruning 36,148, tally 19,071 (including
its geometric witnesses). Fixed preparation 1,714,596 and Boolean preparation
32,698 are also included in totals. The new mixed sum is not the main cost.

Distinct-root sharing was measured: cap 0/b4 → cap 6/b4 continuation costs
291,260 calls, including two new source graphs, 27,254 root pruning and 12,581
tally. The existing tables already share most readbacks. The failed templates
do not justify these costs as necessary. Do not optimize the 312-call merge.

The Boolean coordinate representation above did not remove enough count-side
overhead. Latest source/pruning audit: [SourceCostRedesign.md](SourceCostRedesign.md).
`MM4CT_FACE_RADIUS=1` factors a face test with a checked definitional equation;
`MM4CT_FUSED_PRUNING=1` adds one fixed separated-target removal schema and
avoids intermediate singleton upper bounds. The full cap-6/b4 certificate saves
only 7,081 exported steps together. Neither is a fundamental total reduction.
Do not retry the removed per-cell specialized pruning compiler: its preparation
added 53,584 generated / 17,805 exported steps on the complete fixture.

The **masked-count native interface has now been tested and removed**. Its
view-free, fused implementation still exported 2,309,050 versus 2,308,554
control steps on two complete roots. Explicitly choosing the direction of
interval separation also failed to save meaningful work. See
[SourceCostRedesign.md](SourceCostRedesign.md) for reports and the rejected
interfaces. Do not retry these as new optimizations.

Next redesign repeated geometry certification: make separator facts independent
of the complete root, or carry filtered models down the restriction tree.
Exact-root memoization alone is insufficient (the first eight degree-seven
hubcaps have 56 distinct root/site combinations). Establish the precise
consumer contract and close the same root-filter/charge consumer before a
larger run. Keep the existing small-residual scalar solver.
Keep original challenges, multiplicities, source credit, grouping and final
closure. Include preparation in same-input comparisons and remove regressions.
No necessity obstruction has been shown, and full-catalog costs are unknown.
Continue toward coverage of the remaining signed cases without a silent legacy
fallback; incomplete host source selection may fail, never justify a theorem.

The originally suggested cap 2/bound 4 did NOT exercise branch-dependent source
credit. Cap 0/bound 4 and the small cap 6/bound 4 do, with explicit counters.
`analyze-charge-cancellation.py --source-branch-summary 8 --archive ...` is a
bounded host-only selector; it neither proves bounds nor measures proof cost.

## Reusable pieces and cautions

- `MM4CT_PARAMETRIC_COUNTS=1`: count formulas retain the SAME free observation;
  only final closure substitutes a witness. Table/count/group-deficit facts are
  reusable across roots. Geometry is prepared lazily when consumed.
- `MM4CT_ROOT_CREDIT=1`: checked lower source count at the root and existing
  signed arithmetic closure. Degree-7 cap 0 / bound 1 is the small signed fixture.
- `MM4CT_SPARSE_SUBSETS=1`: checked native containment templates, no extra
  assumptions. Six-root regression remains checked; see ScalarCounts.md.
- `ground_check_model_fact` validates all four actual theorem fields. Its bounded
  store and the source store own retained theorem slots. No metadata is evidence.
- `ground_check_symbolic_law` retrieves an actual prepared equation, including
  equations also compiled by the ground evaluator.
- Ground pair/list constructors register data. Use ordinary `term` for symbolic
  expressions containing X/Y; registering `(X,0)` as ground poisoned later roots
  and is covered by the distinct-root regression.
- Shared schema/source preparation can dominate tiny cold tests. Six earlier
  degree-10 roots spent 400,427 calls on map validation, including 360,161 for
  six source graphs, and 129,064 on target import. Do not multiply these cold
  costs by the number of bounds.
- Host census only: 34,060 bounds / 541,270 archived search nodes; 23,636 bounds
  have source terms. `plan-count-census.json` is not a proof-cost estimate.

Rejected: generic fixed-predicate compilation; full unpruned-model partitions;
indexed source-template compilation; repeated root-specific observation
transport; arbitrary result caches justified only by discarded-call savings.
The indexed source compiler cost more than constructor compilation and was
removed together with its extra schemas. See ScalarCounts.md before retrying.

## Documentation

- [EndToEndPlan.md](EndToEndPlan.md), [AssemblyContracts.md](AssemblyContracts.md),
  [FinalAssembly.md](FinalAssembly.md): complete computational assembly/coverage.
- [SemanticBounds.md](SemanticBounds.md), [ScalarCounts.md](ScalarCounts.md):
  current representation, contracts, comparisons and rejected experiments.
- [History.md](History.md): archived older continuation and measurements.

Keep this record short. Move detailed measurements/history to the linked guides.


## M2 continuation before final palette integration (2026-11-26)


## Current task: mathematical completion (2026-11-26)

M1 is complete. **M2 is not complete:** 227 of its 251 admitted interface
equations have ordinary finitary proofs; **24 palette observation exclusions
remain**. Semantic extension exclusion is proved and integrated.
Core admissions are 176; usual sparse semantic prefix 186; projected full
inventory 384, not locally regenerated.

The scalar and cyclic color-word witnesses are now checked, by structural list
induction with a common Boolean support. They retain valid colors, equal row
length, the exact normalized input trace and its nonzero range. The general
version retains the initial color and an open trace; the zero-color version
closes it cyclically. It explicitly assumes list-valued rows, as provided by
the compatibility/observation function graphs.
Interface implemented: use semantic goodness throughout seeds, Kempe steps and
observation exclusion. The compiler's generic goodness operation is now
`codeGood(p0(model),trace)`, independent of the seed field. Its computational
`SeedCheck || SemanticGood` view is justified by the shared proved seed
absorption law. Seed-closing and Kempe application loops remain unchanged;
no per-boundary semantic conversion is added. The 24 semantic observation
exclusions still require proofs.
See [the contracts and migration gate](InterpreterLaws.md#semantic-goodness-throughout-interface-decision).
The compatibility/observation row shape and indexed-value laws now check.
Compatibility has a checked scalar-scan bridge and supported cyclic-word witness.
`diagramWordColoring` uses that word directly on the ring, via its inverse;
it does not assume a realization through potentially overlapping bit descriptors.
Its function/domain/range, ring-index evaluation, all three edge families,
proper coloring, unchanged trace, and extension-to-semantic-goodness are now
checked. Boundary properness, trace extensionality and final edge assembly
reuse the old consumers; only the boundary evaluation differs.
Seed soundness is now checked for raw Boolean values, both for a row and the
full fold. `diagram-model-semantic` proves the old compiled predicate equal to
`diagramCodeGood(p0(X),Y)`. Support refinement and trace-space list membership
supply the remaining witness conversions. These are global theorems; no
per-coloring or graph-specific reconstruction was added.
Next consumer: semantic palette exclusion. Identify an observer's accepted word
with the actual boundary under the inverse palette, establish its trace-space
membership, and use backwards semantic goodness. The compiler now loads the
proved semantic equality once when preparing its computational interpretation.
See [the interface](InterpreterLaws.md#semantic-goodness-throughout-interface-decision).

The observer's arbitrary-palette scalar bridge and supported cyclic-word
witness are now checked, sharing the compatibility implementation. Word-space
membership and trace-space introduction are checked too, using the reusable
`fun_product_bound` relation lemma rather than a fresh list induction.
`diagram-observation-guard` proves the nonempty observer retains its guard,
uniformly over palettes. These are ordinary finitary results; the 24 exclusions
are still open and no admission count has changed.
The fixed palette tables now have checked inverse, range, affine XOR-transport,
and set-function permutation laws for all 24 permutations. They are shared
across graphs; the permutation proof uses inverse witnesses rather than finite
cardinality. See [their contracts and costs](InterpreterLaws.md#fixed-palette-tables).
The exact next connection is the pointwise palette equation between the accepted
word and actual boundary under the bad-coloring premise. Then prove trace
covariance for that palette, in the inverse orientation needed by backwards
goodness. Keep palette validity/finite color arithmetic shared across graphs.
The accepted trace is initially `toList(t)`; nonempty acceptance must justify
using the original t before applying goodness. Do not erase this obligation.

**Contract correction:** `diagram-empty-observation` is an ordinary checked
counterexample to the old unguarded observation exclusion: empty observers
ignore their guard, and guarded goodness is true on the empty invalid diagram.
The 24 experimental schemas now reconstruct a nonempty boundary as
`cons(head,tail)` from their carrier. Actual consumers supply that constructor;
no length computation or per-coloring guard check was added. Empty diagrams
cannot instantiate the revised schema. The old experimental prefix contains
that false admitted statement and must be rebuilt; successful checking relative
to it is not evidence for its mathematical soundness. See
[the counterexample and repair](InterpreterLaws.md#empty-observer-contract-correction).
Arbitrary-palette family closure/backwards goodness and two-bit
reconstruction/XOR/cancellation are checked too.
The supported coloring, its four-color range, properness on all three edge
families, unchanged boundary trace and semantic extension exclusion are checked.
See [InterpreterLaws.md](InterpreterLaws.md#finite-boolean-support-bridge-checked)
for the exact checked interfaces and argument; do not assume raw masks rounded.

Now available: `booleanSupport` and finite-support existence in
`prover/sets/boolean-support.c`; diagram support existence and vertex extraction
in `support-coloring.c`; six quantified fold interpretations in
`interpreter-laws.c`; support codecs, edge inequality and boundary preservation
in `color-bits.c`. A vertex descriptor can overlap another; extract a graph
coloring, never assume arbitrary bit paths can be independently reconstructed.

Latest palette verification: `build/proof-dev/m2-palette-complete/report.json`;
all three families pass fresh/continuation/reuse. The sequential palette chain
adds 334,802 exported steps / 3,576,431 bytes of global library preparation.
The full finitary suite passes all 188 fresh/reused targets through both
checkers, plus its selected raw/binder/stream regressions.
The observation continuation report/state is `build/proof-dev/m2-observation-consumers/report.json`;
reproduce with:
`python3 tools/proof-dev.py four-color-finitary diagram-model-semantic diagram-observation-witness color-word-space color-trace-space diagram-observation-guard --fragment finitary --profile`.
After semantic seed soundness, the observer witness adds only 3,934 exported
steps / 51,980 bytes (7,840 generated). The next three consumers add 6,759,
4,581 and 31,218 exported steps; these are global library proofs, not per-graph
costs. Fresh/continuation/reuse reports: `m2-trace-space-verified`,
`m2-observation-verified`, `m2-observation-guard` in the managed tree. All 185
finitary suite targets pass fresh/reuse and both checkers, including selected
raw/binder/stream regressions. Function-library tests pass 177 checks. The new
recipe can release cached slots on reuse; the retention regression now checks
no slot growth instead of requiring dead cache entries to stay allocated.
Workspace remains 2.9 GB. No large computational run was started.
Earlier ordinary report: `build/proof-dev/m2-semantic-view-verified/report.json`;
earlier seed and empty-observation verification reports remain cost records. Use
`proof-dev.py latest four-color-finitary` for a retained state.
Fresh seed absorption: 1,513,352 generated / 848,818 exported / 8,533,105 bytes.
Fresh compiled/semantic equality: 1,516,346 generated / 848,978 exported /
8,534,752 bytes (0.675s CPU). These include the witness, finite-support and scan
library. The seed-row helper itself owns 12,991 calls. All six new semantic
and refinement targets plus the empty-case counterexample pass fresh,
continuation and reuse through both checkers. All 180 finitary suite targets
pass. The extension compiler passes wheel, two-interior, uneven-neighbor,
pentagon and legacy-count fixtures, with one shared admission fingerprint.
On the same wheel input the nonempty-constructor repair adds 33 exported steps /
356 bytes (684,973 -> 685,006 steps), with unchanged 1,189 seed calls and zero
repeat compilation calls. These fixture measurements concern the contract
repair. The semantic compiler migration now also checks: same wheel fixture
685,006 -> 958,655 exported steps, 6,910,586 -> 9,688,715 bytes, including the
newly used soundness library. Seed calls 1,189 -> 1,187; repeated goodness
applications 93 -> 93; Kempe rule steps 840 -> 840. The shared soundness getter
owns 1,041,108 preparation calls in this run; its computational interface adds
7 calls. This preparation overlaps other library work, so it is not the net
increase (522,898 generated calls). Reports: `build/four-color/m2-semantic-baseline`
and `build/four-color/m2-semantic-direct4`. All extension fixture controls pass
both checkers; the new global fingerprint is 9978590715735135512. Prefixes must
be regenerated for this interface change. No remaining observation admission
is claimed proved.
Earlier scan milestone:
Fresh scan witness exports **376,636 steps / 3,745,733 bytes**, from **662,678
generated calls**; its induction builder owns 19,201 calls. Fresh cyclic witness
exports **384,117 steps / 3,821,386 bytes**, from **674,101 calls** (0.324s CPU).
All four weighted-word/witness challenges pass all three verification modes.
Structural list induction passes all three modes: fresh 331,204 calls / 227,686
steps / 2,230,289 bytes, of which 6,952 calls belong to its builder. These costs
overlap and are global, not per configuration. See InterpreterLaws.md.
The new induction also passes raw replay after explicit checked weighted-word,
scalar-cons, path-cons and list-induction preparation (`m2-scan-raw/report.json`).
The raw scalar test passes after checked scan-cons/scale preparation; the
pre-existing cold raw integer-addition path inside those prerequisites still
fails and is not claimed fixed. The full finitary suite now passes 165 fresh/reused
proofs and selected raw targets through both checkers. No full-catalog run.
The list suite also passes all 60 challenges (fresh/continuation/reuse), including
structural induction, cyclic-index and the general listHeadOr empty/cons laws.
`list_cons_image` is now a cached list-library theorem reused by color-word and
trace-range proofs; no duplicated range derivation remains in color words.
All 174 graph-function/binder tests pass. Direct ring evaluation also passes
with recipes/cache disabled after checked coloring-function preparation
(`m2-word-boundary-raw`). No fixed admission was removed in this milestone.

Workflow: `--prepare FAMILY:CHALLENGE` makes prerequisite chains reproducible;
on failure `proof-dev.py retry DIR` rebuilds from the exact retained input.
`proof-dev.py inspect FAMILY CHALLENGE` shows current source locations, recent
attempts, options, own-call costs and failure/retry without searching report
directories. `report DIR --costs 5` expands cost ownership for any retained run.
For exact helper costs, use `inspect FAMILY CHALLENGE --report DIR --mode fresh
--lemma KEY`. This separates a thin challenge wrapper from its named proof;
missing/retired data are not treated as zero cost. No report JSON dumping needed.
Inspector, runner, search and plan regressions pass. List inventory validation
now runs before proof generation and reports the actual missing names.
This milestone's friction was fold/preparation order and older explicit unary
applications. The shared list-range proof handles those aliases by checked
kernel equations; theorem cards, bounded failure excerpts and exact-helper cost
inspection localized the issues. The witness proof needed no broad unfolding.
Named-builder diagnostics locate the consumer and show the differing subterm.
Explicit operator groups now preserve syntax with sharing disabled. This caught
a missing color-numeral constant preparation. Remaining cold raw cardinal
preparation issues are not claimed fixed. See [tool commands](../../tools/README.md#preparing-and-retrying-one-proof).

Reproduce from a fresh managed directory:

```sh
python3 tools/proof-dev.py four-color-finitary \
  diagram-seed-sound diagram-model-semantic diagram-empty-observation \
  --fragment finitary --profile --mode verify
python3 tools/proof-dev.py inspect four-color-finitary diagram-seed-sound
```

Inspect the obligation graph:

```sh
python3 tools/proof-plan.py prover/four-color/mathematical-plan.json \
  --focus seed-proper-coloring --contract --source-only
```

This focused view is the next proof's reading entry point. Omit `--source-only`
and add `--report DIR` when checking builder availability and recorded evidence.
Use theorem cards for the named prerequisites rather than rereading full modules.

Earlier computational runs, optimization trials and crash investigations are
archived in [ContinuationHistory.md](ContinuationHistory.md). They are not the
current mathematical obligation.
# M3.9 semantic product interfaces (2026-11-27)

The adjacent-interval split, chord restriction and zero-mate laws now pass
fresh, continuation and saved-result reuse, with kernel and independent checks.
Reports: `build/proof-dev/m3-chord-product-interval3/report.json` and
`build/proof-dev/m3-chord-restriction3/report.json`.

| Fresh challenge | Generated calls | Exported steps | Bytes | CPU seconds |
|---|---:|---:|---:|---:|
| Product as bounded conjunction | 42,448 | 27,846 | 260,305 | 0.023 |
| Product interval split | 263,497 | 180,200 | 1,747,841 | 0.118 |
| Retained chord under restriction | 36,992 | 24,964 | 233,536 | 0.021 |
| Chord returning to zero | 26,333 | 17,177 | 160,196 | 0.020 |

These standalone costs overlap in prerequisites, and are not per-instance
certificate costs. Each saved theorem reuses in four exported steps. The general
natural conjunction split was already checked in `m3-product-interval2`.
Friction: explicit unary aliases in frozen definitions and unnormalized binder
endpoints required narrow checked conversions; preparing fold scopes before
object congruence avoided expanding graph application.

The user's semantic-first review changed the next representation decision:
the native compiler needs the partner equations, not the accumulator program.
Do not treat an indexed semantic disjunction as necessarily more expensive.
The replacement contract is in MathematicalStages.md; implementation and an
application-cost comparison are still pending. No additional admission was
removed in this milestone; M3.9 remains open.

# Semantic partner candidate (2026-11-27)

The compiler still uses the old checked partner definition until the candidate's
next equation and first-factor theorem are proved. `colorMatchingChoices` is a
raw disjunction over even first-chord offsets with ordinary prefix/suffix
function graphs. Its empty/last cases are proved directly; there is no theorem
about a partner execution trace, accumulator, saturation, or equivalence to the
old program in this path. Semantic chord/product/factor normalization and generic
raw-disjunction singleton/head laws are also checked. User's design rule is now
explicit in both AGENTS.md files.

| Fresh challenge | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Semantic choices empty | 160,430 | 112,696 | 1,067,073 |
| Semantic choices last | 404,964 | 265,255 | 2,612,450 |
| Chord normalization | 41,970 | 27,779 | 259,569 |
| Product normalization | 44,498 | 29,143 | 272,598 |
| Factor normalization | 233,704 | 152,671 | 1,470,162 |

The first two targets own 421 and 1,768 generated calls respectively; the table
includes shared mathematical prerequisites. No per-diagram comparison or total
cost saving is claimed yet. Reports: `m3-semantic-choices-empty2`,
`m3-semantic-choices-last`, `m3-semantic-normalization`, `m3-or-head2` under
`build/proof-dev`. All pass fresh/continuation/reuse and both checkers. No native
admission was removed here; the old compiler inventory remains five.

Regression: all 289 four-color finitary challenges pass both checkers, including
fresh/reuse, binder, normalization and stream checks
(`build/four-color/m3-semantic-choice-regression2.log`). The broad list regression
hit its 100-second bound while proceeding through the existing OR-fold tests;
it is not claimed complete. The two new list laws passed dedicated three-mode
verification in `m3-or-head2`. Workspace: 3.0 GB. No full catalog run.

# Weighted semantic assembly (2026-11-27)

The compiler now uses semantic choices directly; the old partner iterator has
been removed. Product cut, transport to a functional supergraph, join, and
decomposition are proved without a new induction or an execution-trace
invariant. The native first-factor equality is still open, as are M3.10–11.
Experimental admission counts remain unchanged.

`build/proof-dev/m3-weighted-assembly-final` verifies all four results fresh,
continued and reused with both checkers. Fresh decomposition, including shared
prerequisites: 1,074,389 generated calls, 672,564 exported steps, 6,733,496 bytes,
0.483 CPU seconds. Own target calls: cut 10,417; subgraph 7,162; join 4,952;
decomposition 7,980. These own counts are not independent certificate sizes.

Profiling caught a packed chord-data conversion being discovered inside a fold.
Proving the small chord equality first saved 19,095 generated calls, 5,173
exported steps and 52,415 bytes on identical input (`m3-product-cut-detail` vs
`m3-product-cut-direct`). No pair eta was assumed. The full 291-challenge
finitary regression passed before that local optimization; all four assembly
results were reverified afterward. Workspace remained about 3.0 GB.


## M3.9 intermediate progress notes (superseded by completion)

The candidate's empty and last-partner proofs now pass fresh/continuation/reuse
with both checkers (`m3-semantic-choices-empty2`, `m3-semantic-choices-last`).
Chord/product/factor normalization is checked in `m3-semantic-normalization`;
generic disjunction singleton/head in `m3-or-head2`. The suffix interval identity,
two-offset summand translation, and native next-choice equation now pass
fresh/continuation/reuse checks (`m3-semantic-suffix`,
`m3-semantic-choice-shift2`, `m3-semantic-choice-next3`). The interval identity
uses function extensionality and cons indexing; the translation also uses
prefix, concatenation, parity and chord-row laws. The next-choice proof splits
the raw disjunction twice, discards the odd term, and applies bounded
congruence. No iterator invariant or iterator-equivalence theorem is needed.
The first-factor theorem remains open and must directly apply M3.8's matching
decomposition/reconstruction to the raw weighted matching fold.

Weighted interval transport is now checked in `m3-weighted-transport`.
`color-reverse-index-offset` obtains distance invariance by additive
cancellation. `color-matching-chord-shift` transports the two port values,
mate, order and weight; a permutation suffices. `color-matching-product-shift`
then applies bounded conjunction congruence. Their fresh target-own costs are
13,969 and 3,700 calls respectively; the product certificate including all
prerequisites is 471,555 steps / 4,701,906 bytes. Fresh, continued and reuse
checks pass both kernels. First-chord assembly remains open.

For that assembly, prefer the checked raw finite-fold upper-bound interface:
decomposition proves each matching weight is below the choice expression;
reconstruction proves each pair of inside/outside weights is below the original
factor. Distributivity combines the latter bounds. This gives the exact raw
equation without a separate construction/proof of a bijection between two
matching enumerations. The C compiler will only apply that equation.

Remaining M3 interface audit: M3.10 relates a weighted matching disjunction to
universal matching coverage; this is an algebraic implication between two
mathematical predicates, not an invariant of an execution trace. Keep its proof
at that level. M3.11 applies the already semantic cover/goodness theorem to the
chosen moves and their predecessor-goodness facts; it must not introduce a
recursive execution certificate for the sequence of Kempe derivations.

Weighted assembly (2026-11-27): `color-matching-product-cut`,
`color-matching-product-subgraph`, `color-matching-product-join`, and
`color-matching-product-decomposition` now pass fresh/continued/reuse checks
with both kernels in `m3-weighted-assembly-final`. The last theorem packages
two sizes and two local matchings in one existential and proves the original
product equality. Fresh target-own costs: 10,417 / 7,162 / 4,952 / 7,980 calls.
Final decomposition including all prerequisites: 672,564 exported steps,
6,733,496 bytes. The [remaining native word views](MatchingTransport.md#weighted-first-chord-consumer)
and raw disjunction upper bounds are still required for the first-factor
admission. No other core admission was changed by these lemmas.

Raw-algebra milestone (2026-11-27): `m3-raw-finite-algebra` checks seven shared
laws; `m3-fold-matching-integration` checks the factor view, existing native
coverage equations and M3.8 round trips together. Both use finitary axioms and
fresh/continuation/reuse with independent checking. No further admission was
removed by that preparation. Finite powerset closure and finiteness of
`colorMatchingSet` have since been proved. Its exact membership characterization,
the empty matching set and raw singleton-fold equation now prove factor(empty)=1.
The last-partner law follows by a single recursion step. Both native admissions
are removed; core inventory is now **6** (sparse semantic prefix **16**).
The next-partner recurrence has since been proved and installed as well. Its
global saturation theorem uses strict decrease of remaining list length; raw
accumulator transport is a separate homomorphism equation. The native equation
and application algorithm are unchanged. The two-graph certificate adds 30,239
steps once, with zero repeated constructor preparation on the second graph.
Core inventory is now **5**. Still split the raw chord product on the two shifted
intervals and apply finite-fold reindexing to prove factor-first. Verification
and costs: Current.md and ContinuationHistory.md.

First consumer completed (2026-11-27): `color-move-coverage-cons`,
`color-move-coverage-concat` and `color-move-cover-definition`, plus the already
proved empty coverage and exhausted-partner laws, now supply native compiler
theorems. The five corresponding admissions are gone; core count is **8**.
`matching-folds.c` proves the recursion/list-fold bridge once and preserves
the existing native application layouts. `m3-coverage4` checks the three new
challenges fresh, continued and reused, with both checkers. Factor empty/first
and partner last/next remain admitted, as do reflection and the three
sufficient-flip rules. No mathematical status is inferred from the experimental
wheel alone; it still has those fixed assumptions.


## M3.9 completed: native first-factor rule (2026-11-27)

`color-matching-factor-cons` now supplies the compiler's exact native equation.
The proof composes weighted matching decomposition/reconstruction and two
raw Boolean upper bounds. It introduces neither an execution trace nor a new
induction. Shared helpers are first-weight, first-offset, cons-slices, cons-join,
factor-upper-bound, factor-weighted-bound and the forward factor-cons-bound;
`list-tail-prefix-graph` belongs to the general list library.

Final report `build/proof-dev/m3-factor-complete`: fresh 1,290,371 generated
calls (1,275,126 prerequisite, 15,235 target, 10 outside), 817,471 exported
steps, 8,214,216 bytes; generation 0.616 s wall / 0.609 s CPU. Continuation
1,267,632 calls, same export; reuse 6 calls / 4 steps / 40 bytes. All three
paths pass the kernel and independent checker. These are whole prerequisite
chain costs, not the per-application cost of the native rule.

Native two-wheel integration (`m3-factor-native3`): 4 admissions,
4,339,130 generated / 1,912,391 exported / 19,508,376 bytes. Second-graph
constructor preparation is zero. cf001+cf004 (`m3-factor-catalog2`):
14 admissions, 6,275,907 generated / 2,978,818 exported / 39,733,477 bytes.
Both batches pass both checkers. These are integration measurements, not a
controlled old/new cost comparison or a full-catalog estimate.

All 299 finitary challenges pass fresh/reused tests and both checkers. Sharing
and prefix-reload regressions pass, including byte-identical prefix reuse and
rejection of corrupted/incompatible prefixes. The 179 graph-function checks
pass. Larger assembly scripts had their expected inventories updated but were
not run in this milestone; no full-catalog work was launched.

The main friction was cached named/raw graph-image views depending on
preparation order. Narrow explicit alignment at the graph API and matching
consumers fixed it; folded image-alias reuse has a targeted regression.
The lazy theorem getters, small exact fold interfaces, fresh/reuse verification,
and native two-wheel tests caught these issues without large experiments.
Workspace stayed around 3.0 GB. M3.10 and M3.11 remain unproved.

## M3.10 semantic reflection prerequisites (2026-11-27)

Nine new ordinary finitary challenges are proved: product/factor/coverage
rounding; mask-selection membership; finite row, matrix and chord-valuation
realizability; and oriented matching selection/equality. They connect to the
exact remaining native implication in MatchingReflection.md. The reflection
admission is still present, as are the three sufficient-flip admissions.

Fresh/continuation/reuse pass both checkers for all nine results. The rounded
view runs (`m3-reflection-views`, `m3-reflection-views2`) have failed aggregate
status because subsequent targets failed; their preceding checked results are
valid. The corrected selection proof is `m3-selection-member2`.

| Report / final challenge | Fresh generated | Exported steps | Bytes | Target own calls |
|---|---:|---:|---:|---:|
| m3-row-realization4 | 351385 | 241514 | 2370077 | 12503 |
| m3-matrix-realization3 | 358418 | 247298 | 2428587 | 6565 |
| m3-chord-valuation2 | 692264 | 474730 | 4735888 | 8271 |
| m3-oriented-matchings / selection | 57694 | 40543 | 380624 | 5558 |
| m3-oriented-matchings / equality | 65480 | 46324 | 435128 | 7128 |

These totals overlap: each includes its prerequisites. The valuation's fresh
runtime is 0.366 s wall / 0.319 s CPU; saved-result reuse takes 6 calls,
4 exported steps and 40 bytes. Its construction supplies a finite Boolean
matrix once in the global proof, not once per concrete compiler case.

The tools caught three API/view mistakes without large runs: a broad theorem
name dispatch intercepted the new mask-selection lemma; a rounded membership
needed an explicit roundBool definition/evaluation equation; and conditional
graphApply rewriting needed object congruence, since it is not a pointwise
primitive. Exact local conversions fixed those boundaries. Row/matrix
representability uses the existing list induction and graph interfaces; the
matching orientation laws use only order cases and involution. No compiler
trace or soundness induction was introduced. Workspace remained about 3.0 GB.

Final regression: `make -j2 check-four-color-finitary` passed all **308**
fresh/reused proofs with both checkers, plus binder/normalization/stream tests
(`build/four-color/m3-reflection-finitary.log`). No full-catalog run was launched.

## M3.10: masked-factor semantics and integrated coverage reflection (2026-11-27)

Proved `color-mask-bit-member`, `color-chord-round`,
`color-matching-factor-selected`, and `color-matching-coverage-reflection`.
An isolating chord valuation forces any successful matching to equal the chosen
one. Chord bit agreement is precisely membership agreement of the mask
selection. Conversely, that agreement witnesses a true product. The zero mask
and the closed polynomial cover then supply an actual semantic move. No new
compiler trace, matching enumeration, or correctness induction was introduced.

The compiler obtains coverReflection from the ordinary theorem getter, retaining
its exact native application body. The shared matching view exposes the existing
checked function/domain/range facts to reflection rather than duplicating their
unpacking. The remaining three core admissions are the sufficient-flip rules.

Verification:

- `m3-masked-chord2`: the two local observation laws, all three proof-dev modes.
- `m3-factor-selected9`: fresh 753,933 generated (27,778 target), 502,571
  exported steps / 5,022,925 bytes. Saved-result reuse is 6 calls / 4 steps.
- `m3-coverage-reflection2`: fresh 884,937 generated (878,649 named preparation,
  6,278 target, 10 outside), 579,711 exported / 5,800,627 bytes. Continuation
  871,086 generated; saved-result reuse 6 calls / 4 steps / 40 bytes.
- All **312** finitary challenges pass fresh/reuse with both checkers, plus the
  binder, normalization and stream regressions (`m3-reflection-finitary3.log`).
- Current native wheel batch `m3-reflection-native6`: 3 admissions,
  4,434,163 generated / 1,970,820 exported / 20,214,614 bytes; 2.05 CPU s,
  428,052 KiB peak RSS. Relative to `m3-factor-native3`: +95,033 generated,
  +58,429 exported, +706,238 bytes. All added work is shared preparation;
  second-graph constructor preparation remains zero.
- `m3-reflection-catalog2`: cf001+cf004, 13 admissions, 6,374,181 generated /
  3,037,293 exported / 40,508,096 bytes; both checkers pass.
- `m3-reflection-prefix.log` and `m3-reflection-sharing.log`: fresh/reload byte
  identity, corrupt-prefix rejection, raw/pruned/pipe, mirrored sources and
  fixed admission inventories pass. Source obligation DAG validates.

Friction: local theorem applications needed explicit folded views for roundBool,
isList, named domain, and projection aliases. Those were solved at their API
boundaries, without broad unfolding. A duplicated chord-view derivation in the
reverse proof was removed before the 312-challenge regression. Admission audit
counts in the producer, runner and integration tests were reduced by exactly
one. Two early native trials used the old binary; they are not evidence for the
new integration. The rebuilt runs listed above are authoritative.

Next: M3.11, compose count/trace validity, the mask-action/trace-flip equality,
palette transport and predecessor universal with diagram-cover-good, then
replace the three remaining native sufficient rules. Do not wrap these
semantic inferences in a recursive derivation predicate.


## Before M3.11 integration (2026-11-27)

# Four-color continuation

## Status (2026-11-27)

**M1, M2 and M3.1–M3.10 are complete and independently checked.**
M3.11 remains open. This is not an ordinary-theory proof of 4CT.
The experimental two-graph wheel now uses **3** global admissions:
the three sufficient-flip rules.
No per-input admissions were added. The full catalog has not been rerun.

The compiler now uses **semantic first-chord choices**, not a partner-state
iterator. Its empty/last/next equations are ordinary finitary proofs. The old
iterator definition, saturation/accumulator proofs, public challenges and
`partner-iteration.c` have been removed. The C algorithm applies the semantic
rules directly; no iterator-equivalence theorem was introduced.

Plans: [M3 contracts](MathematicalStages.md#m39),
[semantic choice interface](MathematicalStages.md#semantic-first-partner-interface),
[obligation DAG](mathematical-plan.json), [history](ContinuationHistory.md).

## Next consumer: M3.11 sufficient-flip rules

The first-chord factor theorem is proved and replaces its native admission:

    factor(cons(v,R)) = choices(v,(R,empty)).

It uses raw Boolean upper bounds in both directions, semantic weighted
decomposition, and reconstruction. There is no new induction, execution trace,
or bijection between matching enumerations. The two weighted factor bound
applications in the reverse direction quantify the two smaller matchings.

The exact native `colorClosedMoveCover(X,Y) ->
colorSemanticMoveCover(X,Y)` schema at sufficient-flips.cpp's coverReflection
is now proved and obtained through the ordinary getter.
The closed cover universally quantifies chord-row data in `colorMoveCover`.
The semantic cover is `matchingCover(length(X), colorMoveSelections(Y))`.
The finite row/matrix realization and isolating chord valuation are now proved.
Rounded product/factor/coverage views and oriented matching equality/selection
are also proved. The masked factor equals matching-compatible selection under
that valuation; move and matching quantifiers close reflection. Exact argument and
contracts: [MatchingReflection.md](MatchingReflection.md).
`colorMaskSelection` uses
setSelect (and therefore rounds arbitrary bits). Do not silently assume bits
are propositions. See [M3.10](MathematicalStages.md#m310).

M3.11 applies semantic cover/goodness to predecessor-goodness facts. Preserve
the native `q = good && q` form and its packed model parameter. The code-good
guard already supplies source trace validity; do not reconstruct that validity
from the count/XOR predicate. The count supplies length and active-port
cardinality. The predecessor universal supplies a valid mask and goodness after
a palette action. Use mask-action/trace-flip equality and palette-good to supply
the guarded `diagram-code-cover-good` rule.
The native goodness is code-good on the first model projection; it is already
semantic (the seed OR equation is an absorption theorem, not its definition).
No recursive certificate of Kempe derivations is needed.

The direct `diagram-code-cover-good` and `diagram-code-palette-good` rules are
proved (`sufficient-laws.c`). Each opens a closed Kempe family containing the
source trace, uses the existing cover/palette hit theorem, and applies the
predecessor's semantic goodness to that same family. The family supplies the
chosen trace's validity. The generator will compose these rules; there is no
recursive derivation predicate or soundness induction over an execution trace.

`trace-space-shape` supplies list validity, length `toNat(n)`, nonzero image
and `toTrace(t)=t` from `t ∈ traceSpace(n)`, by image witnesses and function
properties. `color-mask-valid-selection` identifies selected indices with
in-range equality of the mask entry to true. `trace-active-views` identifies
`traceActive(t,d)` with both the count's selection and the mask action's
selection (which adds redundant nonzero membership).

All eighteen `four_color_mask_trace(s,d,p)` laws are now proved and tested in
`color-mask-trace`. The guard is source trace membership in
`traceSpace(length(source))`, mask validity, and flipped-trace membership in
that same space. The conclusion equates the compiled mask action with
`tracePalette(traceFlip(source,(d,maskSelection(mask))),paletteGraph(p))`.
The second validity premise is necessary because tracePalette totalizes its
input; obtain it from the closed Kempe family, not from an assumption that
every arbitrary flip preserves traces. `mask-trace.c` uses function-graph
extensionality and the above direct views; it has no execution-trace induction.

Next: assemble the three sufficient-flip rules and replace their admissions.
Under code-good's guard, use trace-space-shape for validity and length. Convert
space membership at the ring length to membership at the trace's own length
(the `space_normalized` proof in color-words.c already supplies the required
`traceSpace(toNat(n))=traceSpace(n)` equation). Open the count once and use the
first active view to identify its cardinality. For each mask in moveSelections,
take its move witness, eliminate the predecessor universal, then split its six
palette alternatives. Assume the chosen flip's code-good guard, apply its
mask-trace law, and use the direct code-palette rule. The code-cover rule closes
the original code-good. Finally produce the exact native `q = good && q` form.
No new admissions have been removed by these helpers yet; M3.11 is incomplete.

## Reusable interfaces

- `matchings.c`: `matching-first-decomposition`, `matching-first-reconstruction`,
  `matching-shift-forward`, `matching-pair-reconstruction`,
  `matching-first-round-trip`. Argument layouts in [MatchingTransport.md](MatchingTransport.md).
- `matching-folds.h`: raw matching factor/product fold views; product interval,
  chord restriction, zero-mate weight, chord/product/factor normalization;
  coverage equations and native adapters.
- `matching-choices.c`: `color-matching-suffix-cons` (function extensionality),
  `color-matching-choices-shift` (two-port summand translation),
  `color-matching-choices-next` (disjunction decomposition), first-weight,
  first-offset, cons-slices, cons-join and the complete factor-cons equation.
  No iterator state. `matching-folds.c` has raw and weighted factor upper bounds.
- `matching-reflection.c`: finite row and matrix realization, and
  `color-chord-valuation`. For n=toNat(X), any graph Y has row data with weight
  eq(j,graphApply(Y,i)) on every i<j<n. Only row representability uses list
  induction; the matrix and valuation are direct applications.
- `matchings.c`: `matching-oriented-selection` and `matching-oriented-equality`
  extend increasing-edge facts to the whole involution by order and symmetry.
- `matching-weights.c`: weighted decomposition/reconstruction, product cut,
  transport to a functional supergraph, and chord/product interval translation. The slice is
  `functionGraph(n, b. graphApply(toList(W), offset+b))`; the translated graph
  is `graphConjugate(naturalShift(n,offset),M)`. Both sides use the same total
  word lookup, so no bound on the original word's length is needed.
- `mask-index.c`: reverse-index bound, translation, prefix/remainder partition
  and common-offset invariance (by additive cancellation).
- Lists: `list-prefix-graph-cons`, `list-tail-prefix-graph`, `natural-or-fold-head`,
  `natural-or-fold-congruence`; raw finite-fold image/union/product/scale laws.
- Cardinals: `finite-subset-split`, using the existing finite disjoint union law.
- `counted-trace.h`, `predecessor-laws.h`, `color-bits.h`: existing proved count,
  trace, predecessor and XOR interfaces. Native getters validate exact bodies.

Keep named operations folded. `graphApply` outside its domain is arbitrary,
so suffix transport must prove its index bounds. Use object congruence for
list/function constructors, not an assumed ite law for opaque set constructors.
Prepare prerequisites before fold scopes. A parity two-step preparation bug
was fixed by proving the local alias equations before transitivity; retain
fresh and populated-state checks.
When changing the data view from `(p0(X),p1(X))` to X, prove the equality of the
two chord applications explicitly before propagating into a fold. The chord
only reads the projections; pair eta itself is invalid. Generic matching inside
the fold previously spent 19k avoidable calls on this conversion.

## Latest verification and costs

`m3-mask-trace7`: all eighteen action equalities pass fresh/continued/reuse and
both checkers. Fresh: 564,369 generated / 296,652 exported / 2,932,047 bytes;
continuation: 556,782 generated with the same export; reuse 6 calls / 4 steps.
Fresh generation: 0.265 s wall / 0.260 s CPU on this machine.
This includes all named prerequisites and all eighteen fixed proofs, not
per-graph work. `m3-trace-active-views3`: fresh 61,276 / 42,015 / 392,885;
`m3-mask-valid-selection4`: fresh 41,417 / 27,755 / 259,653. No native hot-path
change has been made yet, so do not present these as a batch-cost comparison.
`build/four-color/m3-mask-trace-finitary.log`: all **318** finitary challenges
pass fresh/reused proofs and both checkers, plus binder/normalization/stream
regressions. Workspace remains about 3.0 GB.

Workflow note: the action equality needed explicit preparation of constant
nonzero/four-color sets and intersection/select context laws. Keep them in the
operator bundle; fresh checking caught the missing transports. Scoped unfolding
is needed only when identifying the top-level action or unary normalizer alias
with its explicit graph body. Do not unfold traceSpace or recursive operations
to resolve these aliases.

`m3-code-good2`: both semantic step rules pass fresh/continued/reuse with both
checkers. Fresh cover: 38,567 generated / 26,150 exported / 244,485 bytes;
fresh palette: 29,234 / 20,009 / 186,877. Palette after cover: 4,678 / 3,267 /
30,235. `m3-trace-space-shape6`: fresh 51,508 generated / 35,231 exported /
329,635 bytes; continuation 50,347 generated with the same export; reuse 6
calls / 4 steps. These include shared prerequisites and are not native rule
application costs. No new admission has been removed by these helpers yet.
`build/four-color/m3-semantic-step-finitary.log`: all **315** finitary challenges
pass fresh/reused proofs with both checkers, plus binder/normalization/stream
tests. The function-library test passes 182 checks, including the new general
product-projection bound used to obtain a color word's image bound.

`m3-coverage-reflection2`: reflection passes fresh/continued/reuse and both
checkers. Fresh: 884,937 generated (878,649 prerequisite / 6,278 target / 10
outside), 579,711 exported steps / 5,800,627 bytes. Reuse: 6 calls / 4 steps.
`m3-factor-selected9` checks the masked-factor equivalence in all three modes.
`m3-masked-chord2` checks the raw-bit and rounded-chord views.
`build/four-color/m3-reflection-finitary3.log`: all **312** finitary challenges
pass fresh/reused proofs, both checkers, and binder/normalization/stream tests.

`m3-reflection-native6`: checked two-wheel batch, **3** admissions,
4,434,163 generated / 1,970,820 exported / 20,214,614 bytes; 2.05 CPU seconds,
428,052 KiB peak RSS. Relative to `m3-factor-native3`, replacing the admission
adds 95,033 generated calls, 58,429 exported steps and 706,238 bytes. This is
shared mathematical preparation: second-graph constructor preparation remains
zero. No extra traversal or per-cover runtime rule was added.
`m3-reflection-catalog2`: cf001+cf004, 13 admissions, 6,374,181 generated /
3,037,293 exported / 40,508,096 bytes; both checkers pass and second-graph
constructor preparation is zero. Sharing and prefix reload regressions pass,
including raw/pruned/pipe exports, mirrored sources, byte-identical fresh/reload
proofs, and rejection of corrupt or incompatible prefixes.

`m3-chord-valuation2`: fresh/continued/reuse pass both checkers. Fresh:
692,264 generated (683,983 prerequisite / 8,271 target / 10 outside),
474,730 exported steps / 4,735,888 bytes, 0.366 s wall / 0.319 s CPU.
`m3-row-realization4`, `m3-matrix-realization3`, `m3-oriented-matchings`,
`m3-reflection-views`, `m3-reflection-views2`, `m3-selection-member2` record
the nine supporting challenges. The first two view runs stopped on later
challenges; their preceding product/factor/coverage results passed all three
modes, and the failed targets were corrected and rechecked separately.
These were the earlier shared preparation costs before native integration.
`build/four-color/m3-reflection-finitary.log`: all **308** finitary challenges
pass fresh/reused proofs, both checkers, and binder/normalization/stream tests.

`build/proof-dev/m3-factor-complete` checks factor-cons fresh/continued/reuse
with both checkers. Export: **817,471 steps / 8,214,216 bytes**, including
shared preparation. Fresh construction takes 1,290,371 generated calls;
saved-result reuse takes 6 calls / 4 exported steps / 40 bytes. The preceding
`m3-factor-cons` run attributed 15,235 calls to the final target itself.
Use `proof-dev.py latest four-color-finitary` for the retained current state.

Controlled cut optimization (`m3-product-cut-detail` -> `m3-product-cut-direct`):
19,095 fewer generated calls, 5,173 fewer exported steps, 52,415 fewer bytes.
The four assembly laws were reverified after this optimization.

`build/four-color/m3-factor-finitary2.log`: all **299** finitary challenges pass
fresh/reused proofs with both checkers and binder/normalization/stream tests.
`m3-factor-native3/summary.json`: two-wheel batch, 4 admissions, 4,339,130
generated / 1,912,391 exported / 19,508,376 bytes; second-graph constructor
preparation is zero. `m3-factor-catalog2/summary.json`: cf001+cf004, 14 admissions,
6,275,907 generated / 2,978,818 exported / 39,733,477 bytes. Both batches pass
both checkers. These are small integration tests, not a full-catalog estimate.
Sharing and prefix-reload regressions pass (including byte-identical fresh/reload
proofs and rejection of corrupt/incompatible prefixes). The 179 graph-function
checks pass, including folded image-alias reuse. Older measurements are in
[ContinuationHistory.md](ContinuationHistory.md).
Workspace about 3.0 GB. No catalog-sized runs.

Reproduce the latest valuation milestone:

```sh
python3 tools/proof-dev.py four-color-finitary color-chord-valuation --fragment finitary --mode verify --profile
```


## M3.11 checked integration, archived after M4.2 (2026-11-27)

## Completed M3.11 interface

`sufficient-laws.h` provides the three shared `four_color_sufficient_native`
rules in the unchanged native form `q = good && q`. The compiler retrieves
them once; subsequent graph constructors do no preparation. The body is
semantic diagram-code goodness throughout.

The proof opens goodness's validity guard, uses `trace-space-shape` and
`trace-active-views` to identify the count, selects a move from semantic coverage,
then combines its predecessor goodness with one of six palette actions.
`color-mask-trace` identifies each action with the semantic flip and palette;
the code-palette and code-cover rules finish the inference. Selected-flip
validity comes from its goodness guard/closed family, not an assumption that
arbitrary flips preserve traces. No induction on Kempe derivations is used.

`color-predecessors-semantic` identifies the raw Boolean conjunction with the
universal proposition. It uses `natural-and-fold-round-map` and the proved
roundedness of the goodness predicate. This shared Boolean-fold law is the
only new induction in this final assembly.

Important reusable interfaces: `matching-folds.h` (raw and weighted matching
equations, semantic reflection); `predecessor-laws.h`; `sufficient-laws.h`;
`mask-trace.c` (18 action laws); `color-words.h` (trace-space views).
See [M3.11](MathematicalStages.md#m311) for contracts and integration costs.

## Latest verification

`build/proof-dev/m3-sufficient-final/report.json`: all three rules checked
fresh, continued, and reused with both checkers. Fresh: 868,909 generated /
492,328 exported / 4,928,080 bytes; reuse: 6 calls / 4 steps / 40 bytes.
Use `proof-dev.py latest four-color-finitary` if managed retention retires it.

Native two-wheel `build/four-color/m3-sufficient-native4/summary.json`:
5,282,107 generated / 2,117,918 exported / 21,875,133 bytes; zero admissions;
2.630 CPU seconds; 461,056 KiB peak RSS. M3.10 baseline export was 1,970,820
steps / 20,214,614 bytes with three admissions.

Catalog `build/four-color/m3-sufficient-catalog/summary.json` (cf001+cf004):
7,240,442 / 3,369,130 / 44,932,308; ten admissions; 5.149 CPU seconds;
619,800 KiB RSS. Baseline: 6,374,181 / 3,037,293 / 40,508,096 with thirteen
admissions. Both batches pass both checkers; second-graph constructor cost is
zero. These are shared-library integration costs, not full-catalog estimates.

`build/four-color/m3-sufficient-finitary.log`: 320 fresh/reused proofs, both
checkers, binder/normalization/stream tests. Sharing and prefix-reload tests
pass, including byte-identical fresh/reloaded proofs and rejection of altered
prefixes (`m3-sufficient-sharing.log`, `m3-sufficient-prefix.log`).
The list-library suite also passes all 108 challenges fresh, continued and
reused (`m3-sufficient-lists.log`), including the generic rounded-fold law.
Extension, selected-input, and all 18 template-sharing comparison modes pass
both checkers (`m3-sufficient-extension.log`, `m3-sufficient-selection.log`,
`m3-sufficient-template-sharing.log`). Full in-memory pruning uses a 1.5 GiB
address-space test cap (752,692 KiB peak RSS); bounded-window modes retain the
1 GiB cap (207,712 KiB peak RSS for the default four-graph comparison).
The plan tool still labels aggregate/cross-family contract nodes as blockers;
the checked theorem reports and zero-admission native core test are the evidence
for completion, not that tool's aggregate availability label.

Workflow friction: native initialization exposed an explicit unary mask-selection
alias retained in an earlier membership theorem. Prepare unary evidence before
constructing endpoints and align the backward implication through a kernel
proof. The new equivalence diagnostic identifies the mismatched endpoint.
No unrestricted unfolding or validation relaxation was needed. Workspace ~3 GB.
Observation preparation is now separated from concrete native application
counters; this changes attribution only, not generated proof operations.

Reproduce:

```sh
python3 tools/proof-dev.py four-color-finitary color-sufficient-flips --fragment finitary --mode verify --profile
python3 tests/test-four-color-sharing.py
python3 tests/test-four-color-prefix.py
```

## 2026-11-27 — M4.10 completed: structural witnesses imply planarity

Added `orbit-predecessor`, dense occurrence-to-orbit membership, the direct
indexed-head theorem, six head-count/orbit-cardinality adapters, and the two
final structural-map theorems. Each final conclusion is the original check
implying `isFiniteMap(structureMap(...)) && mapPlanar(structureMap(...))`.
No assumptions, axiom changes, computational interface changes or concrete
per-graph traversals were introduced.

The indexed argument uses the invariant cycle table and the existing
rank-descent theorem: absence of the head forces every orbit member to have a
predecessor with strictly smaller position. Node/face heads and larger edge
endpoints then instantiate one representative-cardinality theorem. The Euler
assembly uses the already proved raw validity and ranked connectedness.
M4.11's patch fields still prevent removal of the whole structure-soundness
admission; this milestone does not claim that larger result.

`build/proof-dev/m410-complete/report.json`: all eleven new results pass
continuation, fresh finitary construction and reuse, with both checkers.
The continuation chain starts from bare axioms: 1,220,452 generated calls,
825,450 exported steps, 9,532,861 bytes, 4.29 generation CPU seconds. Named
preparation owns 1,009,145 calls, targets 211,237, outside 70. These partition
calls; inclusive dependency costs are not summed. Reuse costs six calls/four
steps per result.

Independently fresh final proofs (alternative runs, not additive costs):

| Theorem | Generated | Exported | Bytes | Generation CPU |
|---|---:|---:|---:|---:|
| `structure-map-planar` | 1,015,600 | 648,364 | 6,496,677 | 1.22 s |
| `indexed-structure-map-planar` | 976,056 | 625,913 | 6,269,785 | 1.39 s |

With the preceding count proofs in the continuation state, dense final assembly
owns 16,806 calls (129,804 named preparation, six outside); indexed owns 16,384
(23,508 named preparation, six outside). The intermediate proof-development
states sometimes preload more recipes, so earlier trial export counts are not
used as the end-to-end measurement.

Workflow: the managed proof runner and structural mismatch diagnostics made
small binder-interface failures local. Named `graphApply` versus its raw
choice definition needed scoped equality conversions at quantifier/selection
boundaries. No broad normalization or higher proof budgets were needed.
Every fresh run verified prerequisite order independently. Token usage was
not measured; no telemetry counter was available.

The broader suite also passed: `build/four-color/m410-final-finitary.log`
records 384 fresh/reused proofs with both checkers and no admissions, plus
cache-disabled, binder, normalization and stream regressions. A first run
reached the older raw regressions before the 180-second bound expired; the
300-second rerun completed. Its abandoned temporary output was removed.
Workspace at completion is about 3.0 GB; no full-catalog experiment was run.
## M4.3.1 and M4.3.2 completed (2026-11-27)

The named map relabeling operation conjugates the three raw permutations.
The graph library supplies inverse readback and conjugation of a permutation.
The proof transports the triple-product identity in edge, face, node order
and derives the public selectors from raw validity. Empty and identity
relabellings exercise the generic validity and value interfaces.

Leastness gives pointwise orbit and component transport in both directions
through the carrier bijection. Family representatives recover the image
equations and a function graph on the old family supplies the cardinality
equalities. This uses a global semantic proof and introduces no admissions.

All 24 continuation, fresh and reuse certificates passed `check-solution`
and `build/four-color/independent-check`. The managed report is
`build/proof-dev/m432-verify/report.json`. Fresh measurements include
prerequisite generation and overlap.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| map-relabel-valid | 515,549 | 361,972 | 3,589,759 | 0.265 |
| map-relabel-values | 540,007 | 378,212 | 3,754,119 | 0.316 |
| map-relabel-empty | 525,519 | 367,632 | 3,653,635 | 0.366 |
| map-relabel-identity | 572,782 | 397,716 | 3,952,940 | 0.267 |
| orbit-relabel | 102,026 | 71,881 | 673,314 | 0.068 |
| map-relabel-component | 615,756 | 424,870 | 4,225,408 | 0.319 |
| orbit-family-relabel | 375,307 | 257,021 | 2,525,920 | 0.220 |
| map-relabel-component-family | 644,138 | 443,313 | 4,412,253 | 0.320 |

Saved reuse cost six calls and four exported steps per challenge. Scoped
folds kept the finite and orbit predicates stable during binder evaluation.
The bounded mismatch diagnostic exposed a missing target argument in the
component family view. Workspace size stayed below 5 GB and the full
catalog suite was outside this verification run. Token usage was unmeasured.

## M4.3 completed (2026-11-28)

The normalized relabeling consumer derives raw validity and preserves
eligibility, colorability and minimality. The proof transports each Euler
count under an explicit bijection, transfers the three local geometric
predicates and uses a finite replacement of the clamped coloring values.
Minimality uses equality of the dart-cardinality threshold under the
quantifier over smaller maps. The wrapper compares with the normalized
source under the original carrier bijection premise.

Both checkers accepted all 57 continuation, fresh and reuse certificates.
The managed report is `build/proof-dev/m43-verify/report.json`. Fresh
measurements include overlapping prerequisites.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| map-coloring-clamped-value | 29,807 | 19,615 | 183,049 | 0.022 |
| map-coloring-clamped-finite | 334,277 | 237,080 | 2,326,644 | 0.171 |
| map-relabel-colorable | 597,515 | 410,637 | 4,083,318 | 0.272 |
| map-relabel-euler | 717,889 | 484,931 | 4,833,627 | 0.323 |
| orbit-relabel-cardinality | 338,997 | 238,193 | 2,335,202 | 0.176 |
| map-relabel-plain | 576,422 | 395,245 | 3,927,535 | 0.274 |
| map-relabel-bridgeless | 605,828 | 413,202 | 4,109,316 | 0.276 |
| map-relabel-precubic | 615,034 | 401,277 | 3,989,252 | 0.326 |
| map-relabel-eligible | 785,010 | 516,461 | 5,155,802 | 0.378 |
| map-relabel-minimal | 831,357 | 542,302 | 5,419,268 | 0.430 |
| map-relabel-normal | 877,697 | 554,464 | 5,550,853 | 0.429 |

The scoped raw graph view resolves the application boundary between the
graph-library readback equations and the folded public coloring predicates.
The fresh and saved-result runs cover both construction orders. The full
finitary suite was outside this run. Workspace size stayed below 5 GB.

## M4.4.1 and M4.4.2 completed (2026-11-28)

Reflection validity follows from the native node equation
`n*(x)=e(f(x))`, which reduces the reflected triple product to the
edge involution. Double reflection yields the constructed record of
the original projections. A raw map object need not equal its pair
of projections. The mirror coloring theorem uses the same clamped
coloring object in both directions, including nonfunctional objects.

An onto closed restriction supplies inverse closure. Orbit and component
leastness give the set equations, and representative transport gives
the family equations. Euler, eligibility and minimality use those
families and the node relabeling by the edge permutation.

Both checkers accepted all 51 continuation, fresh and reuse certificates.
The managed report is `build/proof-dev/m442-verify/report.json`. Fresh
measurements include overlapping prerequisites.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| map-inverse-values | 33,576 | 24,554 | 230,408 | 0.033 |
| map-mirror-node-value | 52,282 | 36,899 | 345,053 | 0.033 |
| map-mirror-valid | 106,653 | 74,096 | 695,033 | 0.065 |
| map-mirror-involution | 121,458 | 80,871 | 758,796 | 0.065 |
| permutation-closed-inverse | 564,104 | 394,661 | 3,921,657 | 0.267 |
| orbit-inverse | 579,064 | 404,972 | 4,027,907 | 0.268 |
| orbit-family-inverse | 582,128 | 407,357 | 4,051,948 | 0.269 |
| map-mirror-coloring | 136,280 | 85,545 | 803,072 | 0.070 |
| map-mirror-colorable | 149,558 | 92,119 | 864,769 | 0.069 |
| map-mirror-closed | 644,654 | 446,042 | 4,441,495 | 0.321 |
| map-mirror-component | 683,754 | 469,905 | 4,683,337 | 0.322 |
| map-mirror-components | 690,593 | 472,781 | 4,712,497 | 0.323 |
| map-mirror-planar | 776,753 | 520,792 | 5,197,430 | 0.375 |
| map-mirror-bridgeless | 655,425 | 447,051 | 4,457,149 | 0.325 |
| map-mirror-precubic | 702,449 | 472,910 | 4,718,786 | 0.326 |
| map-mirror-eligible | 823,733 | 539,877 | 5,391,928 | 0.428 |
| map-mirror-minimal | 863,421 | 557,176 | 5,567,409 | 0.428 |

The colorability witness needed the constructor scope for the folded
coloring predicate so the existential body kept its named head. The
workspace stayed below 5 GB.


## M4.4.3 completed (2026-11-28)

The mirror ring preserves the node-cycle and unique perimeter, boundary face
arities and simplicity, and the face band and kernel. The bounded cyclic
successor has an inverse, giving one-step rotation laws on perimeter
predicates and color traces. The chosen-dart rotation belongs to M4.7.

Both checkers accepted all 66 continuation, fresh and reuse certificates.
The managed report is `build/proof-dev/m443-verify/report.json`. Fresh
measurements include overlapping prerequisites.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| ring-reverse-index-involution | 614,525 | 419,757 | 4,181,921 | 0.315 |
| ring-reverse-cyclic-index | 630,493 | 430,925 | 4,295,046 | 0.316 |
| ring-mirror-shape | 31,888 | 21,947 | 204,803 | 0.034 |
| ring-mirror-at | 47,282 | 37,382 | 352,315 | 0.035 |
| ring-mirror-range | 639,844 | 435,453 | 4,338,188 | 0.318 |
| ring-mirror-steps | 737,365 | 500,188 | 4,996,227 | 0.370 |
| ring-mirror-node-cycle | 770,064 | 517,630 | 5,171,167 | 0.371 |
| ring-mirror-perimeter | 784,484 | 524,560 | 5,241,861 | 0.372 |
| map-face-orbit-step | 594,863 | 411,476 | 4,092,945 | 0.273 |
| map-mirror-face-orbit | 645,983 | 441,421 | 4,399,695 | 0.324 |
| ring-mirror-face-orbit | 801,894 | 515,011 | 5,145,899 | 0.425 |
| ring-mirror-simple | 862,440 | 558,727 | 5,589,874 | 0.426 |
| ring-mirror-arities | 813,644 | 520,727 | 5,204,976 | 0.428 |
| ring-mirror-kernel | 823,693 | 532,519 | 5,321,334 | 0.429 |
| ring-cyclic-inverse | 634,456 | 432,572 | 4,311,740 | 0.329 |
| ring-rotate-shape | 32,003 | 22,032 | 205,551 | 0.049 |
| ring-rotate-at | 25,072 | 18,494 | 172,435 | 0.032 |
| ring-rotate-range | 650,553 | 443,547 | 4,418,694 | 0.334 |
| ring-rotate-perimeter | 687,116 | 467,921 | 4,664,966 | 0.383 |
| ring-rotate-simple | 700,275 | 475,282 | 4,740,318 | 0.334 |
| ring-rotate-quasicubic | 656,621 | 448,025 | 4,465,476 | 0.335 |
| ring-rotate-trace | 680,936 | 462,426 | 4,608,456 | 0.336 |

Unary context laws for list length, normalization and rotation keep
the rotated trace in the same folded form during fresh construction.

## M4.12b.1 raw validity (2026-11-28)

Every dart of a normalized map implies raw validity by the empty default.
Embeddability supplies a dart through the radius-two witness in the region.
These results apply to arbitrary raw inputs, including malformed maps.

Both checkers accepted all 6 continuation, fresh and reuse certificates.
The managed report is `build/proof-dev/m412b-valid-complete/report.json`. Fresh
measurements include overlapping prerequisites.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| embedding-dart-valid | 8,588 | 5,465 | 50,686 | 0.008 |
| embedding-patch-valid | 11,496 | 7,736 | 71,612 | 0.016 |

## M4.12b.1 native reflection decoding (2026-11-28)

The native conjunction folds give universal rows on the carriers named by
the checked lengths. At a source dart, the edge agrees with the target.
Cancelling the target face gives the source face as its inverse. Cancelling
the target node equation gives the inverse node conjugated by the common
edge. The native ring row, reverse index involution and edge involution
give the source list. The packed consumer `reflection-patch` obtains the
needed raw validity and plainness from embeddability.

Both checkers accepted all 15 continuation, fresh and reuse certificates.
The managed report is `build/proof-dev/m412b1-verify/report.json`. Fresh
measurements include overlapping prerequisites.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| reflection-rows | 218,628 | 152,982 | 1,473,365 | 0.114 |
| reflection-reverse-index | 622,792 | 414,127 | 4,124,562 | 0.366 |
| reflection-ring | 680,114 | 463,955 | 4,628,399 | 0.367 |
| reflection-map | 334,781 | 233,855 | 2,293,019 | 0.168 |
| reflection-patch | 789,753 | 527,453 | 5,274,329 | 0.469 |

A scoped expansion of graphApply aligns the native conjugate and the
graph-library image representation for the reflected record.

## M4.12b reflected occurrence and exclusion (2026-11-28)

The mirror transports embeddability on the same kernel. The carrier, edge
and face-orbit equations preserve regions, adjacency and R-link paths.
On a valid plain map `node(face(x))=edge(x)`, so a restricted R-link path
keeps its start. Off-ring cubicity uses node-size transport through the edge.
A kernel is closed under inverse face steps. The old preembedding commutes
with the original face at the inverse step, giving reflected face commutation
with the same witness. No injectivity of the preembedding graph is required.

Occurrence supplies an ambient dart through preembedding typing. Exclusion
therefore obtains raw ambient validity even on arbitrary quantified data.
The patch equality from the native table check and the ring normalization
equation put the occurrence in the exact source format. Mirror minimality
then closes native `reflectionCheck -> reflectionExclusion`.

Both checkers accepted all 45 certificates for the mirror embedding
primitives and all 24 for occurrence, normalization and exclusion, across
continuation, fresh finitary construction and reuse. Detailed reports are
`build/proof-dev/m412b-embedding-verify/report.json` and
`build/proof-dev/m412b-complete/report.json`. Fresh measurements below
include overlapping prerequisites.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| map-mirror-face-back | 116,515 | 78,613 | 736,920 | 0.064 |
| map-node-face-edge | 22,665 | 14,511 | 134,767 | 0.017 |
| map-mirror-node-cardinality | 687,178 | 470,605 | 4,694,599 | 0.367 |
| ring-mirror-quasicubic | 795,171 | 527,432 | 5,270,805 | 0.419 |
| embedding-mirror-rlink-connected | 702,167 | 470,451 | 4,691,334 | 0.378 |
| embedding-mirror-embeddable | 1,079,843 | 666,258 | 6,673,278 | 0.680 |
| embedding-occurs-ambient-valid | 12,953 | 8,859 | 82,276 | 0.016 |
| embedding-mirror-kernel-step | 682,000 | 464,843 | 4,635,622 | 0.366 |
| embedding-mirror-preembedding | 753,701 | 500,356 | 4,991,981 | 0.417 |
| embedding-mirror-occurrence | 1,154,517 | 703,199 | 7,044,672 | 0.620 |
| embedding-occurs-normal-ring | 28,534 | 19,763 | 184,478 | 0.038 |
| reflection-soundness | 1,338,396 | 799,311 | 8,030,953 | 0.772 |

The native reflection family now derives its fixed `checker-soundness`
schema through the ordinary theorem getter. Both `cf001` and `cf004`
passed the structural/coloring assembly suite and both checkers. The
suite also rejects modified permutation and ring rows, a shortened
table, and a reversed request without its actual source exclusion.
The native prefix caught folded-view mismatches in graph readback and
matching evenness. Checked alignment at those joins allows fresh
standalone and native construction orders to share the mathematical laws.

| Native combined certificate | Generated calls | Exported steps | Certificate bytes | Reflection admissions |
|---|---:|---:|---:|---:|
| cf001 | 10,070,554 | 4,484,263 | 59,580,781 | 0 |
| cf004 | 10,028,607 | 4,467,198 | 59,534,987 | 0 |

## M4.9.1 carrier cover and overlap (2026-11-28)

The conditional patch relation uses a constructed ambient/side record with
typed injective carrier graphs, ordered boundary lists and the four native
permutation preservation conditions. The mapped disk boundary lies in
the disk image. Thus the remainder image equation gives ambient cover
and intersection exactly the mapped disk boundary.

Both checkers accepted all six certificates across continuation, fresh
construction and reuse. Fresh `patch-cover-overlap` used 53,765 generated
calls, 38,018 exported steps and 356,031 bytes. See
`build/proof-dev/m49-cover-verify/report.json`.

## M4.9.1 seam and face transport (2026-11-28)

The boundary image theorem now consumes the general list-map image law.
Reversal preserves range and takes each bounded index to the reversed
one. The first seam proof matches a disk edge at i with the remainder
node step at R(S(i)). At arbitrary typed darts, injective readback reduces
both cross-boundary comparisons to equality with that matched remainder
dart. Off the disk boundary, both comparisons are impossible by edge-cycle
closure and exact image overlap.

The inverse edge equals node after face in any valid map, with no plainness
premise. Cancellation in the ambient node gives the off-boundary disk and
remainder face steps and the mixed face equivalence. These equations are
the consumer interface for coloring restriction and gluing.

Both checkers accepted all 48 finitary certificates in
`build/proof-dev/m491-complete/report.json`, including a rerun of
`reflection-soundness` after the native folded-view fixes, and the three
list-map image certificates in `build/proof-dev/m49-list-map-verify/report.json`.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| list-map-image | 51,595 | 32,803 | 306,152 | 0.032 |
| patch-boundary-images | 51,936 | 32,950 | 307,494 | 0.034 |
| patch-cover-overlap | 62,117 | 39,287 | 367,785 | 0.035 |
| patch-reverse-range | 650,250 | 436,599 | 4,348,396 | 0.320 |
| patch-disk-seam | 80,613 | 51,303 | 480,983 | 0.071 |
| patch-remainder-seam | 677,959 | 450,780 | 4,492,414 | 0.321 |
| patch-seam-step | 666,029 | 446,674 | 4,453,036 | 0.372 |
| patch-disk-edge-boundary | 660,542 | 449,909 | 4,486,907 | 0.324 |
| patch-seam | 764,540 | 492,102 | 4,917,494 | 0.375 |
| patch-disk-face-off-boundary | 732,730 | 476,631 | 4,759,459 | 0.377 |
| patch-remainder-face-off-boundary | 293,928 | 206,819 | 2,021,158 | 0.177 |
| patch-mixed-face | 798,847 | 509,268 | 5,091,313 | 0.428 |

The named ambient projection shares a projection alias with paired list
arguments. Leaving the simple projection definitions transparent avoids
blocking checked alignment through that alias.
The native integration through M4.9.1 verification, including setup for
M4.9.2, used 247,346 externally measured tokens. The active goal counter
went from 1,090,524 to 1,337,870, including failures and tooling.

## M4.9.2 patch colorings (2026-11-28)

The glued graph reads the disk injection's inverse on its image and the
remainder injection's inverse elsewhere. Agreement gives the same clamped
color wherever both readings apply. The mixed face equation completes the
remainder face case when the next dart lands on the seam. For restriction,
the disk face orbit's different-color darts are all off the boundary, so
ambient face invariance keeps that set forward closed. Orbit leastness
then proves the remaining boundary face law. The two side restrictions
agree by ambient application congruence.

Both checkers accepted all 24 continuation, fresh finitary, and reuse
certificates in `build/proof-dev/m492-verify/report.json`. Fresh costs:

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| patch-glue-disk-value | 35,868 | 21,680 | 202,575 | 0.033 |
| patch-glue-remainder-value | 57,656 | 35,699 | 334,125 | 0.034 |
| patch-glue-coloring | 881,404 | 552,444 | 5,527,141 | 0.467 |
| patch-disk-face-simple | 651,929 | 432,558 | 4,313,691 | 0.317 |
| patch-restrict-disk-value | 31,489 | 19,216 | 179,064 | 0.036 |
| patch-restrict-remainder-value | 31,489 | 19,216 | 179,064 | 0.020 |
| patch-disk-color-face | 795,667 | 511,492 | 5,115,147 | 0.420 |
| patch-restrict-colorings | 952,559 | 581,453 | 5,827,263 | 0.471 |

The proof reuses the checked inverse-image recipe and exact finite
orbit leastness. The standalone face law isolates the boundary case and
made it possible to verify the restriction without opening the patch's
geometric proofs again.

## M4.9.3 trace-based colorability (2026-11-28)

Indexed boundary matching reads the same ambient point at a remainder
position and the reversed disk position. The reversed color trace has
the original edge at R(S(i)), with its colors in the opposite order.
XOR commutativity gives one rotation of the reversed trace. A uniform
XOR translation aligns the two head colors. On each bounded successor
step, equal trace entries and XOR cancellation propagate alignment.
The pointwise contract also covers an empty boundary, which has no
index at which alignment is required.

From ambient colorability, restriction gives two colorings that agree at
the indexed seam and hence have compatible traces. In the other direction
the translated disk coloring preserves its face equalities and edge
inequalities. The checked matching and injectivity laws turn indexed
alignment into agreement on the entire overlap. The ordinary gluing
theorem constructs the resulting ambient coloring.

Both checkers accepted all 48 certificates in
`build/proof-dev/m493-verify/report.json` in the finitary fragment.
Fresh selected costs are below.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| patch-boundary-lengths | 36,989 | 23,715 | 221,801 | 0.033 |
| patch-boundary-match | 609,758 | 414,309 | 4,125,710 | 0.366 |
| color-reverse-trace | 749,431 | 470,334 | 4,688,662 | 0.420 |
| color-trace-shift-at | 145,410 | 82,695 | 781,083 | 0.123 |
| map-xor-coloring | 312,534 | 205,065 | 2,008,213 | 0.174 |
| patch-agreement-trace | 783,921 | 486,792 | 4,857,704 | 0.426 |
| patch-trace-agreement | 834,598 | 528,961 | 5,287,305 | 0.477 |
| patch-colorability | 1,156,646 | 684,024 | 6,865,557 | 0.578 |

The existing cyclic-index equations and group laws supplied the arithmetic
and XOR steps. Under the existential coloring binder, folding the trace
compatibility predicate keeps list/graph definitions at their semantic
heads. The fresh one-step rotation certificate retained the same byte
count as the M4.4 checkpoint. The cumulative goal counter moved from
1,337,870 to 1,608,920 between the earlier M4.9.1 checkpoint and this
verification, covering restriction and trace work and its diagnostics.

## M4.5.1 permutation skip (2026-11-28)

The surviving function graph bypasses z precisely when the old successor
is z. Injectivity rules out a return to z from a surviving point when z
is fixed. Skipping the inverse cancels the skip pointwise, which gives
injectivity and then exact image by finite endomorphism surjectivity.
Inverse readback gives equality of the inverse graph with the inverse skip.

The old orbit with z removed is closed under the skip. The new orbit
extended by z when its successor belongs to the new orbit is closed
under the old step. The two leastness applications identify the new
orbit exactly with the surviving part of the old one.

Both checkers accepted the 30 finitary continuation, fresh, and reuse
certificates in `build/proof-dev/m451-verify/report.json`. Fresh costs:

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| permutation-skip-value | 21,005 | 11,237 | 104,722 | 0.033 |
| permutation-skip-closed | 36,243 | 22,305 | 209,643 | 0.032 |
| permutation-skip-left-inverse | 43,083 | 24,568 | 230,913 | 0.033 |
| permutation-skip-valid | 576,721 | 400,784 | 3,987,334 | 0.317 |
| permutation-skip-inverse | 588,220 | 408,721 | 4,067,481 | 0.318 |
| permutation-skip-orbit | 599,604 | 416,480 | 4,146,913 | 0.319 |
| permutation-skip-singleton | 9,267 | 5,845 | 54,055 | 0.013 |
| permutation-skip-fixed | 33,036 | 20,072 | 188,378 | 0.037 |
| permutation-skip-bypass | 37,611 | 22,625 | 212,636 | 0.038 |

Preparing the generic graph recipes before local folds keeps their domain
and application views independent of callers. The goal telemetry moved
from 1,608,920 to 1,683,912 tokens across M4.5.1, including proof
diagnostics and checks.

## M4.5.2 coupled WalkupE (2026-11-28)

The coupled four-branch edge equals inverse face skip after inverse node
skip at every surviving dart. The checked inverse readbacks prove closure
and the surviving triple product. The ordinary finite map construction
theorem assembles the valid raw record and yields its four selectors.

Both checkers accepted 12 finitary certificates in
`build/proof-dev/m452-verify/report.json`, including the rerun of the
surviving permutation orbit law. Fresh costs:

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| map-walkup-e-edge-value | 23,653 | 13,125 | 122,611 | 0.032 |
| map-walkup-e-step | 627,293 | 432,045 | 4,305,589 | 0.316 |
| map-walkup-e-valid | 676,348 | 462,511 | 4,613,328 | 0.317 |

The abstract inverse equations avoided repeating the full triple product
in each edge case. A backtrace located an alias at the raw edge constructor.
Explicitly opening that head at the construction boundary resolved it.
The goal counter moved from 1,683,912 to 1,732,319 tokens.

## M4.5.3 cyclic Walkup and carrier count (2026-11-28)

Cycling the map fields sends (e,n,f) to (n,f,e). The rotated triple
product follows from the old inverse-node equation. WalkupN and WalkupF
are cyclic versions of the already checked WalkupE construction.
Their named pointwise laws give both ordinary skips and the coupled field.
The surviving carrier is finite, is a subset of the original carrier,
and its natural cardinality has the original cardinality as successor.

Both checkers accepted all 33 finitary certificates in
`build/proof-dev/m453-verify/report.json`. A further independent
check of the WalkupE certificate in `m453-walkup-record` confirmed
fresh challenge and proof hashes identical to M4.5.2. Fresh selected costs:

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| delete-dart-carrier-size | 487,694 | 338,391 | 3,352,096 | 0.266 |
| map-cycle-valid | 39,649 | 27,912 | 261,948 | 0.033 |
| map-cycle-orbits | 43,327 | 30,500 | 286,031 | 0.034 |
| map-walkup-n-valid | 684,059 | 465,378 | 4,639,012 | 0.319 |
| map-walkup-f-valid | 684,126 | 465,527 | 4,640,551 | 0.322 |
| map-walkup-e-values | 680,668 | 463,482 | 4,623,209 | 0.321 |
| map-walkup-n-values | 688,228 | 466,952 | 4,657,167 | 0.321 |
| map-walkup-f-values | 688,391 | 467,186 | 4,659,636 | 0.323 |

The pointwise templates keep their expression literals within the statement
builder's scope. The goal counter moved from 1,732,319 to 1,797,492 tokens,
including the cyclic and cardinal proofs and the initial accounting review.

## M4.6.1 ordinary skip counts (2026-11-28)

Erasing z from each old orbit is injective as a map of orbit families.
Two equal nonempty residuals give a common dart. The only old orbit
with empty residual is the singleton {z}. Every new orbit is a
residual by the exact surviving orbit equation. The full image
therefore equals the new orbit family, with a single empty set
adjoined exactly when p(z)=z. Finite insertion gives the count.
The WalkupE consumer substitutes the actual normalized node and face
fields in this theorem.

Both checkers accepted 15 certificates in finitary continuation,
fresh construction and reuse in `build/proof-dev/m461-verify/report.json`.
The accounting case table and the next proof arguments are in
[M4-Sol.md](M4-Sol.md#m461--accounting-contract-gate-and-skipped-orbit-counts).

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| orbit-fixed-singleton | 26,952 | 17,375 | 162,701 | 0.016 |
| skip-orbit-empty | 612,121 | 416,930 | 4,149,593 | 0.316 |
| skip-orbit-family | 674,045 | 456,529 | 4,551,914 | 0.317 |
| skip-orbit-count | 699,906 | 460,443 | 4,591,471 | 0.318 |
| map-walkup-e-skip-counts | 810,661 | 522,139 | 5,217,414 | 0.419 |

Orbit-family image witnesses avoided any enumeration of the carrier.
The singleton-orbit proof uses a closed carrier, so it also applies
to the step with absorbing endpoints needed by the successor-swap proof.
The cumulative goal counter moved from 1,797,492 to 1,872,004 tokens.

## M4.6.2 edge count and component regions (2026-11-28)

The coupled edge agrees with ordinary skip at a loop. Away from
loops it swaps the two surviving successors at the cuts. The
orbit proof uses the least closed sets of a step with both cuts
absorbing. The two sets partition the affected old edge orbits,
and finite insertion counts the unchanged and affected classes.

The union of the new components of the surviving node and face
targets is the original component minus the deleted dart. Clink
closure yields the same region using the inverse-node and face
targets. Old components disjoint from the region remain unchanged.

Both checkers accepted 12 edge geometry certificates in
`build/proof-dev/m462-edge-verify/report.json`, 18 edge accounting
certificates in `build/proof-dev/m462-count-verify/report.json`, and
27 region certificates in `build/proof-dev/m462-region-verify/report.json`.
Selected fresh costs follow.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| map-walkup-e-edge-swap | 659,982 | 451,605 | 4,503,965 | 0.317 |
| permutation-swap-orbits | 656,553 | 446,259 | 4,449,564 | 0.316 |
| permutation-swap-count | 690,826 | 472,854 | 4,721,896 | 0.317 |
| map-walkup-e-edge-count | 959,588 | 609,991 | 6,117,374 | 0.469 |
| map-walkup-e-component-region | 782,791 | 526,315 | 5,258,420 | 0.369 |
| map-walkup-e-clink-region | 811,399 | 539,741 | 5,395,476 | 0.422 |

The goal counter moved from 1,872,004 to 2,091,928 tokens through
the second check of the region certificates and initial partition
work. That scope includes failed proof attempts and runner use.

## M4.6.2 component counts (2026-11-28)

Unchanged components appear in both families, disjoint from the
new classes contained in the surviving old component. The affected
family is the union of singleton families of surviving seed classes.
The size is zero at a barb, one in the ordinary case, and two when
the two surviving seeds have distinct classes. The seed-join law
forces a crossed nonloop in the last case. Counting the old insertion
and the new disjoint union gives the two total cardinality equations.

Both checkers accepted 15 certificates across continuation, fresh
construction and reuse in `build/proof-dev/m462-components-verify/report.json`.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| map-walkup-e-seed-joins | 894,912 | 579,035 | 5,796,327 | 0.416 |
| map-walkup-e-component-partition | 805,682 | 537,263 | 5,370,638 | 0.417 |
| map-walkup-e-component-seeds | 837,140 | 547,704 | 5,475,300 | 0.417 |
| map-walkup-e-affected-count | 1,007,362 | 637,806 | 6,393,510 | 0.469 |
| map-walkup-e-component-count | 810,820 | 540,087 | 5,398,114 | 0.420 |

Image monotonicity handled the region equality without recomputing
the component selector's binder body. The goal counter moved from
2,091,928 to 2,227,479 through the component verification and the
initial Euler accounting design.

## M4.6.2 Euler correction equations (2026-11-28)

The left proof expresses both Euler sides relative to the
surviving dart count and two copies of the unchanged component
count. The affected family contributes twice its cardinality.
The right proof uses the three orbit-count laws. The map product
forces all three fields to fix a dart whenever two do, leaving
one or three fixed fields in the loop case. Associativity and
commutativity collect the integer offsets. The numeral prover
checks the remaining constant sums and correction ordering.

Both checkers accepted 15 certificates in continuation, fresh
construction and reuse in `build/proof-dev/m462-euler-verify/report.json`.
This includes a fresh check of the affected-count proof after it
started using the shared two-fixed-fields lemma.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| map-walkup-e-two-fixed | 40,139 | 27,635 | 259,582 | 0.033 |
| map-walkup-e-affected-count | 1,010,837 | 638,557 | 6,401,256 | 0.466 |
| map-walkup-e-dart-count | 702,384 | 469,511 | 4,682,117 | 0.367 |
| map-walkup-e-euler-left | 1,162,733 | 719,854 | 7,226,338 | 0.569 |
| map-walkup-e-euler-right | 1,083,927 | 670,107 | 6,723,765 | 0.520 |

The Euler sides keep the existing cardinality atoms folded.
Definitional comparisons used the selector scopes only at the
Euler boundary. The goal counter moved from 2,227,479 to 2,306,290
through both checks.

## M4.6.3 Euler inequality (2026-11-28)

With an empty carrier the three orbit families and the component
family are empty images. For a successor cardinal, choose a dart
and use the exact deletion count and ordinal successor injectivity.
The induction hypothesis gives the reduced inequality. Adding
the bound between the two corrections and cancelling the common
addition of one proves the original inequality. The same local
order lemma also gives the reverse bound on the reduced map when
the original Euler sides are equal.

Both checkers accepted nine certificates in continuation, fresh
construction and reuse in `build/proof-dev/m463-verify/report.json`.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| map-euler-empty | 262,752 | 185,625 | 1,806,284 | 0.166 |
| map-walkup-e-euler-order | 1,343,826 | 817,407 | 8,221,189 | 0.617 |
| map-euler-inequality | 1,365,955 | 829,927 | 8,361,193 | 0.669 |

An exact packed order-translation template keeps the named Euler
sides folded during substitution. The numeral context stays live
until its naturalness proof has been consumed. The goal counter
moved from 2,306,290 to 2,364,019 through both checks and the initial
planarity-preservation work.

## M4.6.4 planarity preservation (2026-11-28)

The raw planarity predicate equals equality of the two named Euler
sides. The reverse reduced bound from the Euler order step and the
universal inequality give Euler equality after WalkupE. Cyclic
rotation preserves closure and the component family. It permutes
the three orbit counts, so it preserves planarity. The node and face
deletions then reuse WalkupE.

Both checkers accepted 21 certificates in continuation, fresh
construction and reuse in `build/proof-dev/m464-verify/report.json`.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| map-planarity-euler | 533 | 88 | 884 | 0.003 |
| map-walkup-e-planar | 1,370,842 | 832,391 | 8,374,855 | 0.667 |
| map-cycle-components | 329,055 | 222,136 | 2,176,117 | 0.167 |
| map-cycle-planar | 420,953 | 281,658 | 2,778,463 | 0.218 |
| map-walkup-n-planar | 1,464,790 | 861,326 | 8,681,567 | 0.721 |
| map-walkup-f-planar | 1,464,827 | 861,535 | 8,683,607 | 0.721 |

The cumulative goal counter moved from 2,364,019 to 2,405,940
through both checks and the paired-deletion review.

## M4.7.1 paired-deletion equations (2026-11-28)

The identity on surviving dart objects identifies the final carrier
with two deletions, first z and then the original edge target of z.
Plainness makes that target a fixed edge after WalkupN. The
second edge deletion therefore preserves every surviving edge.
The two node replacements use injectivity and explicit nonfixed
premises at z and its edge target.

Both checkers accepted 21 certificates in
`build/proof-dev/m471-paired-verify/report.json`.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| map-paired-walkup-valid | 1,403,728 | 847,849 | 8,529,291 | 0.668 |
| map-paired-walkup-size | 727,825 | 481,938 | 4,805,418 | 0.369 |
| map-paired-walkup-edge | 713,812 | 480,920 | 4,794,839 | 0.371 |
| map-paired-walkup-node | 761,346 | 502,436 | 5,012,265 | 0.371 |
| map-paired-walkup-plain | 1,424,598 | 858,036 | 8,631,944 | 0.674 |

The normalized list-rotation recurrences passed another nine
certificates in `build/proof-dev/m471-list-rotation-verify/report.json`.
They reuse the natural recurrence for appending or prepending
a step. Fresh zero, last-step, and first-step proofs generated
162,115, 171,499, and 195,906 calls respectively.
The goal counter moved from 2,405,940 to 2,489,517 through the
paired checks and initial list work, then to 2,522,433 through
the list checks and initial rerooting proof.

## M4.7.1 selected rotation (2026-11-28)

Use a range witness to obtain a bounded index for the selected
dart. The first-step list recurrence moves that index to the
head. The last-step recurrence preserves perimeter, cubicity,
length, and normalized range. A distinct node successor rules
out the one-entry cycle. Two applications of nonempty-list
decomposition give the exact two-head form and its valid tail.

Both checkers accepted nine certificates in
`build/proof-dev/m471-reroot-verify/report.json`.

| Challenge | Generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| ring-rotate-by-head-value | 215,603 | 151,427 | 1,457,723 | 0.116 |
| ring-rotate-by-properties | 700,951 | 479,188 | 4,785,028 | 0.366 |
| ring-reroot-at | 769,489 | 520,130 | 5,197,853 | 0.418 |

`list_range_witness` supplies the normalized image witness and
keeps the graph projection conversions in one place.
The cumulative goal counter moved from 2,522,433 to 2,581,536
through both checks and the initial perimeter-orbit proof.

## M4.7.2 reduced perimeter geometry (2026-11-28)

The fixed-face case deletes the two opening darts. The external-face case
adds the two surviving darts of the cubic orbit containing the original
edge target. List path and closing-link laws handle the empty tail and the
nonempty tail uniformly where their endpoints agree. Every off-perimeter
survivor avoids both affected old node orbits, so its old cubic orbit remains.

Both checkers accepted 18 map and 18 list certificates in
`build/proof-dev/m472-verify/report.json` and
`build/proof-dev/m472-list-verify/report.json`.

| Challenge | Fresh generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| map-node-perimeter-orbit | 324,398 | 227,559 | 2,229,439 | 0.165 |
| map-node-perimeter-cycle | 34,043 | 22,938 | 214,062 | 0.033 |
| permutation-orbit-three | 590,189 | 411,221 | 4,086,900 | 0.317 |
| map-paired-walkup-node-orbit | 1,485,545 | 883,101 | 8,887,074 | 0.719 |
| map-paired-perimeter-vertices | 1,597,406 | 955,713 | 9,624,603 | 0.771 |
| map-paired-perimeter-geometry | 1,756,830 | 1,033,674 | 10,417,180 | 0.873 |

An application backtrace located the raw successor equation and the
free context of a triple member under a binder. The path getter returns
an already evaluated proposition at a bounded index. Its cons and cycle
laws instead present explicit rounded links under their conditional guards.
The cumulative goal counter moved from 2,581,536 to 2,885,519, including
construction, failed attempts, documentation, and checker runs.

## M4.7.3 coloring and incoming trace (2026-11-28)

The node formulation gives a restriction of the same clamped coloring
object and rules out fixed node steps. The lift assigns the two cut
colors and agrees on every surviving dart. Both trace laws use exact
incoming differences, and `color-incoming-trace-forward` converts to the
native orientation. The same laws cover the empty tail.

Both checkers accepted 45 map and three list certificates in the
`m473-restrict-verify`, `m473-lift-verified`, `m473-trace-verified`, and
`m473-last-map-verify` reports under `build/proof-dev/`.

| Challenge | Fresh generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| map-paired-coloring-restrict | 1,563,523 | 907,978 | 9,160,685 | 0.818 |
| map-paired-coloring-lift-fixed | 1,812,473 | 966,702 | 9,756,346 | 0.921 |
| map-paired-coloring-lift-external | 1,847,466 | 1,021,970 | 10,314,144 | 0.922 |
| color-incoming-trace-forward | 378,455 | 247,613 | 2,432,353 | 0.217 |
| map-paired-trace-fixed | 1,802,029 | 1,033,974 | 10,418,323 | 0.922 |
| map-paired-trace-external | 1,874,552 | 1,069,891 | 10,786,255 | 0.923 |
| map-walkup-e-euler-order | 1,343,836 | 817,411 | 8,221,230 | 0.673 |

Fresh construction exposed two representation dependencies. A preinstalled
named inverse required explicit alignment of the two cons-injectivity
implication endpoints. The Euler order proof now instantiates the additive
monotonicity theorem prepared on a pair of argument pairs, keeping count
terms folded. The cumulative goal counter moved from 2,885,519 to
3,112,085, including failed runs, prerequisite preparation, and verification.

## M4.8a finite separation (2026-11-28)

An inclusive indexed order supports both members at one index. All three
Walkup path-transport laws retain their exceptional-target conditions.
The finite separation step checks the seven shortenings and the Euler
contradiction for the three-dart case. Strong induction supplies every
smaller valid planar map to that same step.

Both checkers accepted 12 list certificates and 54 map certificates in
`m481-order-verify`, `m482-walkpaths-verify`, and `m484-verified`.

| Challenge | Fresh generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| list-ordered-cons | 334,900 | 228,829 | 2,240,473 | 0.166 |
| map-walkup-e-clink-path | 751,207 | 475,673 | 4,743,549 | 0.374 |
| map-walkup-n-clink-path | 773,283 | 514,700 | 5,137,702 | 0.374 |
| map-walkup-f-clink-path | 773,422 | 515,137 | 5,142,166 | 0.377 |
| map-moebius-covers-if-minimal | 1,468,781 | 884,325 | 8,899,409 | 0.719 |
| map-planar-jordan-step | 1,861,687 | 1,083,455 | 10,927,668 | 0.922 |
| map-planar-jordan | 1,868,769 | 1,087,529 | 10,969,222 | 0.924 |

List order and pointwise Walkup laws let the kernel check each shortening
using the same `mapJordanBelow` consumer. The packed Möbius input must be
expanded at the actual object, with its projections used for the head and
tail. The cumulative goal counter reached 3,350,471 from 3,112,085 across
implementation, failed runs and verification setup.

## M4.8b perimeter selection and reduction (2026-11-28)

The cyclic map has edge, node and face equal to the original node, face
and edge. A last suffix containing a face pair gives a pairless forward
segment. The segment construction retains its support and predecessor
law alongside the expanded simple clink path. Returning to that path from
a reachable outside dart by inverse node would contradict finite separation.
The outside darts are therefore node-closed. Their union with the segment
support and its preceding dart is inverse-edge-closed, which contradicts
the excluded starting dart in the same orbit.

`map-perimeter-select` supplies the dart under validity, planarity,
plainness and a nonempty unique node perimeter. The integration theorem
adds off-perimeter cubicity and a source coloring. It returns the empty
case or the chosen dart and rotation witness with the exact reduced
perimeter, two-dart decrease and retained coloring.

Both checkers accepted all 18 certificates in `m48b-verified`. All 136
list challenges passed in continuation, fresh finitary construction and
reuse in `m48b-list-suite`. Both checkers also accepted the 39 list
certificates in `m48b-list-crosscheck`. The fresh finite separation
challenge and certificate hashes equal the corresponding `m484-verified`
hashes.
The native structure assembly regression passed both fixtures and rejected
the malformed and mismatched inputs. The full finitary suite passed all 704
catalogue challenges, saved-proof reuse, both checkers, and the raw regression
set. Its statement checks validate the two named patch projections before
interpreting their rendered spellings.

| Challenge | Fresh generated calls | Exported steps | Certificate bytes | Generation wall seconds |
|---|---:|---:|---:|---:|
| map-clink-extend | 477,489 | 319,322 | 3,158,584 | 0.471 |
| map-face-pair-seed-exists | 418,951 | 283,379 | 2,795,747 | 0.275 |
| map-face-pair-segment-exists | 521,942 | 348,150 | 3,450,080 | 0.528 |
| map-perimeter-select | 2,288,183 | 1,300,531 | 13,140,440 | 2.085 |
| map-perimeter-selected-reduction | 2,725,506 | 1,529,970 | 15,474,057 | 1.534 |

Fresh selection used 70,810 target calls and 2,217,363 named
preparation calls. Fresh reduction used 10,615 target calls and
2,714,881 named preparation calls. Each run recorded 10 outside calls.

The bounded cut uses the actual index of an earlier visit and retains
the original ordered prefix. A theorem application backtrace located
the opaque existential argument records. Unfolding at the stored argument
before projecting its components keeps the proof independent of pair eta.
The test for the first index uses the ordinal zero-order law on the
list length. Wall times above were collected alongside regression builds.
The cumulative goal counter moved from 3,350,471 to 3,781,978 through
implementation, failed attempts and final regression runs. The measured
delta is recorded in `m48b-verified/tokens.json`.

## M5.1.1 bounded counterexample sizes (2026-11-28)

The coloring object zero works on any empty normalized dart carrier.
The empty map has that carrier, and every invalid input normalizes to
the empty map. Thus every noncolorable input is already raw valid and
normalization fixes it. The bounded size set selects from the ordinary
set successor of the supplied bound. Its membership equation exposes a
raw eligible noncolorable witness of the stated size. Reflexivity supplies
that witness at the original counterexample's own size.

Both C checkers accepted all 15 certificates in `m511-verified`, with
continuation from the saved M4 reduction, fresh finitary construction,
and saved-result reuse. The full 709-challenge finitary suite and the
two native assembly fixtures passed in `build/four-color/m511-regressions.log`.

| Fresh challenge | Generated calls | Named preparation | Target calls | Exported steps | Bytes | Generation wall seconds |
|---|---:|---:|---:|---:|---:|---:|
| map-empty-carrier-colorable | 21,531 | 17,458 | 4,063 | 14,237 | 132,755 | 0.032 |
| map-empty-colorable | 257,985 | 257,366 | 609 | 184,299 | 1,795,245 | 0.114 |
| map-counterexample-valid | 25,162 | 23,992 | 1,160 | 16,702 | 155,697 | 0.033 |
| map-bad-size-member | 37,301 | 35,111 | 2,180 | 23,756 | 222,678 | 0.033 |
| map-counterexample-bad-sizes | 51,165 | 48,990 | 2,165 | 32,726 | 306,748 | 0.033 |

Each fresh run includes 10 outside calls. Within the bounded-size builder,
the application scopes for raw validity, membership, and natural cardinality
used 87, 128, and 32 calls fresh, and 90, 128, and 31 in continuation.
The continuation consumer built no other named theorems. It used 5,629
generated calls, 3,955 exported steps, and 48,848 certificate bytes.
All saved-result reuse certificates used four exported steps.

The vacuous coloring proof opens just the universal dart clause. The
nullary colorability challenge needed the proved proposition closed from
its true-guard form. The next package applies membership minimum to the
checked size set and uses the existing universal minimal-map clause.
The cumulative goal counter moved from 0 to 372,410 through implementation,
failed attempts and final regression runs. The external measurement is in
`m511-verified/tokens.json`.

## M5.1 least counterexample and native reduction (2026-11-28)

Membership minimum chooses a size in the bounded bad-size set. Its map
witness is minimal because every strictly smaller noncolorable eligible
map would put another member below the chosen size. The native provider
opens the checked implication at the original `none` and `color` symbols
after proof recording begins.

Both checkers accepted fresh, continuation, and reuse certificates in
`m513-verify`, including a fresh rebuild of the bounded-size consumer.
Fresh least-witness construction took 68,943 calls, 45,035 exported steps,
422,502 bytes, and 0.064 seconds. Of those calls 63,609 were named preparation
and 5,324 were in the target. The fresh reduction took 70,342 calls,
46,015 exported steps, 431,729 bytes, and 0.065 seconds. Its named preparation
and target counts were 68,840 and 1,492. Each includes 10 outside calls.

The small native finitary fixture used 90,610 calls to prepare the proved
reduction and 26 to apply it. The full fixture generated 93,053 calls and
exported 62,206 steps in 584,642 bytes. The native finitary, geometric, and
charge fixtures retained four, five, and six assumptions respectively.
The test rejected four malformed or wrongly guarded inputs. This separates
proof preparation from final implication application in both native reports.

## M5.2 component restriction and coloring (2026-11-28)

Closed restrictions give exact normalized fields, preserve all three dart
orbits, and are unchanged by a WalkupE deletion outside the subset. The
planarity proof uses strong induction with M4's WalkupE preservation theorem.
The full-carrier case uses equality of normalized fields, since raw
validity examines the record's projections. Colorings of the component
restrictions give one coloring graph by choice indexed by the component
set. Under minimality this proves nonemptiness and connectedness.

Both C checkers accepted 45 certificates covering the 12 new statements
and three cyclic planarity regressions in continuation, fresh finitary
construction, and saved-result reuse. The checked report is
`build/proof-dev/m52-verify/report.json`. Fresh measurements for the consumers:

| Theorem | Generated calls | Exported steps | Bytes | Generation seconds |
| --- | ---: | ---: | ---: | ---: |
| map-restriction-walkup | 807,338 | 523,561 | 5,240,675 | 0.421 |
| map-restriction-planar | 1,512,396 | 896,648 | 9,043,718 | 0.725 |
| map-restriction-component-smaller | 1,556,598 | 917,582 | 9,256,794 | 0.728 |
| map-colorable-components | 754,227 | 496,961 | 4,966,423 | 0.378 |
| map-minimal-connected | 1,584,764 | 931,362 | 9,396,955 | 0.730 |

The full-domain restriction argument needed the existing binder fold for
`select` during object congruence. The bounded mismatch logs and a GDB
backtrace identified the exact conversion. The goal telemetry record in
`build/proof-dev/m52-verify/tokens.json` covers development from the M5.1
native verification through independent M5.2 replay.

## M5.3 cubicity of minimal maps (2026-11-28)

Bridgelessness excludes fixed node darts. A two-dart node permits two WalkupE
deletions at a dart and its node successor. The survivor node permutation
agrees pointwise. Face orbits trim by the two deleted darts. The two
surviving edge partners are joined, and the other survivor edge values
agree pointwise. These equations prove eligibility and supply the coloring
lift, including the isolated two-dart component with two singleton faces.
Minimality therefore gives order three, the node third-step identity,
and pairwise distinctness of the three successive darts.

Both C checkers accepted 36 certificates for the 12 statements, including
the order-three orbit regression, in continuation, fresh finitary construction
and saved-result reuse. The report is `build/proof-dev/m53-verify/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Generation seconds |
| --- | ---: | ---: | ---: | ---: |
| map-suppress-two-valid | 1,420,487 | 845,509 | 8,521,406 | 0.667 |
| map-suppress-two-orbits | 797,302 | 515,131 | 5,152,621 | 0.421 |
| map-suppress-two-eligible | 1,552,051 | 907,130 | 9,147,471 | 0.723 |
| map-suppress-two-colorable | 1,674,919 | 586,845 | 5,883,658 | 0.725 |
| map-minimal-cubic | 1,817,066 | 1,018,789 | 10,287,261 | 0.877 |

The fresh cubicity proof used 4,049 calls in the target builder. The coloring
lift used 173,517 target calls in its fresh run. The difference between
generated and exported work includes bounded graph reads and branch
introductions and the preparation of common list, cardinal, and arithmetic
facts. The report has the named costs. The raw second cut needed the proved
unary application equality for `mapNode`, and the chosen coloring needed
its body evaluation retained across a temporary graph-application fold.
Mismatch excerpts and GDB isolated those two conversions. The goal counter
record is `build/proof-dev/m53-verify/tokens.json`.

## M5.5a trace families and M5.6.1 palette action (2026-11-28)

The finite families expose proper-coloring witnesses for the two trace
orientations. Left rotation of the incoming family gives the forward
family. The affine law for palette permutations follows from the three
nonzero colors and their XOR. Applying it to a relabeled finite coloring
proves palette closure.

Both C checkers accepted 18, 27, and 15 certificates respectively in
`build/proof-dev/m55a1-verify/report.json`, `build/proof-dev/m55a2-verify/report.json`,
and `build/proof-dev/m561-verify/report.json`. Fresh consumer measurements follow.

| Theorem | Generated calls | Exported steps | Bytes | Generation seconds |
| --- | ---: | ---: | ---: | ---: |
| map-trace-family-member | 424,073 | 270,152 | 2,663,080 | 0.217 |
| map-trace-family-empty | 211,929 | 122,348 | 1,168,330 | 0.118 |
| map-trace-family-finite | 612,594 | 426,474 | 4,246,427 | 0.316 |
| map-incoming-trace-family-forward | 993,298 | 603,919 | 6,043,647 | 0.472 |
| color-palette-affine-on | 159,897 | 78,233 | 744,171 | 0.064 |
| map-trace-family-palette | 543,980 | 338,279 | 3,355,473 | 0.266 |

The palette family proof used 5,987 calls in the target, 537,983 calls
in named preparation, and ten outside. The incoming-trace continuation
exposed the list shape's dependence on whether `functionGraph` was folded.
The exact graph expansion now bridges that shape. The goal counter record
in `build/proof-dev/m561-verify/tokens.json` covers this work and initial
cyclic rank design through the next recorded counter sample.

## M5.6.2 cyclic transport prerequisites (2026-11-28)

The cyclic matching proof splits on whether the greatest endpoint wraps.
The wrapped case uses involutivity to read the other end of the edge at
zero. Left rotation of a cons list is snoc on its normalized tail.
Prepending shifts ranks when the head is active, while appending preserves
the ranks of positions in the tail. Rotating an actual perimeter sends each
of its two trace families to the image under left rotation.

Both C checkers accepted 18 matching certificates including the order and
selection transport regressions, 21 rank and list rotation certificates,
and 12 family rotation certificates including the incoming-to-forward
regression. Reports are `build/proof-dev/m562-cycle-checked/report.json`,
`build/proof-dev/m562-rank-verify/report.json`, and
`build/proof-dev/m562-family-rotate-verify/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Generation seconds |
| --- | ---: | ---: | ---: | ---: |
| matching-cyclic-conjugation | 730,445 | 492,862 | 4,922,131 | 0.367 |
| list-active-rank-cons | 565,044 | 384,155 | 3,815,967 | 0.315 |
| list-active-rank-snoc-prefix | 531,551 | 348,198 | 3,450,463 | 0.266 |
| ring-rotate-cons | 307,814 | 211,199 | 2,060,983 | 0.169 |
| map-trace-family-rotate | 884,994 | 565,754 | 5,655,846 | 0.415 |
| map-incoming-trace-family-rotate | 993,821 | 621,004 | 6,214,657 | 0.467 |

Fresh matching conjugation used 45,111 calls in the target, 685,324 in
named preparation, and ten outside. Reuse had six generated calls per
certificate. The theorem shapes use the two projections of a packed
direction and index, since an arbitrary object need not equal their
pair. Fresh checking also exposed both application views of natural
successor when reading the zero endpoint.

## M5.6.2 switch covariance and M5.7.1 reduction adapter (2026-11-28)

The position law transports active ranks through the cut. The active
branch applies the same cyclic rank permutation to the matching and all
mask bits. The full-turn identity gives the backward step, and induction
on a natural rotation index gives switch witness equivalence at the two
cuts. The reduction adapter selects an incoming coloring and reuses the
M4 reducer. The old and reduced traces then use one coloring with
reflexive agreement on the reduced carrier. The trace-space condition
supplies nonzero prefixes and the XOR diagonal law yields distinctness
for the merged prefix.

Both C checkers accepted 15 pointwise rank and flip-view certificates,
30 rotation and reduction certificates, and 3 reroot equivalence
certificates in continuation, fresh construction and reuse. Reports are
`build/proof-dev/m562-rank-covariance-verify/report.json`,
`build/proof-dev/m562-m571-verify-full/report.json`, and
`build/proof-dev/m562-reroot-verify/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Generation seconds |
| --- | ---: | ---: | ---: | ---: |
| trace-flip-rotate | 919,005 | 579,351 | 5,796,530 | 0.465 |
| trace-matching-rotate | 1,026,424 | 641,716 | 6,430,423 | 0.516 |
| map-incoming-trace-family-rotate-by | 1,379,109 | 823,856 | 8,274,294 | 0.672 |
| map-perimeter-trace-shapes | 2,239,720 | 1,231,430 | 12,439,628 | 1.025 |
| map-perimeter-reduce-trace | 3,284,884 | 1,826,885 | 18,488,348 | 1.479 |

Fresh reduction used 12,851 calls in the target, 3,272,023 in named
preparation, and ten outside. Bounded shape diagnostics found that the
mask read sometimes retained composition of a graph choice with the
context. The proof now supplies its exact equation with `graphApply`.
The goal counter in `build/proof-dev/m562-reroot-verify/tokens.json`
covers this development and initial work on the port flip for M5.8.

## M5.8 Duplicate-port matching and fixed-face switch (2026-11-28)

The cons flip law on normalized lists passes the original mask at an
inactive head and the tail mask at an active head. The active duplicate
inserts a leading chord and translates the old matching by two. Every
compatible mask agrees on the two new endpoints and restricts to a mask
for the old matching. The resulting nonzero difference is the prescribed
argument of the fixed-face coloring lift.

Both C checkers accepted 33 certificates in continuation, fresh finitary
construction and reuse. Report `build/proof-dev/m58-checked/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Generation seconds |
| --- | ---: | ---: | ---: | ---: |
| list-port-flip-cons | 757,434 | 485,845 | 4,845,471 | 0.366 |
| matching-prepend-pair | 489,052 | 329,246 | 3,257,600 | 0.267 |
| matching-prepend-pair-selection | 519,173 | 344,232 | 3,409,022 | 0.267 |
| trace-matching-duplicate | 1,078,309 | 663,329 | 6,644,725 | 0.670 |
| map-perimeter-fixed-switch | 2,681,590 | 1,469,751 | 14,859,829 | 1.322 |
| matching-leading-mates | 79,573 | 52,894 | 497,486 | 0.071 |

The fixed-face target used 16,401 calls with 2,665,179 in named
preparation and ten outside. The fresh checks exposed a change of
successor view across lemma preparation. The addition law now registers
the unary view before lookup and proves the conversion when needed.
The target and fresh build reports isolated that dependency. The goal
counter interval in `build/proof-dev/m58-checked/tokens.json` includes
failed attempts and initial work on M5.9.1.

## M5.9–M5.10 and typed perimeter induction (2026-11-28)

The repair restricts along the complement of the two old chords and
adds the chord between their surviving partners when needed. An inverse
shift relabels the survivors. The mask lift agrees on the survivor bits and
uses one bit for the deleted pair. The merge uses this lift only in the
direction with two active leading ports. It equates the two raw suffix
flips by agreement on the active ranks.

The reduced prefix calculation now reads its own last color, so it applies
before choosing a lifted coloring. The external and fixed lifts give the
rerooted switch. Strong induction uses exactly the smaller dart count
returned by the reduction witness.

Both C checkers accepted 36 certificates in continuation, fresh finitary
construction and reuse. Report `build/proof-dev/m59-m511a-typed-verify/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Generation seconds |
| --- | ---: | ---: | ---: | ---: |
| matching-smooth-interval | 262,533 | 173,461 | 1,681,822 | 0.165 |
| matching-smooth-leading-selection | 629,245 | 390,234 | 3,878,288 | 0.418 |
| trace-matching-merge | 1,289,489 | 769,572 | 7,726,557 | 0.769 |
| map-perimeter-external-switch | 2,788,370 | 1,556,538 | 15,727,888 | 1.631 |
| map-perimeter-switch-step | 3,372,602 | 1,856,916 | 18,794,384 | 1.880 |
| map-incoming-trace-family-switch-typed | 4,322,991 | 2,318,267 | 23,494,162 | 2.535 |

The typed induction used 23,597 target calls, 4,299,384 named preparation
calls and ten outside. The bounded mismatch excerpts and GDB identified
the raw/named domain and inverse-choice conversions in the mask transport.
The goal counter in `build/proof-dev/m59-m511a-typed-verify/tokens.json`
includes failed attempts and initial work on the normalized public consumer.

## M5.11a General perimeter Kempe closure and goodness (2026-11-28)

Boundary values and the two family definitions are invariant under list
normalization. The perimeter and quasicubic predicates use checked
substitution of the idempotence equation. A member of the forward family
has an incoming predecessor by the proved image equation. The incoming
switch transports through one rotation. Goodness is evaluated at the
whole forward family and returns an actual diagram extension trace.

Both C checkers accepted 24 certificates, including the existing
occurrence normalization regression. Report `build/proof-dev/m511a-kempe-verify/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Generation seconds |
| --- | ---: | ---: | ---: | ---: |
| map-incoming-trace-family-normalized | 95,948 | 62,486 | 585,399 | 0.115 |
| map-perimeter-normalization | 29,173 | 19,639 | 183,102 | 0.033 |
| map-incoming-trace-family-switch | 4,349,123 | 2,333,092 | 23,636,390 | 2.671 |
| map-perimeter-kempe-closed | 4,496,082 | 2,419,741 | 24,515,260 | 2.573 |
| map-perimeter-good-trace-hit | 4,500,422 | 2,423,436 | 24,552,355 | 2.776 |

The public closure target used 9,211 calls, with 4,486,861 in named
preparation and ten outside. The occurrence normalization recipe already
accepted exact application facts for list normalization, so it could be
shared with the two new perimeter equations. The goal counter in
`build/proof-dev/m511a-kempe-verify/tokens.json` includes initial pinned
source inspection for M5.4.

## M5.4.1 Disk reachability and node closure (2026-11-28)

The disk paths have ambient range and begin at the inverse-node image of
a boundary dart. The seed uses a one-entry word and extension appends one
admissible link. Inverse-node closure uses the seed on the ring and
extension elsewhere. Finiteness and the inverse permutation give forward
node closure. Applying the forward node to a seed recovers the ring dart.

Both C checkers accepted nine certificates in continuation, fresh finitary
construction and reuse. Report `build/proof-dev/m541-disk-node-verify/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Generation seconds |
| --- | ---: | ---: | ---: | ---: |
| map-disk-seed | 445,037 | 302,031 | 2,984,216 | 0.215 |
| map-disk-step | 349,539 | 237,760 | 2,330,572 | 0.165 |
| map-disk-node-closed | 783,967 | 509,932 | 5,094,197 | 0.416 |

Node closure used 7,407 target calls, 776,550 named preparation calls,
and ten outside. Checking the opened rotation product against the
inverse-node value avoided unfolding the map normalizer. The goal counter
in `build/proof-dev/m541-disk-node-verify/tokens.json` includes the initial
design of the simple orbit path.

## M5.4.1 Simple orbit paths and boundary face segments (2026-11-28)

The simple path proof closes a selected subset under graph steps. It
appends a new dart or truncates at the index of an existing dart. The
orbit-restricted form keeps the whole witness within the same face.
The cyclic range proof shares the indexed argument with the existing
node perimeter theorem. The contour step takes inverse node on the ring
and face elsewhere. The face segment uses face-index injectivity to
rule out every boundary touch except its terminal dart.

Both C checkers accepted 27 certificates with the disk seed and node
perimeter regressions. Reports
`build/proof-dev/m541-orbit-path-checked/report.json`,
`build/proof-dev/m541-orbit-cycle-verify/report.json`,
`build/proof-dev/m541-contour-step-verify/report.json`, and
`build/proof-dev/m541-contour-segments-verify/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| orbit-simple-path | 467,730 | 313,401 | 3,099,891 | 0.315 |
| orbit-list-cycle-range | 128,318 | 88,726 | 833,360 | 0.064 |
| map-disk-contour-values | 279,071 | 199,034 | 1,942,676 | 0.164 |
| orbit-simple-path-in-orbit | 475,371 | 317,966 | 3,146,386 | 0.214 |
| map-rlink-ring-face-indices | 53,695 | 38,931 | 365,721 | 0.032 |
| map-rlink-ring-face-unique | 72,156 | 51,694 | 485,250 | 0.065 |
| map-disk-contour-segment | 886,755 | 570,256 | 5,709,712 | 0.467 |

The face-segment builder used 10,248 target calls, 876,497 in named
preparation, and ten outside. The fold for the named graph domain is
local to index comparison. Range witnesses use the raw set projection,
which the bounded mismatch and stack trace identified.

## M5.4.1 Closed contour (2026-11-28)

A simple face segment carries a point in a contour-closed set to the
next boundary dart. The cyclic successor graph is conjugation of the
cyclic index permutation by the normalized injective list. The ring
is a single orbit under that graph. Intersecting the contour orbit
with the boundary gives a closed set under cyclic successor and
therefore contains the whole ring. The path closing a contour orbit
at its original seed has that orbit as its exact range and consists
of clink steps.

Both C checkers accepted 21 contour certificates and six list
certificates in continuation, fresh finitary construction and reuse.
Reports `build/proof-dev/m541-closed-contour-verify/report.json` and
`build/proof-dev/m541-list-path-verify/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| list-simple-path-closed-range | 124,169 | 86,245 | 810,178 | 0.064 |
| list-path-value-successor | 80,103 | 56,153 | 527,459 | 0.065 |
| map-disk-contour-ring-forward | 926,435 | 593,985 | 5,951,282 | 0.465 |
| map-disk-contour-seed-forward | 924,037 | 592,791 | 5,939,154 | 0.466 |
| map-rlink-ring-successor | 721,540 | 483,617 | 4,829,724 | 0.367 |
| map-rlink-ring-successor-orbit | 786,824 | 520,116 | 5,198,596 | 0.417 |
| map-disk-contour-ring-cover | 1,063,929 | 671,852 | 6,740,589 | 0.570 |
| orbit-simple-cycle-range | 156,081 | 107,650 | 1,012,966 | 0.119 |
| map-disk-contour-cycle | 1,106,233 | 693,891 | 6,963,635 | 0.571 |

The closed contour used 11,411 target calls, 1,094,812 named
preparation calls, and ten outside. Exact kernel substitution transports
the raw conjugated graph through its domain and range. The bounded
comparison needed only the function graph and graph application views.
The goal counter in `build/proof-dev/m541-closed-contour-verify/tokens.json`
spans the simple orbit paths, the face segments, the closed contour,
and initial work on its face intersection.

## M5.4.1 Contour face interval and disk path departure (2026-11-28)

The contour orbit stays in the union of the complement of a chosen
face and its selected segment. Any boundary departure into that
face has the same cyclic destination, so the departing boundary
dart is the designated predecessor. Away from the ring, a nonfinal
segment value has its face successor in the segment. A simple
path's noninitial value has a nonterminal predecessor, and
permutation injectivity identifies it with any ambient predecessor.

Disk reachability propagates membership in the union of the contour
and the exterior reach set. Exiting the contour on a disk link
supplies an inverse-node anchor. Existing simple clink extension
preserves that anchor on exterior steps. Off the boundary, disk
reachability is closed under face steps.

Both C checkers accepted 27 certificates in the departure batch
and six in the preceding face interval and predecessor batch.
Reports `build/proof-dev/m541-disk-exits-verify/report.json` and
`build/proof-dev/m541-interval-predecessor-checked/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| orbit-simple-path-predecessor | 124,102 | 51,702 | 483,746 | 0.064 |
| orbit-simple-path-backward | 127,320 | 53,968 | 505,100 | 0.064 |
| map-disk-contour-face-interval | 1,022,837 | 650,098 | 6,521,130 | 0.523 |
| map-disk-face-advance | 433,426 | 296,746 | 2,930,522 | 0.215 |
| map-disk-face-segment-contained | 941,756 | 601,792 | 6,028,107 | 0.466 |
| map-disk-face-disjoint-contained | 447,140 | 305,933 | 3,023,633 | 0.217 |
| map-clink-extension-singleton | 384,485 | 258,804 | 2,545,831 | 0.218 |
| map-contour-exterior-seed | 389,114 | 262,421 | 2,583,966 | 0.219 |
| map-contour-exterior-step | 491,308 | 327,942 | 3,247,726 | 0.270 |
| map-disk-contour-node-exit | 1,138,403 | 711,871 | 7,144,318 | 0.571 |

Departure used 12,454 target calls, 1,125,939 named preparation calls,
and ten outside. The checker comparison exposed a quantifier witness
whose projections did not reconstruct the original argument. The
disk-link proof opens the original record and proves the clink
conversion on its projections.

## M5.4.1 Jordan edge closure (2026-11-28)

A face segment and a path approaching its head have disjoint ranges
before the approach arrives. In the conflicting edge case, disk path
departure and the face approach give an exterior clink predecessor
of the contour seed. Concatenation preserves clink steps and injectivity
under disjointness, preserves the indicated order in the contour tail,
and takes the terminal dart from the contour. These are the hypotheses
of the existing planar Jordan theorem.

Both C checkers accepted 12 certificates in the edge closure batch,
nine in the face return batch including the older face-pair regression,
and 24 in the list batch. Reports
`build/proof-dev/m541-edge-closed-verify/report.json`,
`build/proof-dev/m541-face-return-verify/report.json`, and
`build/proof-dev/m541-list-jordan-verify/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| orbit-simple-path-approach | 148,758 | 103,234 | 969,652 | 0.064 |
| map-contour-exterior-face-return | 532,863 | 354,764 | 3,519,440 | 0.265 |
| list-concat-path | 314,734 | 214,918 | 2,102,036 | 0.166 |
| list-concat-injective | 335,910 | 208,713 | 2,039,258 | 0.167 |
| map-disk-edge-ring-contact | 1,260,944 | 780,617 | 7,844,561 | 0.616 |
| map-disk-edge-contact | 1,292,873 | 799,007 | 8,031,748 | 0.617 |
| map-disk-contour-return-impossible | 2,323,412 | 1,326,319 | 13,411,779 | 1.069 |
| map-disk-edge-closed | 2,524,892 | 1,438,262 | 14,552,148 | 1.172 |

Edge closure used 2,567 target calls, 2,522,315 named preparation calls,
and ten outside. Direct predecessor and approach proofs avoided building
a general list slice. The bounded proof excerpts distinguished the raw
and evaluated views of the concatenation bridge. The goal counter in
`build/proof-dev/m541-edge-closed-verify/tokens.json` spans contour
departure, face return, and closure.

## M5.4.1 Canonical cut and patch cardinality (2026-11-29)

The cut uses two disjoint blocks for each changed permutation and restricts
each unchanged permutation to its closed carrier. Disk face steps stay in
their original face classes. The remainder node cycle uses the inverse ring
successor by index reversal. The two identity injections, boundary cycles,
image equations, and four field laws prove M4's patch relation.
`patch-dart-count` applies to arbitrary valid patches, including empty seams.

Both C checkers accepted 18 certificates in the cut-map batch and 18 in
the canonical patch and count batch, covering continuation, fresh finitary
construction, and reuse. Reports `build/proof-dev/m541-cut-maps-fresh/report.json`
and `build/proof-dev/m541-patch-count-verify/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-snip-disk-valid | 2,560,363 | 1,461,495 | 14,782,262 | 1.269 |
| map-snip-remainder-valid | 2,561,304 | 1,461,822 | 14,785,582 | 1.272 |
| map-snip-disk-face-transport | 2,588,818 | 1,474,416 | 14,914,285 | 1.367 |
| map-snip-disk-face-orbit | 2,592,297 | 1,477,154 | 14,942,096 | 1.519 |
| map-snip-disk-edge-cycle | 2,605,042 | 1,483,862 | 15,011,079 | 1.520 |
| map-snip-remainder-perimeter | 2,599,316 | 1,482,565 | 14,996,674 | 1.573 |
| map-snip-patch-valid | 2,710,276 | 1,540,987 | 15,594,440 | 1.676 |
| patch-dart-count | 659,858 | 439,679 | 4,384,264 | 0.425 |

The canonical patch used 49,833 target calls, 2,660,433 named preparation
calls, and ten outside. The count used 19,969 target calls, 639,879 named
preparation calls, and ten outside. Fresh construction exposed two operator
view mismatches. The node closure proof now opens the function predicate
explicitly. Graph injectivity in the remainder and identity graphs uses
the raw inverse representation while the graph recipe is applied.
The goal counter in `build/proof-dev/m541-patch-count-verify/tokens.json`
spans cut construction, exact patch validation, and cardinality.

## M5.4.1 Exact cut face orbits (2026-11-29)

On the remainder a face step follows the ambient step when inverse edge
is off the seam. Otherwise it skips a segment meeting the remainder only
at its endpoint. The generic first-return proof saturates a retained orbit
with those segments, checks ambient closure, and recovers the retained
orbit by intersection. On the disk, simple ambient face paths to the unique
ring dart follow unchanged steps up to that dart. The no-ring case uses
orbit minimality and closure under unchanged steps.

Both C checkers accepted 18 certificates over the three verification
batches for first-return paths, remainder orbits, and disk orbits. Reports
`build/proof-dev/m541-first-return-verify/report.json`,
`build/proof-dev/m541-remainder-orbit-verify/report.json`, and
`build/proof-dev/m541-disk-face-exact-verify/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-snip-remainder-face-value | 2,581,527 | 1,472,932 | 14,899,659 | 1.417 |
| map-snip-remainder-first-return | 2,593,667 | 1,480,298 | 14,972,802 | 1.619 |
| orbit-first-return | 140,989 | 95,361 | 896,296 | 0.114 |
| map-snip-remainder-face-orbit | 2,632,912 | 1,499,787 | 15,173,108 | 1.468 |
| map-snip-disk-face-ring-hit | 2,597,454 | 1,480,856 | 14,979,666 | 1.667 |
| map-snip-disk-face-exact | 2,615,214 | 1,490,251 | 15,075,448 | 1.669 |

The remainder orbit used 7,002 target calls, 2,625,900 named preparation
calls, and ten outside. The disk orbit used 12,403 target calls, 2,602,801
named preparation calls, and ten outside. The generic return segment uses
the supplied ambient orbit record directly, so assembly can compare folded
orbits without reconstructing an arbitrary record from projections.

## M5.4.1 Cut Euler counts and planarity (2026-11-29)

Orbit projection preserves the number of ambient classes meeting each
side. The face-class overlap consists of the distinct faces met by the
ring. The edge and node counts follow from disjoint closed blocks with
matching graph values. The disk paths reach every dart from the seam
component. A remainder component outside the seam would be closed
under ambient edge and node and therefore under face, contradicting
ambient connectedness. The two Euler defects have sum zero, so each
side is planar.

Both C checkers accepted 30 certificates in the planarity batch and
12 in the finite-cover and face-accounting batches. These cover
continuation, fresh finitary construction, and saved-result reuse.
Reports `build/proof-dev/m541-side-planarity-verify/report.json`,
`build/proof-dev/m541-face-accounting-verify/report.json` and
`build/proof-dev/m541-finite-cover-count-dev4/report.json`. The face
report also records a subsequent failed attempt at orbit agreement,
which passed in the planarity batch after correcting the subset order.

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| finite-union-intersection-count | 552,503 | 386,799 | 3,839,967 | 0.315 |
| orbit-projected-family-count | 610,496 | 423,345 | 4,214,974 | 0.365 |
| map-rlink-ring-face-count | 545,297 | 366,067 | 3,633,595 | 0.365 |
| map-snip-face-count | 2,750,152 | 1,562,789 | 15,813,859 | 1.519 |
| orbit-closed-block-count | 561,821 | 394,644 | 3,920,942 | 0.365 |
| map-snip-remainder-plain | 2,567,455 | 1,465,322 | 14,821,336 | 1.421 |
| map-snip-edge-node-count | 2,636,815 | 1,502,038 | 15,194,612 | 1.521 |
| map-snip-disk-component | 2,649,905 | 1,506,147 | 15,238,725 | 1.424 |
| map-snip-remainder-component | 2,625,911 | 1,496,720 | 15,141,260 | 1.327 |
| map-snip-planarity | 3,052,130 | 1,721,687 | 17,435,522 | 1.631 |

Planarity used 23,914 target calls, 3,028,206 named preparation calls,
and ten outside. The finite set count proof partitions with concrete
membership laws to keep the intersection and difference views stable.
The goal counter in `build/proof-dev/m541-side-planarity-verify/tokens.json`
spans the exact face orbits, counting, and planarity milestones.

## M5.4.1 Reverse cut and exact cotrace (2026-11-29)

The reverse edge-image word is again a simple rlink ring. Its node region
is complementary to the original for proper rings. The symmetric difference
of the regions contains a seam dart and is closed under ambient edge and
node. Ambient connectedness gives the complement identity. The opposite
remainder contains the original disk carrier together with its opposite
seam. Each extra dart is represented by the source ring successor of its
edge partner. The exact face-intersection laws identify the face orbits
needed to move colorings in both directions. At the rotated perimeter
indices the representative is the original boundary dart, giving the
same boundary color word and hence the same trace.

Both C checkers accepted 12 reverse-cut certificates and 27 cotrace batch
certificates for continuation, fresh finitary construction, and reuse.
Reports `build/proof-dev/m541-reverse-cut-verify/report.json` and
`build/proof-dev/m541-reverse-cotrace-verify/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-rlink-ring-reverse | 733,010 | 492,747 | 4,921,625 | 0.365 |
| map-rlink-ring-next-face | 776,145 | 513,330 | 5,129,803 | 0.416 |
| map-rlink-ring-edge-pair | 813,017 | 535,066 | 5,350,444 | 0.417 |
| map-snip-reverse-cut | 2,619,701 | 1,492,646 | 15,105,328 | 1.269 |
| map-snip-reverse-boundary | 650,210 | 436,961 | 4,353,455 | 0.314 |
| map-coloring-face-orbit | 270,811 | 193,106 | 1,882,215 | 0.165 |
| map-snip-reverse-carrier | 2,677,944 | 1,530,491 | 15,490,731 | 1.268 |
| map-snip-reverse-representative | 2,687,162 | 1,534,924 | 15,535,543 | 1.271 |
| map-snip-reverse-pull-edge | 2,704,792 | 1,543,538 | 15,623,626 | 1.272 |
| map-snip-reverse-face-pull | 2,833,027 | 1,605,516 | 16,251,095 | 1.324 |
| map-snip-reverse-extend-coloring | 2,882,616 | 1,630,538 | 16,506,066 | 1.376 |
| map-snip-reverse-restrict-coloring | 2,866,008 | 1,621,974 | 16,419,000 | 1.378 |
| map-snip-reverse-cotrace | 2,951,778 | 1,667,386 | 16,882,076 | 1.478 |

The cotrace used 42,676 target calls, 2,909,092 named preparation calls, and
10 outside. The exact color-word proof uses one typed indexed equality in
each transport direction.

## M5.4.1 Cut trace-family closure and sew boundary laws (2026-11-29)

The pointwise cotrace equivalence identifies the two trace families
because their trace spaces have equal lengths. Off the seam, the
remainder node orbit is the ambient orbit restricted to a closed
block on which the node permutations agree. This gives quasicubicity
for the remainder of a minimal counterexample. At the opposite cut,
the right-rotated perimeter has the same node-perimeter and
quasicubic properties. Apply the perimeter closure theorem and
transport it through the trace-family equality.

The converse sew uses the injectivity and closure of the normalized
boundary lists. Disk-side injectivity follows from injectivity of
its indexed face classes. Both boundary ranges are closed by
transporting each indexed successor into the range.

Both C checkers accepted 21 certificates for the seven completed
challenges in `build/proof-dev/m541-snip-kempe-verify/report.json`.
The run then encountered a folded projection mismatch in the sew
injection proof, which is independent of the completed checks.

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-snip-reverse-trace-family | 2,958,295 | 1,670,710 | 16,915,843 | 1.367 |
| map-snip-remainder-node-orbit | 2,589,304 | 1,470,613 | 14,874,658 | 1.169 |
| map-snip-remainder-quasicubic | 2,986,199 | 1,643,982 | 16,640,944 | 1.370 |
| map-snip-remainder-kempe-closed | 5,878,852 | 3,118,719 | 31,669,844 | 2.627 |
| map-snip-disk-kempe-closed | 6,107,592 | 3,239,257 | 32,971,142 | 2.831 |
| map-sew-disk-boundary | 114,713 | 79,983 | 751,926 | 0.076 |
| map-sew-remainder-boundary | 103,611 | 62,788 | 589,493 | 0.075 |

Disk closure used 5,262 target calls, 6,102,320 named preparation calls,
and 10 outside. The trace-family proof keeps the selected realization
predicate folded and compares it pointwise.

## M5.4.1 Converse sew and patch plainness (2026-11-29)

The disk injection tags every dart with zero. The remainder injection
tags off-boundary darts with one and sends each boundary dart to the
zero-tagged dart at the corresponding reversed disk index. Injectivity
uses the original boundary words and disjoint tags. The resulting
ambient carrier has exact disjoint edge and node partitions. Conjugating
the source permutations on these blocks gives the necessary four
field laws. The mapped boundaries are exact reversals, so the constructed
ambient map and its two side injections satisfy M4's patch relation.
The generic plainness proof applies the remainder law on its full
image and the disk law off the seam.

Both C checkers accepted 15 certificates for the sew and plainness
batch in `build/proof-dev/m541-sew-valid-verify/report.json`, covering
continuation, fresh finitary construction, and saved-result reuse.
The generic M4 dart-count theorem applies to the constructed patch.

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-sew-injections | 713,276 | 469,075 | 4,683,215 | 0.365 |
| map-sew-carrier-partitions | 701,326 | 465,638 | 4,644,949 | 0.366 |
| map-sew-field-laws | 951,517 | 606,445 | 6,079,536 | 0.517 |
| map-sew-patch-valid | 991,697 | 628,936 | 6,305,481 | 0.468 |
| patch-plain | 760,521 | 487,552 | 4,871,449 | 0.368 |

Sew patch validity used 23,240 target calls, 968,447 named preparation
calls, and 10 outside. Comparison of the carrier, edge and node
constructor fields separately exposed the normalized named aliases.
The goal counter in `build/proof-dev/m541-sew-valid-verify/tokens.json`
spans the reverse cut, cotrace, closure, sew, and initial face development.


## M5.4.1 Geometry of valid patches (2026-11-29)

An ambient face meeting the remainder intersects it in exactly the image
of one remainder face. The proof saturates that image by the disk face
classes attached along the seam. The disk faces disjoint from the seam
correspond exactly to ambient faces disjoint from the remainder. Counting
these partitions gives the face identity. The closed edge and node blocks
give the two other orbit counts. With connected sides and a nonempty seam
the ambient map has one component, and the Euler equations establish
sewn planarity. The face correspondences give both bridgelessness
implications, with disk boundary chordlessness used for sewing.
Node-orbit transport preserves each required degree.

Both C checkers accepted 42 certificates across the completed results in
`m541-patch-face-verify`, `m541-patch-geometric-verify`, and
`m541-patch-geometry-verify` in the managed proof-dev directory. The
last continuation state already contained the five theorems from earlier
development runs. Fresh construction proved each from the finitary base.

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| patch-disk-face-step-orbit | 798,585 | 510,844 | 5,108,487 | 0.415 |
| patch-disk-face-orbit | 805,423 | 513,607 | 5,136,841 | 0.416 |
| patch-remainder-face-step-orbit | 921,711 | 565,602 | 5,665,153 | 0.467 |
| patch-remainder-face-orbit | 971,210 | 589,644 | 5,909,452 | 0.468 |
| patch-disk-face-interior | 849,437 | 532,321 | 5,325,718 | 0.415 |
| patch-face-count | 1,077,167 | 644,573 | 6,465,675 | 0.516 |
| map-closed-edge-face | 645,383 | 425,231 | 4,238,005 | 0.366 |
| patch-connected-components | 1,025,070 | 623,725 | 6,256,857 | 0.518 |
| orbit-image-transport | 31,397 | 20,608 | 192,647 | 0.020 |
| patch-edge-node-count | 1,022,501 | 632,793 | 6,342,355 | 0.465 |
| patch-planar-from-sides | 1,471,613 | 858,836 | 8,642,769 | 0.667 |
| patch-bridgeless-sides | 1,026,052 | 614,578 | 6,164,597 | 0.467 |
| patch-bridgeless-from-sides | 1,086,450 | 640,721 | 6,431,093 | 0.518 |
| patch-precubic | 840,830 | 534,383 | 5,345,895 | 0.420 |

Opening the competing named orbit and raw finite orbit explicitly resolved
the degree transport. Narrowing the folds around normalized integer
addition kept the Euler proof's pair projections aligned.
The external goal-counter interval is in
`build/proof-dev/m541-patch-geometry-verify/tokens.json`.


## M5.4.1 cut-side properties and M5.4.2 replacement fields (2026-11-29)

The cut disk retains the node orbit of every retained dart. On the disk
edge interior both applications of the edge permutation stay inside,
so the ambient plainness equation transfers there. A singleton component
family gives connectedness by its natural cardinality.

Each replacement has an explicit node permutation on its ordinal
carrier. The edge exchanges adjacent dart labels. The validity proof
checks each permutation's two-sided value behavior with actual
list-read equations, then applies the finite map constructor. The
four-port matching proof uses the partner of port zero, involution,
and the crossing contradiction for the pairing `{0,2},{1,3}`.

Both C checkers accepted 27 certificates for continuation, fresh
finitary construction and saved-result reuse in
`build/proof-dev/m542-replacement-fields-verify/report.json`.

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-snip-disk-precubic | 2,585,488 | 1,469,139 | 14,860,036 | 1.168 |
| map-snip-disk-plain-off-seam | 2,586,088 | 1,465,470 | 14,822,828 | 1.168 |
| map-connected-from-singleton | 375,333 | 265,584 | 2,614,188 | 0.168 |
| replacement-edge-fields | 695,991 | 466,665 | 4,655,272 | 0.319 |
| replacement-triangle-fields | 787,208 | 512,840 | 5,120,975 | 0.370 |
| replacement-four-fields | 736,110 | 492,893 | 4,920,219 | 0.371 |
| replacement-five-fields | 850,329 | 534,817 | 5,341,731 | 0.424 |
| replacement-wheel-fields | 1,736,774 | 727,979 | 7,270,442 | 0.675 |
| replacement-matching-four-ports | 56,495 | 35,119 | 329,331 | 0.042 |

The concrete lists use ordinals for dart labels. The list length law
uses natural successor and the tail read law uses ordinal successor.
Distinguishing those equations kept the list proof at the library
interface. GDB located the proof steps that crossed the graph-apply
and equality boundaries.
The external goal-counter interval is in
`build/proof-dev/m542-replacement-fields-verify/tokens.json`.


## M5.4.2 oriented perimeters and M5.4.3 remainder size (2026-11-29)

Verified the ten oriented perimeters by checked list reads and actual
node orbits. Reversal preserves the face band and exchanges the two
strict face sets. Nontrivial rings are proper. The pairwise disjoint
uniform union formula gives degree counts from permutation orbits.
Remainder face accounting and quasicubic Euler give the dart equation
and the strict exterior threshold gives the lower bound.

Both C checkers accepted 48 certificates across the four reports below,
including fresh finitary construction for each theorem. Continuation
already had the uniform union theorem and the first six size geometry
theorems. Timings are the fresh prover command's wall time.

[m543-strict-perimeters-verify](../../build/proof-dev/m543-strict-perimeters-verify/report.json)

[m543-uniform-union-verify](../../build/proof-dev/m543-uniform-union-verify/report.json)

[m543-size-geometry-verify](../../build/proof-dev/m543-size-geometry-verify/report.json)

[m543-lower-bound-verify](../../build/proof-dev/m543-lower-bound-verify/report.json)

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| replacement-edge-perimeters | 722,266 | 479,385 | 4,781,216 | 0.415 |
| replacement-triangle-perimeters | 841,528 | 531,905 | 5,310,322 | 0.466 |
| replacement-four-perimeters | 827,511 | 534,234 | 5,334,097 | 0.417 |
| replacement-five-perimeters | 1,216,942 | 676,569 | 6,762,499 | 0.518 |
| replacement-wheel-perimeters | 2,185,992 | 769,269 | 7,680,902 | 0.870 |
| map-rlink-ring-reverse-band | 780,017 | 519,389 | 5,190,286 | 0.421 |
| map-snip-reverse-strict-faces | 2,641,337 | 1,504,328 | 15,223,990 | 1.324 |
| finite-uniform-union | 566,245 | 392,563 | 3,900,465 | 0.315 |
| map-snip-nontrivial-proper | 2,621,100 | 1,456,889 | 14,735,370 | 1.217 |
| map-snip-remainder-strict-face-count | 2,682,115 | 1,525,704 | 15,436,229 | 1.268 |
| orbit-uniform-count | 663,262 | 454,187 | 4,525,308 | 0.317 |
| map-plain-edge-count | 687,302 | 469,469 | 4,680,096 | 0.319 |
| map-perimeter-node-count | 817,569 | 532,583 | 5,325,539 | 0.420 |
| map-quasicubic-euler | 862,822 | 574,206 | 5,742,664 | 0.421 |
| map-snip-remainder-dart-count | 3,742,602 | 2,036,286 | 20,647,861 | 1.876 |
| map-snip-remainder-lower-bound | 3,754,298 | 2,042,680 | 20,712,141 | 1.769 |

The previous goal ended before a final external counter was captured for this batch. Token usage for the batch is unmeasured.


## M5.4.2 replacement face tables and components (2026-11-29)

The rotation identity identifies the face table by checked edge and
inverse-node applications and graph extensionality. The edge
transpositions give plainness. A traversal starting at dart zero
selects edge and node steps, each verified by component closure.
The resulting component equals the whole carrier.

Both C checkers accepted 30 certificates in continuation, fresh
finitary construction and saved-result reuse. Timings are the fresh
prover command's wall time.

[m542-face-verify](../../build/proof-dev/m542-face-verify/report.json)

[m542-components-verify](../../build/proof-dev/m542-components-verify/report.json)

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| replacement-edge-face-table | 738,958 | 488,500 | 4,874,560 | 0.365 |
| replacement-triangle-face-table | 878,800 | 546,412 | 5,457,035 | 0.416 |
| replacement-four-face-table | 799,359 | 520,192 | 5,193,855 | 0.417 |
| replacement-five-face-table | 983,429 | 575,501 | 5,748,514 | 0.468 |
| replacement-wheel-face-table | 2,465,947 | 828,975 | 8,275,883 | 0.921 |
| replacement-edge-component | 770,052 | 506,641 | 5,060,639 | 0.365 |
| replacement-triangle-component | 896,951 | 561,468 | 5,613,175 | 0.416 |
| replacement-four-component | 825,978 | 537,234 | 5,369,366 | 0.417 |
| replacement-five-component | 989,482 | 587,874 | 5,878,427 | 0.469 |
| replacement-wheel-component | 2,266,610 | 807,226 | 8,071,001 | 0.821 |

The graph application fold and the distinction between ordinary and natural cardinality resolved the face table's final equality conversions. The external goal-counter interval is in `build/proof-dev/m542-components-verify/tokens.json`.


## M5.4.2 replacement geometry and M5.4.3 size transfer (2026-11-29)

Checked list cycles identify each permutation orbit. The exact family
inserts every distinct orbit once. Opposite edge darts are in different
face classes. The orbit counts and one component verify the Euler
identity. Each dart outside a specified perimeter belongs to a
three-element node orbit.

Reversing a proper simple ring swaps the strict regions, preserving
both thresholds. At the same disk size and seam length, the two patch
dart equations and integer translation transfer a strict remainder
comparison to the ambient maps.

Both C checkers accepted 36 continuation, fresh finitary construction
and reuse certificates across these reports. Timings are the fresh
prover command's wall time.

[m543-replacement-smaller-verify](../../build/proof-dev/m543-replacement-smaller-verify/report.json)

[m543-reverse-nontrivial-verify](../../build/proof-dev/m543-reverse-nontrivial-verify/report.json)

[m542-orbits-verify](../../build/proof-dev/m542-orbits-verify/report.json)

[m542-geometry-verify](../../build/proof-dev/m542-geometry-verify/report.json)

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| patch-replacement-smaller | 689,069 | 456,501 | 4,555,424 | 0.365 |
| map-snip-reverse-nontrivial | 2,645,280 | 1,506,325 | 15,243,882 | 1.168 |
| replacement-edge-orbit-counts | 1,005,041 | 569,459 | 5,694,970 | 0.565 |
| replacement-triangle-orbit-counts | 1,663,173 | 808,097 | 8,126,934 | 0.967 |
| replacement-four-orbit-counts | 1,320,828 | 697,533 | 7,000,043 | 0.769 |
| replacement-five-orbit-counts | 2,117,178 | 950,974 | 9,584,202 | 1.221 |
| replacement-wheel-orbit-counts | 6,663,139 | 2,151,737 | 21,828,470 | 3.280 |
| replacement-edge-geometry | 1,141,844 | 616,439 | 6,172,509 | 0.616 |
| replacement-triangle-geometry | 1,931,289 | 861,094 | 8,665,651 | 1.119 |
| replacement-four-geometry | 1,542,815 | 755,986 | 7,592,834 | 0.869 |
| replacement-five-geometry | 2,583,426 | 1,047,999 | 10,562,857 | 1.422 |
| replacement-wheel-geometry | 7,849,835 | 2,220,281 | 22,523,783 | 3.730 |

GDB identified where the count proof crossed named and opened forms. For concrete Euler arithmetic, the natural-successor bridge now explicitly compares the opened natural-number predicate while specializing its theorem. The external goal-counter interval is in `build/proof-dev/m542-geometry-verify/tokens.json`.


## M5.4.2 replacement traces and M5.4.3 sewn colorability (2026-11-29)

The actual tagged sew is eligible and strictly smaller under the
chordlessness and replacement geometry premises. Minimality yields its
colorability. The checked forward trace entry law identifies each
difference in the small bases. For the wheel, cardinal inclusion rules
out five distinct colors. Five disjunctions give an alternating block
on the outer pentagon and hence three repeated consecutive differences.

Both C checkers accepted 15 continuation, fresh finitary construction
and reuse certificates across these reports. Timings are the fresh
prover command's wall time.

[m543-replacement-colorable-verify](../../build/proof-dev/m543-replacement-colorable-verify/report.json)

[m542-repeated-trace-verify](../../build/proof-dev/m542-repeated-trace-verify/report.json)

[m542-wheel-trace-verify](../../build/proof-dev/m542-wheel-trace-verify/report.json)

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-snip-replacement-colorable | 4,150,795 | 2,234,892 | 22,682,163 | 1.869 |
| color-trace-value | 33,014 | 21,083 | 196,457 | 0.032 |
| replacement-four-trace | 1,183,986 | 619,725 | 6,200,478 | 0.617 |
| replacement-five-trace | 1,585,741 | 696,304 | 6,967,998 | 0.768 |
| replacement-wheel-trace | 3,802,027 | 1,129,630 | 11,337,305 | 1.519 |

The patch projections are opened at the theorem applications to preserve the named map and list views. The wheel's subset transport uses the binder-aware object congruence interface. The external goal-counter interval is in `build/proof-dev/m542-wheel-trace-verify/tokens.json`.


## M5.4.2 zero XOR and bounded trace shapes (2026-11-29)

Structural list induction telescopes the open trace to its endpoint
difference. Closing at the first color gives zero XOR. The trace-space
builder applies this to its actual color-word witness. The bounded
shape proofs inspect only actual nonzero trace entries and use the
verified XOR fold to exclude the impossible equality partitions.

Both C checkers accepted 21 continuation, fresh finitary construction
and reuse certificates. Timings are the fresh prover command's wall time.

[m542-telescope-verify](../../build/proof-dev/m542-telescope-verify/report.json)

[m542-short-shapes-verify](../../build/proof-dev/m542-short-shapes-verify/report.json)

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| color-path-trace-xor | 461,791 | 291,643 | 2,883,573 | 0.215 |
| color-trace-xor-zero | 472,125 | 298,566 | 2,954,081 | 0.215 |
| trace-space-xor-zero | 481,230 | 303,867 | 3,008,335 | 0.216 |
| replacement-two-trace-shape | 537,314 | 329,557 | 3,268,921 | 0.265 |
| replacement-three-trace-shape | 598,865 | 352,138 | 3,498,573 | 0.266 |
| replacement-four-trace-shape | 794,164 | 414,577 | 4,137,936 | 0.367 |
| replacement-five-trace-shape | 1,636,818 | 656,291 | 6,611,399 | 0.619 |

The list extensionality callback checked one symbolic cons representation per length. The cyclic special case needed the exact default evaluation of the head on an empty list. The combined goal-counter interval continues through the short Birkhoff exclusions below.

## M5.4.2–M5.4.3 short compatibility and Birkhoff exclusions (2026-11-29)

The affine palette rows transport actual trace membership to fixed literal
representatives at lengths two and three. A simple disk edge cycle now has
the trace membership rule parallel to the remainder's node perimeter.
The sew theorem relates ambient colorability to an actual compatible pair in
the two trace families. Palette closure on the two opposite cut disks
supplies a reversed pair, and rotating its transferred member gives the
seam convention of the opposite patch.

Both C checkers accepted 33 continuation, fresh finitary construction and
reuse certificates across the reports below. The fresh Birkhoff proofs also
use the verified certificates of their two short chordlessness and
replacement-basis dependencies. Times are fresh prover wall times.

- [Palette rows and palette-word regression](../../build/proof-dev/m542-palette-rows-retry/report.json)
- [Short compatibility and edge trace families](../../build/proof-dev/m542-compatibility-edge-verify/report.json)
- [Actual seam trace families](../../build/proof-dev/m543-seam-families-retry/report.json)
- [Opposite-disk gluing and Birkhoff exclusions](../../build/proof-dev/m543-birkhoff-short-verify/report.json)

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| trace-palette-rows | 61,273 | 41,932 | 392,175 | 0.032 |
| color-word-palette-trace-on | 258,006 | 146,057 | 1,410,751 | 0.115 |
| map-boundary-edge-trace-valid | 418,746 | 104,765 | 991,126 | 0.214 |
| map-edge-trace-family-member | 422,656 | 111,917 | 1,063,760 | 0.215 |
| replacement-two-trace-compatibility | 999,460 | 587,966 | 5,891,850 | 0.467 |
| replacement-three-trace-compatibility | 1,262,374 | 693,483 | 6,971,121 | 0.568 |
| patch-colorability-trace-families | 1,232,984 | 719,813 | 7,229,070 | 0.567 |
| map-snip-replacement-trace-hit | 4,499,861 | 2,390,798 | 24,267,344 | 2.071 |
| map-snip-opposite-trace-glue | 3,663,093 | 2,015,010 | 20,431,758 | 1.719 |
| map-snip-birkhoff-two | 8,056,105 | 4,103,776 | 43,881,936 | 3.728 |
| map-snip-birkhoff-three | 8,829,361 | 4,370,141 | 46,774,891 | 3.981 |

The fresh runs exposed named-selector and constructed-graph aliases in the
patch consumer. The fix opens the corresponding selector or graph at its
application. Packed ring arguments preserve the original input symbol through
named theorem application. The matched continuation for the two
Birkhoff builders generated 27,504 and 28,575 calls, respectively, from
the saved gluing state. The
[goal counter](../../build/proof-dev/m543-birkhoff-short-verify/tokens.json)
covers the work from zero XOR through this checkpoint, including parallel
investigation of four-port active-rank transport.

## M5.4.2 four- and five-port compatibility (2026-11-29)

The four-port switch selects an edge in the actual noncrossing matching.
The active-prefix calculation verifies each literal port's rank using
selection restricted to its prefix. The five-port switch uses the same
rank calculation with one singleton omitted. The support proof derives
its cases from occupied vertices, degree bounds, and the adjacent edge
required by the wheel. An overlapping support edge gives actual trace
members by the checked palette action and reversal.

Both C checkers accepted 21 continuation, fresh finitary construction and
reuse certificates across these reports. Times are fresh prover wall times.

- [Four-port proof and consumers](../../build/proof-dev/m542-four-compatibility-normalized/report.json)
- [Five-port proof and consumers](../../build/proof-dev/m542-five-compatibility-verify/report.json)

| Theorem | Generated calls | Exported steps | Bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| replacement-four-constant-switch | 726,195 | 459,228 | 4,576,865 | 0.365 |
| replacement-four-basis-palettes | 2,637,460 | 1,197,017 | 12,084,007 | 1.169 |
| replacement-four-trace-compatibility | 2,976,436 | 1,311,577 | 13,237,621 | 1.320 |
| replacement-five-basis-support | 11,253,450 | 3,450,620 | 35,033,046 | 4.226 |
| replacement-five-support-switch | 2,469,698 | 1,162,500 | 11,711,205 | 1.018 |
| replacement-five-support-overlap | 1,006,229 | 185,798 | 1,867,019 | 0.267 |
| replacement-five-trace-compatibility | 14,820,456 | 4,519,809 | 45,955,460 | 5.681 |

Rejecting a palette branch at the first incompatible checked equality
reduced the four-basis continuation from 1,007,437 generated calls and
412,539 exported steps to 644,191 and 272,671 on the same initial
state. Fresh checking exposed palette graph preparation under an outer
fold and a named injectivity view in the closed restriction proof. The
six required palette proofs now prepare before entry to the folds, and
the restriction proof opens injectivity at its projection.
The [goal counter](../../build/proof-dev/m542-five-compatibility-verify/tokens.json)
covers the four- and five-port integration interval.

## M5.4.3 full Birkhoff exclusions (2026-11-29)

The chord witness uses exact cut face orbits and edge rows. Both
child words use actual consecutive arcs, and face injectivity uses the
checked original boundary indices. Edge and node closure propagate
the partition of node regions to every dart. Strict interior and
exterior witnesses give the smaller contradiction at threshold zero.
The length-five exclusion retains threshold one on the original ring.

Both C checkers accepted the two full exclusions in continuation,
fresh finitary construction and reuse. The fresh certificates include
chord witness extraction, child construction, strict face transfer,
the two chordless contradictions and the previous exclusions.

- [Generated proofs from the chord checkpoint](../../build/proof-dev/m543-birkhoff-all-packed/report.json)
- [Full Birkhoff verification](../../build/proof-dev/m543-birkhoff-all-verify/report.json)

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-snip-birkhoff-four | 11,478,053 | 5,337,667 | 57,834,546 | 5.029 |
| map-snip-birkhoff-five | 30,217,622 | 10,134,370 | 113,255,817 | 12.154 |

The bounded arc proof uses list range witnesses after a folded domain
transport became sensitive to the shape of the parent list. The
builder expands and repacks the nontrivial-ring predicate when passing
from the original packed argument to separately constructed children.
The [goal counter](../../build/proof-dev/m543-birkhoff-all-verify/tokens.json)
covers the chordless consumers, chord shortening and verification.

## M5.4.4 double-dart lemma (2026-11-29)

The two real strict-face witnesses in `[x,Ey]` make the length-two
exclusion apply directly. The cubic-node lemma identifies the third face
at either endpoint, and the simple two-ring builder reuses the bounded
rlink word construction.

Both C checkers accepted [the verification](../../build/proof-dev/m544-double-dart-raw-verify/report.json)
in continuation, fresh finitary construction and reuse.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-edge-face-distinct | 263,921 | 187,925 | 1,829,726 | 0.114 |
| map-minimal-node-third-face | 1,836,352 | 1,026,380 | 10,364,042 | 0.866 |
| replacement-two-rlink-ring | 335,812 | 228,919 | 2,239,637 | 0.166 |
| map-double-dart | 8,065,268 | 4,128,399 | 44,149,933 | 3.773 |

Fresh construction exposed graph-range recipe preparation under a graph
binder fold. The recipe now opens its own graph definition while building
its formal case. The graph-function suite exercises first use under the fold.
The [goal counter](../../build/proof-dev/m544-double-dart-raw-verify/tokens.json)
includes early spoke-cycle development in the same interval.

## M5.4.4 spoke disk and chordlessness (2026-11-29)

The chosen permutation cycle includes every actual center-face dart.
Mapping inverse node over its reversal gives the cyclic spoke order.
The least disk node region stays within the center and its node
translates. The strict interior is the center face, and the rim band
consists of adjacent faces. An ambient chord gives the three-ring
`[N(y₂), E(z), E(N(y₁))]` with strict witnesses on both sides.

Both C checkers accepted continuation, fresh finitary construction, and
reuse for [simplicity and interior](../../build/proof-dev/m544-spoke-interior-verify/report.json)
and [ambient chordlessness](../../build/proof-dev/m544-spoke-chords-verify/report.json).

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-spoke-ring-simple | 8,259,957 | 4,206,105 | 45,308,467 | 3.826 |
| map-spoke-disk-interior | 2,246,433 | 1,246,040 | 12,591,653 | 1.019 |
| map-snip-strict-points-nontrivial | 557,123 | 390,586 | 3,883,216 | 0.268 |
| replacement-three-rlink-ring | 355,158 | 238,497 | 2,336,614 | 0.166 |
| map-spoke-ring-chordless | 9,607,421 | 4,663,702 | 50,503,480 | 4.327 |

The ring proof reads the actual list-map binder from its definition
to preserve context lifting. The path closure uses a reconstructed
pair of the same fields as the disk definition. The
[goal counter](../../build/proof-dev/m544-spoke-chords-verify/tokens.json)
includes the scope and orientation fixes made while developing these proofs.

## M5.4.4 face arity and neighbor classes (2026-11-29)

The arity proof uses the actual strict exterior when it is nonempty.
With empty strict exterior, four independent face-class families give
a proper ambient coloring. The square assignment merges only opposite
rim faces. The common-neighbor set projects actual carrier darts to
their face orbits. For adjacent faces the representatives are the
preceding and following spoke darts. For nonadjacent faces the four-cycle
chord theorem makes any two common neighbors adjacent. A triangle of
spoke faces would close the successor orbit in three darts.

Both C checkers accepted continuation, fresh finitary construction, and
reuse in the [arity](../../build/proof-dev/m544-minimum-arity-verify/report.json),
[neighbor geometry](../../build/proof-dev/m544-neighbor-geometry-verify/report.json),
and [common-count bound](../../build/proof-dev/m544-common-count-complete-verify/report.json)
reports.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-spoke-face-arity | 12,472,834 | 5,746,220 | 62,912,769 | 5.380 |
| map-independent-face-classes-colorable | 693,982 | 452,647 | 4,516,964 | 0.317 |
| map-spoke-adjacent-common-count | 12,520,072 | 5,771,949 | 63,310,336 | 5.431 |
| map-spoke-adjacent-edge-rim | 9,586,782 | 4,673,847 | 50,606,174 | 4.380 |
| map-minimal-four-cycle-chord | 11,507,767 | 5,405,280 | 59,444,869 | 5.030 |
| map-spoke-ring-no-face-triangle | 12,518,744 | 5,769,550 | 63,276,876 | 5.432 |
| map-spoke-common-count-max | 12,791,634 | 5,893,036 | 64,856,009 | 5.531 |

The [arity counter](../../build/proof-dev/m544-minimum-arity-verify/tokens.json)
includes work on the shared ordinal cases used by the bounded rim coloring.
The [common-count counter](../../build/proof-dev/m544-common-count-complete-verify/tokens.json)
also includes the first local occurrence and finite-image proof drafts.

## M5.5b.1 kernel face transport and the cubic step (2026-11-29)

Face closure of the kernel gives an orbit agreement. The preembedding
transports that orbit onto the ambient face, and preserved arity cancels
collisions within the source face. The finite cancellation law removes
one colliding argument while preserving the entire image. At a cubic
kernel node the face equation and the next two edge equations transport
the inverse-node steps. The two cubic laws then align the third edge.

Both C checkers accepted continuation, fresh finitary construction, and
saved-result reuse in the [finite-image](../../build/proof-dev/m55-finite-image-cancel-verify/report.json)
and [occurrence](../../build/proof-dev/m55-orbit-and-central-verify/report.json)
reports.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| finite-equal-image-cancel | 565,711 | 397,422 | 3,948,269 | 0.315 |
| map-ring-kernel-face-closed | 648,604 | 430,386 | 4,289,747 | 0.315 |
| embedding-occurs-face-image | 670,039 | 444,819 | 4,436,277 | 0.316 |
| embedding-occurs-face-injective | 698,070 | 462,200 | 4,611,565 | 0.316 |
| embedding-occurs-central-triangle | 1,856,078 | 1,039,640 | 10,500,058 | 0.869 |

The [external token measurement](../../build/proof-dev/m55-orbit-and-central-verify/tokens.json)
also includes the first central walk and path retargeting drafts. The
proof runner isolated the guarded contradiction in the finite collision
case. A scoped fold for cardinality and finite sets kept the exact
premises available at the occurrence consumer.

## M5.5b.1 central cover and walk (2026-11-29)

The occurrence's face cover yields an actual central dart in every
kernel face. The connectivity field joins two such representatives.
An rlink path can change its initial dart when the edge-mate face
agrees. This gives a nonempty path from the requested initial dart
to the target kernel face, with its tail in the central kernel.

Both C checkers accepted continuation, fresh finitary construction,
and reuse in the [central walk](../../build/proof-dev/m55-central-walk-verify/report.json)
and [list terminal](../../build/proof-dev/m55-list-last-snoc-verify/report.json)
reports.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| list-last-or-snoc | 289,897 | 199,705 | 1,944,832 | 0.164 |
| map-rlink-path-retarget-start | 319,965 | 217,783 | 2,128,961 | 0.164 |
| embedding-occurs-central-cover | 652,841 | 433,143 | 4,317,628 | 0.316 |
| embedding-occurs-central-walk | 750,440 | 489,770 | 4,890,569 | 0.366 |

## M5.5b.1 face-simple central loop (2026-11-29)

The rlink presentation with a prepended start uses an ordinary finite
list path. Snoc induction shortens its tail. When the new dart repeats
a face, keep the prefix before that face and change the incoming link
to end at the new dart. For a returning walk, remove the final dart
and close its incoming link at the starting face.

Both C checkers accepted continuation, fresh finitary construction,
and saved-result reuse for the [list laws](../../build/proof-dev/m55-list-path-tools-verify/report.json)
and the [central loop](../../build/proof-dev/m55-cycle-loop-verify/report.json).

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-rlink-path-linear | 320,859 | 219,778 | 2,149,427 | 0.164 |
| map-rlink-path-simplify | 855,812 | 565,726 | 5,660,641 | 0.416 |
| map-rlink-path-close | 857,571 | 535,117 | 5,348,769 | 0.417 |
| embedding-occurs-central-cycle | 1,022,565 | 649,527 | 6,511,602 | 0.518 |

The [external token measurement](../../build/proof-dev/m55-cycle-loop-verify/tokens.json)
also includes the first disk orientation and nesting proofs. The checked
list prefix and path interfaces handled most of the loop proof. Explicit
length normalization was needed when converting the list cycle to the
map ring, since the latter counts the normalized word in its graph.

## M5.5b.1 orientation of the exceptional loop (2026-11-29)

Centrality is stable under the edge involution. If the exceptional
dart's edge mate were on the cycle, it would have to be central
or equal to the exceptional dart. Properness follows from plainness,
the minimum ring length, and the absence of this edge mate.
If the disk meets the source perimeter face band, node closure
and the perimeter's node cycle put the entire perimeter in the disk.
Face saturation away from the exceptional loop then puts its whole
band on that side. The reverse cut places the opposite disk in the
kernel.

Both C checkers accepted continuation, fresh finitary construction,
and saved-result reuse in the [orientation report](../../build/proof-dev/m55-exception-orient-verify/report.json).

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| embedding-occurs-central-edge | 656,721 | 189,656 | 1,849,180 | 0.315 |
| embedding-occurs-exceptional-proper | 852,031 | 546,705 | 5,470,418 | 0.416 |
| map-disk-node-kernel-side | 2,664,370 | 1,510,659 | 15,288,690 | 1.219 |
| embedding-occurs-oriented-exception | 2,911,638 | 1,642,076 | 16,627,381 | 1.321 |

The central-edge proof uses ambient typing and plainness. Its fresh
builder also prepares kernel face closure through the shared occurrence
view, which accounts for most of the gap with its exported proof.
The [external token measurement](../../build/proof-dev/m55-exception-orient-verify/tokens.json)
also includes the first rerooting and arc interface drafts.

## M5.5b.1 first strict disk descent (2026-11-29)

The exceptional loop can be rooted at its exceptional dart in either
orientation. Appending the edge mate of the next node dart opens the
parent into a face-simple path. With no contact on the face of the
second-next exceptional edge mate, re-root the open path there and
close it using the appended dart. The child misses the old head.
Every other parent rim dart lies on the child rim, so the nesting law
gives a strict decrease of the actual disk cardinality.

Both C checkers accepted continuation, fresh finitary construction,
and saved-result reuse in the [strict descent report](../../build/proof-dev/m55-second-nohit-verify/report.json).

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-disk-rlink-side | 2,545,533 | 1,444,759 | 14,615,855 | 1.167 |
| embedding-occurs-rooted-exception | 3,003,643 | 1,697,850 | 17,194,727 | 1.369 |
| embedding-occurs-splice-data | 921,247 | 587,762 | 5,884,068 | 0.468 |
| embedding-occurs-second-child-nohit | 2,719,098 | 1,534,037 | 15,524,383 | 1.272 |

The [external token measurement](../../build/proof-dev/m55-second-nohit-verify/tokens.json)
includes list splitting and the drafts for propagating the disk side
through a whole arc.

## M5.5b.1 second-successor face contact (2026-11-29)

Split the parent tail before the first dart on the face of the
second-successor edge mate. That dart supplies the closing link on
the child's prefix. The appended terminal dart is outside the child
because its face is disjoint from the child rim and contains the
excluded old head. Side agreement along the omitted suffix proves
that the whole suffix is outside, which gives strict disk descent.

Both C checkers accepted continuation, fresh finitary construction,
and saved-result reuse in the [face-contact report](../../build/proof-dev/m55-second-contact-verify/report.json).

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-disk-rlink-arc-outside | 2,559,555 | 1,453,275 | 14,702,161 | 1.168 |
| map-disk-rlink-arc-inside | 2,559,351 | 1,452,832 | 14,697,659 | 1.169 |
| embedding-occurs-second-child-contact | 2,881,119 | 1,623,970 | 16,436,628 | 1.321 |

The face-contact builder itself generated 73,440 calls. Most fresh
work belongs to shared prerequisites. Opening the instantiated
predicate split exposed the two implications at their actual binder
depth. The [external token measurement](../../build/proof-dev/m55-second-contact-verify/tokens.json)
includes the first-successor draft.

## M5.5b.1 kernel edge preservation (2026-11-29)

The first-successor construction stops a returning central path at the
first face of the extended parent tail. It keeps its own prefix and
the parent's remaining suffix, with the appended terminal dart as
the new head. The two arc transport laws keep the new prefix inside
the parent and the omitted parent arc outside the child. The descent
theorem combines this splice with both second-successor cases. Strong
induction rules out exceptional loops for every occurrence and proves
the edge equation when both source darts belong to the kernel.

Both C checkers accepted continuation, fresh finitary construction,
and saved-result reuse in the [first-child report](../../build/proof-dev/m55-first-child-verify/report.json)
and the [kernel-edge report](../../build/proof-dev/m55-kernel-edge-verify/report.json).

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| embedding-occurs-central-cycle | 1,022,835 | 649,594 | 6,512,334 | 0.515 |
| embedding-occurs-first-child | 3,099,115 | 1,729,902 | 17,514,861 | 1.420 |
| embedding-occurs-exception-descent | 3,610,321 | 1,957,520 | 19,835,649 | 1.619 |
| embedding-occurs-kernel-edge-preserving | 3,907,237 | 2,122,872 | 21,522,846 | 1.821 |

The edge builder generated 15,775 steps itself. Quantifying the
occurrence data inside the induction row kept the map projections
independent of the natural-number binder. The first-child report
also checks the central-cycle refactor from a fresh base. See the
[external token measurement](../../build/proof-dev/m55-kernel-edge-verify/tokens.json).

## M5.5b.2 source disk and radius path (2026-11-29)

The source perimeter cannot contain both darts of any edge. Such an
edge would make its perimeter face a singleton. With the edge-image
word in source order, inverse node steps identify its face classes
with those of the original perimeter. The reverse rim has the original
perimeter's range. Its disk seeds are already on that rim, so its node
region is precisely the rim. Complementing the reverse cut gives the
off-perimeter disk, whose strict face interior is the kernel. The
radius witness also gives an actual path from the first dart's edge
mate to the second dart with a five-entry kernel tail.

Both C checkers accepted continuation, fresh finitary construction,
and saved-result reuse for all four results. The [source disk report](../../build/proof-dev/m552-perimeter-edge-disk-verify/report.json)
also checks its prerequisite chain from a fresh base.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| embedding-patch-perimeter-edge-off | 725,678 | 477,039 | 4,762,510 | 0.365 |
| embedding-patch-kernel-radius-path | 803,280 | 519,693 | 5,191,568 | 0.415 |
| embedding-patch-perimeter-edge-ring | 773,605 | 501,768 | 5,013,521 | 0.365 |
| embedding-patch-perimeter-edge-disk | 2,762,436 | 1,557,067 | 15,763,390 | 1.218 |

The radius witness uses a region selected inside the outer selected
kernel region. Exposing both selections recovered the actual middle
face before applying face closure. The fresh `map-snip-birkhoff-five`
regression also passed both C checkers after the shared list and ring
changes. It generated 28,928,867 calls and exported 10,126,046 steps,
113,639,122 bytes, in 53.328 seconds. See the [regression report](../../build/proof-dev/m543-birkhoff-five-fresh-regression/report.json).

## M5.5b.2 chord cuts and nonempty source interiors (2026-11-29)

The general chord cut gives both actual child lists and a disjoint
partition of the parent node disk. Each strict child interior is its
node disk intersected with the parent's strict interior. An empty
strict source disk with tail on the edge-image perimeter gives a
strictly shorter such disk, by cutting at a dart chosen from the cubic
node of its root. Strong induction on list length rules it out.

Both C checkers accepted continuation, fresh finitary construction,
and saved-result reuse. See the [chord report](../../build/proof-dev/m552-chord-cut-verify/report.json)
and the [source interior report](../../build/proof-dev/m552-source-interior-verify/report.json).

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-rlink-ring-reroot-at | 760,969 | 514,028 | 5,135,072 | 0.365 |
| map-snip-chord-cut | 2,799,922 | 1,588,612 | 16,097,864 | 1.269 |
| map-snip-chord-cut-strict | 2,833,194 | 1,605,956 | 16,274,770 | 1.270 |
| embedding-patch-source-empty-child | 3,138,022 | 1,766,709 | 17,916,006 | 1.469 |
| embedding-patch-source-disk-nonempty | 3,162,087 | 1,781,982 | 18,071,586 | 1.420 |

The rim-invariance theorem transports node disks, edge interiors,
face bands and strict interiors across re-rooting. Keeping that transport
named let the source descent reuse the ordinary chord cut in both cases.

## M5.5b.2 source chordlessness and dart incidences (2026-11-29)

Both strict chord children contain a kernel dart. Starting at the edge
mate of the first witness, the five-entry kernel path stays on that
child's side and reaches the other witness, violating the disjoint node
partition. If a live boundary face meets the original perimeter at
`y`, precisely `y` and `E(N(y))` on that face have mates in the band.
Any additional such dart would be a chord with both ends off the
perimeter. Splitting the finite face into its two incidence sets gives
a kernel edge witness and a dart count at most four.

Both C checkers accepted continuation, fresh finitary construction,
and saved-result reuse. See the [chordlessness report](../../build/proof-dev/m552-source-chord-verify/report.json)
and [incidence report](../../build/proof-dev/m552-incidence-verify/report.json).

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-snip-chord-cut-bands | 2,774,278 | 223,083 | 2,182,736 | 1.168 |
| embedding-patch-source-chordless | 3,456,963 | 1,947,295 | 19,758,488 | 1.569 |
| embedding-patch-perimeter-dart-count | 3,482,822 | 1,960,482 | 19,892,576 | 1.569 |
| embedding-patch-kernel-incidence-bounds | 3,497,225 | 1,968,624 | 19,975,104 | 1.571 |

The distinct unordered-pair count moved to the cardinal library and is
shared by the source dart count and ambient spoke class counts. Both
checkers also accepted fresh `map-spoke-adjacent-common-count` after
the move, with 12,519,853 generated calls, 5,771,853 exported steps,
63,310,352 bytes, and 5.586 prover seconds. The [external token measurement](../../build/proof-dev/m552-source-chord-verify/tokens.json)
covers work from the source disk through the chordlessness proof.

Preparing only the relevant band lemmas reduced the fresh chord band
proof to 317,619 generated calls, 218,981 exported steps, 2,141,258
bytes and 0.164 prover seconds. Both checkers accepted the result on
the identical finitary challenge input. See the [preparation report](../../build/proof-dev/m552-chord-bands-preparation/report.json).

## M5.5b.2 kernel face lifting and path images (2026-11-29)

The full face of a kernel dart lies in the kernel. The occurrence maps
the face step and lifts any dart of an image face to its chosen source
face. An rlink between kernel darts has a kernel edge mate and maps to
an ambient rlink. Applying this at neighboring list indices transports
the actual list path and keeps all mapped entries on the ambient carrier.

Both C checkers accepted each fresh construction and both forms of reuse.
See the [kernel link report](../../build/proof-dev/m552-kernel-links-verify/report.json)
and [external token measurement](../../build/proof-dev/m552-kernel-links-verify/tokens.json).

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-ring-kernel-face-contained | 649,337 | 430,832 | 4,294,188 | 0.315 |
| embedding-occurs-kernel-face-step | 651,246 | 431,505 | 4,301,262 | 0.315 |
| embedding-occurs-lift-face-dart | 673,199 | 446,380 | 4,452,016 | 0.316 |
| embedding-occurs-kernel-rlink | 3,936,433 | 2,139,092 | 21,687,489 | 1.821 |
| embedding-occurs-kernel-path-image | 3,946,612 | 2,144,615 | 21,743,001 | 1.874 |

The list-value transport uses a local raw domain view for the index-to-range
law. The occurrence and list operators stay folded through the ambient path.

## M5.5b.2 hom-ring reversal, pruning and short-ring classification (2026-11-29)

The mapped image of a defective source path is a proper simple rlink ring.
Reversal constructs a new defective source path whose ambient image is
exactly the once-rotated mirror of the original. The repeated-label split
retains a strictly shorter source tail with the same endpoint or produces
a strictly shorter defective hom ring. The Birkhoff bounds at lengths two
through five and finite face-class counting give an oriented defective ring
with empty strict interior or a pentagon enclosing one complete face orbit.
The face predecessor stays in the kernel and commutes with the occurrence.

Both C checkers accepted continuation, fresh finitary construction and reuse.
See the [hom-ring report](../../build/proof-dev/m552-hom-verify/report.json),
[reversal report](../../build/proof-dev/m552-hom-reverse-verify/report.json),
[pruning report](../../build/proof-dev/m552-hom-prune-verify/report.json) and
[classification report](../../build/proof-dev/m552-short-side-verify/report.json).

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| embedding-occurs-hom-ring-intro | 3,958,003 | 2,150,834 | 21,804,577 | 1.819 |
| embedding-occurs-hom-ring-proper | 3,981,548 | 2,163,610 | 21,934,631 | 1.821 |
| embedding-hom-face-labels | 51,897 | 36,222 | 339,266 | 0.035 |
| embedding-occurs-hom-ring-closing-image | 736,927 | 247,964 | 2,435,432 | 0.365 |
| embedding-occurs-kernel-path-prefix-mates | 3,947,226 | 2,146,032 | 21,757,162 | 1.820 |
| embedding-occurs-mirror-kernel-word-image | 3,918,608 | 2,130,239 | 21,597,620 | 1.822 |
| embedding-occurs-hom-ring-reverse | 4,120,810 | 2,237,835 | 22,685,635 | 1.924 |
| embedding-occurs-kernel-path-collision | 4,091,722 | 2,227,750 | 22,584,685 | 1.920 |
| map-snip-short-ring-small-side | 29,521,337 | 10,254,618 | 111,880,408 | 13.155 |
| embedding-occurs-kernel-face-predecessor | 683,517 | 451,197 | 4,500,967 | 0.317 |
| map-disk-strict-face-small-count | 779,593 | 509,607 | 5,092,888 | 0.418 |
| embedding-occurs-short-hom-ring-side | 30,443,842 | 10,761,383 | 119,200,385 | 13.260 |

The [list factor report](../../build/proof-dev/m552-list-factor-verify/report.json)
and [block length report](../../build/proof-dev/m552-list-block-lengths-verify/report.json)
record the generic list lemmas. Preserving the image operator's binder during
substitution kept the strict side count folded through the mirror and rotation.
The [external token measurement](../../build/proof-dev/m552-short-side-verify/tokens.json)
covers reversal, pruning and classification.

## M5.5b.2 kernel fullness and the boundary extension (2026-11-29)

For an empty strict interior, a third-face contact at the terminal
image gives either an original closing link or a smaller empty defective
ring. For the pentagon, the actual spoke order lifts through the kernel.
A boundary face can contribute at most four off-band mates, so it cannot
support the five distinct spoke darts. Short-path induction excludes all
short defects. Fullness then gives injectivity on the kernel, and the
extension uses the displayed edge and cubic-node formulas on the rest of
the disk carrier.

Both C checkers accepted the [empty-ring descent](../../build/proof-dev/m552-hom-empty-close-verify/report.json),
[pentagon obstruction](../../build/proof-dev/m552-pentagon-obstruction-verify/report.json),
[fullness](../../build/proof-dev/m552-fullness-verify/report.json), and
[boundary extension](../../build/proof-dev/m552-extension-verify/report.json)
in continuation, fresh construction and reuse.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| embedding-occurs-empty-hom-ring-close | 4,495,621 | 2,444,772 | 24,819,228 | 2.070 |
| embedding-occurs-pentagon-hom-ring-close | 13,577,929 | 6,384,541 | 72,301,856 | 6.384 |
| embedding-occurs-kernel-full | 31,761,537 | 11,427,049 | 131,903,925 | 14.112 |
| embedding-occurs-extension-values | 4,449,639 | 2,423,700 | 24,603,212 | 2.070 |
| embedding-occurs-extension-edge | 4,453,957 | 2,426,529 | 24,632,057 | 2.122 |
| embedding-occurs-extension-node | 4,491,385 | 2,443,328 | 24,804,126 | 2.074 |
| embedding-occurs-extension-injective | 31,915,658 | 11,501,068 | 131,316,557 | 13.905 |

The [external token measurement](../../build/proof-dev/m552-extension-verify/tokens.json)
covers the short-ring exclusions, kernel fullness, boundary extension and
initial source-disk and complement work.

## M5.5b.3 source disk and perimeter complement (2026-11-29)

The ordered source edge image cuts out the off-perimeter carrier. The
source disk has its inherited node and interior edge values, a simple
edge seam, and one component for a nonempty seam. The empty seam keeps
the original connected source map. The generic complement uses disjoint
permutation blocks and constructs its face from edge and node. The
reverse perimeter proof is shared with the canonical cut.

Both C checkers accepted the [disk and complement batch](../../build/proof-dev/m553-disk-complement-verify/report.json)
in continuation, fresh construction and reuse.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| ring-list-cyclic-successor | 685,873 | 467,532 | 4,662,679 | 0.315 |
| map-perimeter-complement-valid | 814,764 | 546,736 | 5,468,689 | 0.416 |
| map-perimeter-complement-rim | 856,064 | 569,111 | 5,696,237 | 0.417 |
| embedding-patch-disk-data | 2,944,021 | 1,657,897 | 16,794,082 | 1.371 |
| map-snip-remainder-perimeter | 2,599,041 | 1,482,565 | 14,996,674 | 1.173 |

Fresh verification caught the dependency of the raw graph domain recipe on
its local view. The complement proof retains named map fields while the
reverse-perimeter step uses the original raw graph scope.

## M5.5b.3 actual patch and M5.5b.4 remainder geometry (2026-11-29)

The extension graph preserves disk node and interior edge values. The
mapped seam is an injective word. The entire disk image is closed under
ambient node, and its interior is closed under ambient edge. The remainder
uses the identity injection on the union of the exterior and the seam.
The two mapped seam words are exact reversals. The actual record satisfies
`patchValid`.

With a nonempty seam, the component containing its head contains the seam.
The complement of that component lifts to an ambient edge- and node-closed
set. Ambient connectedness makes it empty. The patch Euler equality and
the two Euler inequalities give remainder planarity. With an empty seam,
the radius witness supplies a dart of the closed disk image. This image
exhausts the ambient carrier, so the empty remainder is planar. Its edge
is inherited everywhere and its node orbits off the seam are inherited.

Both C checkers accepted continuation, fresh construction and reuse in the
[actual patch batch](../../build/proof-dev/m553-actual-patch-verify/report.json)
and the [remainder geometry batch](../../build/proof-dev/m554-geometry-verify2/report.json).

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| embedding-occurs-patch-footprint | 31,950,346 | 11,530,413 | 131,050,227 | 14.106 |
| embedding-occurs-actual-patch | 32,035,271 | 11,569,097 | 132,085,751 | 14.058 |
| map-perimeter-complement-component | 973,136 | 637,115 | 6,384,551 | 0.517 |
| patch-planar-sides | 2,141,737 | 1,210,014 | 12,228,600 | 1.067 |
| embedding-occurs-remainder-geometry | 32,091,225 | 11,598,939 | 132,981,358 | 14.210 |

Fresh Euler arithmetic needed a local raw view of the two patch map
projections when instantiating the integer order translation recipe.
The [external token measurement](../../build/proof-dev/m554-geometry-verify2/tokens.json)
includes the patch and geometry work through initial exterior closure and
the first source-coloring attempt.

## M5.5b.4 seam traces and M5.11b.1 exterior closure (2026-11-29)

The actual cotrace uses the right-rotated remainder perimeter. The mirror
remainder and its mirror perimeter use the forward decoded orientation.
For one clamped coloring, the mirror trace is the reversal of the cotrace
followed by one left rotation. The source disk keeps the same coloring.
An edge between consecutive disk seam darts is correctly colored because
the latter dart has the color of the original edge partner of the former.
The source disk trace is the right rotation of the original source trace.

Both C checkers accepted the [seam alignment batch](../../build/proof-dev/m511-alignment-verify/report.json)
in continuation, fresh construction and reuse.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| embedding-occurs-exterior-closed | 32,289,812 | 11,695,148 | 136,132,118 | 14.205 |
| embedding-patch-disk-coloring | 2,978,828 | 1,677,661 | 16,995,880 | 1.421 |
| embedding-patch-disk-colors | 3,031,982 | 527,602 | 5,273,683 | 1.423 |
| map-perimeter-exterior-seam | 977,689 | 599,844 | 6,007,796 | 0.522 |

## M5.11b.2 decoded goodness and gluing (2026-11-29)

The decoded exterior is the image of the reference cotrace under
reversal followed by left rotation. With semantic goodness at any
member, the closure rule supplies a member that extends to the decoded
graph. The pullback graph reads each dart's actual decoded vertex name
and gives a source coloring with exactly that trace. Source-disk and
remainder trace equations give the rotated reversal in the patch law.
The glued coloring contradicts minimality. The structural table and
encoding equations prove the labeling premise for the native input.

Both C checkers accepted continuation, fresh construction and reuse in the
[native integration report](../../build/proof-dev/m511-encoding-verify/report.json).

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| structure-diagram-label-rows | 715,758 | 489,135 | 4,882,224 | 0.365 |
| encoding-diagram-labeling | 771,416 | 523,861 | 5,235,302 | 0.416 |
| encoding-occurs-good-contradiction | 32,651,381 | 11,854,839 | 139,334,708 | 14.458 |

The native adapter reuses the structural bounded row interface and the
semantic graph equalities. It does not run the structural scan again.
The [external token measurement](../../build/proof-dev/m511-encoding-verify/tokens.json)
covers the final seam, coloring and integration work after the preceding
geometry measurement.

## M6.1–M6.2.1 native baseline and one-edge contraction (2026-11-29)

The native link rule now includes the whole finitary definition library.
The standalone and shared baseline checks caught stale fixed-schema counts
after checked dense structure, encoding and reflection providers were wired.
The two selected native baselines and their exact inventories are in
[the M6 ledger](M6-Sol.md#m611--inventory-exact-inputs-layouts-and-dependencies).

Both C checkers accepted [witness extraction](../../build/proof-dev/m611-witness-verify/report.json)
and [one-edge contraction](../../build/proof-dev/m621-verify/report.json)
in continuation, fresh construction and reuse.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| configuration-exclusion-witness | 4,104 | 2,725 | 25,342 | 0.008 |
| map-contract-edge-valid | 1,453,955 | 860,038 | 8,668,208 | 0.716 |
| map-contract-edge-inherited | 763,785 | 494,227 | 4,939,941 | 0.366 |
| map-contract-edge-orbits | 779,918 | 507,132 | 5,070,652 | 0.367 |

The one-edge proof uses the original edge mate in the second WalkupF.
It opens the edge selector explicitly when aligning that mate with the
existing Walkup field equations.

## M6.2.2 geometric face merging (2026-11-29)

The first WalkupF either removes a singleton face or swaps the successors
of the surviving face predecessor and the original edge mate. In the
swap case the exact merged class is the union of the two old classes
after ordinary skip. The mate has a fixed intermediate edge, so the
second WalkupF uses ordinary face skip. The separate geometry theorem
proves plainness from edge inheritance and precubicity by comparison of
finite node orbit cardinalities.

Both C checkers accepted [geometry and face merging](../../build/proof-dev/m622-contraction-verify/report.json)
in continuation, fresh construction and reuse.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-contract-edge-geometry | 819,323 | 523,864 | 5,240,713 | 0.415 |
| map-contract-edge-face-relation | 1,013,449 | 630,704 | 6,334,144 | 0.517 |

## M6.2.3 conditional coloring lift (2026-11-29)

The lift reads the residual color at a surviving point of each joined old
face class, defaulting to zero for an empty class. The two deleted darts
use the same class. On survivors the exact face relation and inherited
edge steps give the unchanged clamped residual values and the original
endpoint condition. The theorem takes the exact support equation for the
residual list as an explicit hypothesis.

Both C checkers accepted [the coloring lift and face laws](../../build/proof-dev/m623-lift-verify/report.json)
in continuation, fresh construction and reuse.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-contract-joined-face-class | 646,268 | 429,789 | 4,284,144 | 0.314 |
| map-contract-coloring-face-orbit | 271,721 | 193,727 | 1,888,574 | 0.165 |
| map-contract-lift-coloring | 1,611,723 | 940,578 | 9,489,937 | 0.767 |

## M6.3.1 endpoint words and sparsity

The recursive endpoint word interleaves each root with its original edge
mate. Its support is the union of the roots and their edge image. The
sparsity argument uses the inverse of the actual index-to-node-orbit graph.
Even two positions that read the same dart are identified by that argument.

Both C checkers accepted continuation, fresh finitary construction and reuse
in the [word](../../build/proof-dev/m6-verify-contract-endpoints-cons/report.json),
[range](../../build/proof-dev/m6-verify-contract-endpoints-range/report.json)
and [sparsity](../../build/proof-dev/m6-verify-map-sparse-index/report.json)
batches. The same checks passed for the endpoint map and embedded node
relation in the [transport prerequisites batch](../../build/proof-dev/m6-verify-contract-endpoints-map/report.json).

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| contract-endpoints-cons | 371,634 | 241,630 | 2,371,194 | 0.214 |
| contract-endpoints-list | 355,829 | 169,829 | 1,642,728 | 0.165 |
| contract-endpoints-range | 377,795 | 256,208 | 2,517,806 | 0.214 |
| contract-endpoints-edge | 503,119 | 335,238 | 3,321,253 | 0.265 |
| map-sparse-index | 44,321 | 29,179 | 273,130 | 0.032 |
| map-sparse-node-separated | 635,934 | 429,664 | 4,281,849 | 0.365 |
| contract-endpoints-map | 422,585 | 284,972 | 2,810,676 | 0.214 |
| embedding-occurs-contract-node-relation | 31,902,228 | 11,502,123 | 131,333,055 | 14.055 |

## M6.3.2 ambient contract and M6.3.3 chord descent

Both C checkers accepted the [mapped sparsity](../../build/proof-dev/m6-verify-map-sparse-map/report.json),
[ambient contract](../../build/proof-dev/m6-verify-embedding-occurs-contract-basic/report.json)
and [empty-side child](../../build/proof-dev/m6-verify-map-contract-ring-empty-child/report.json)
proofs in continuation, fresh construction and saved-result reuse. The
ambient theorem leaves the size-four triad as a separate mathematical
obligation. The mapped sparsity proof works at bounded indices so it
also excludes repetition of a single dart.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-sparse-map | 87,127 | 56,521 | 529,919 | 0.064 |
| embedding-occurs-contract-basic | 32,003,800 | 11,556,982 | 132,509,362 | 14.056 |
| map-contract-ring-empty-child | 3,636,047 | 1,978,795 | 20,076,025 | 1.719 |
| embedding-patch-source-empty-child | 3,138,042 | 1,766,709 | 17,916,006 | 1.518 |

Both C checkers accepted the [M5 child regression](../../build/proof-dev/m6-verify-embedding-patch-source-empty-child/report.json).
The fresh challenge hash matched [M5.5](../../build/proof-dev/m552-source-interior-verify/report.json).
The proof hash changed after sharing the chord construction. The exported
steps and bytes were identical and generation used 20 additional calls.

## M6.3.3 nonempty strict sides

Both C checkers accepted the [rooted induction](../../build/proof-dev/m6-verify-map-contract-ring-rooted-interior/report.json)
and [two-sided obstruction](../../build/proof-dev/m6-verify-map-contract-ring-nontrivial/report.json)
in continuation, fresh construction and saved-result reuse.
The reverse proof transports the selected tail as an edge image and uses
properness to prevent the old head from also being on the reversed rim.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-contract-ring-rooted-interior | 3,648,276 | 1,986,665 | 20,156,574 | 1.819 |
| map-contract-ring-nontrivial | 3,833,589 | 2,103,585 | 21,342,489 | 1.920 |

Both C checkers also accepted the [M5 native gluing regression](../../build/proof-dev/m6-verify-encoding-occurs-good-contradiction/report.json)
in the three modes. The fresh challenge hash was unchanged. The rerun used
32,600,948 generated calls and 11,854,839 exported steps, with a
139,342,307-byte certificate in 14.456 seconds. The proof hash changed.

## M6.4.1–3 contract-ring obstruction

Both C checkers accepted the [tail injection and length bound](../../build/proof-dev/m6-verify-map-contract-ring-tail-injection/report.json),
[short and exceptional sizes](../../build/proof-dev/m6-verify-map-contract-ring-five/report.json),
[center and endpoint bands](../../build/proof-dev/m6-verify-map-snip-pentagon-center-band/report.json)
and [triad obstruction](../../build/proof-dev/m6-verify-map-contract-triad-band-impossible/report.json)
in continuation, fresh finitary construction and saved-result reuse.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-contract-ring-tail-injection | 1,004,300 | 648,375 | 6,497,899 | 0.515 |
| map-contract-ring-length | 1,010,197 | 651,068 | 6,524,966 | 0.516 |
| map-contract-ring-five | 29,938,502 | 10,498,995 | 115,871,693 | 13.204 |
| map-short-contract-no-ring | 29,984,450 | 10,500,297 | 116,050,403 | 13.307 |
| map-snip-pentagon-center-band | 12,298,819 | 5,723,790 | 63,043,418 | 5.783 |
| map-contract-ring-endpoint-band | 1,945,863 | 674,424 | 6,767,683 | 0.969 |
| map-contract-triad-band-impossible | 12,535,690 | 5,832,131 | 64,061,755 | 5.976 |
| map-valid-contract-no-ring | 30,863,605 | 10,937,003 | 123,334,697 | 13.709 |

The length proof uses finite images and cardinal inclusion. The catalog's
natural pigeonhole statement has no proof builder. The center proof verifies
both orientations and passes the actual spoke band to the triad consumer.

## M6.4.4 ambient contract

Both C checkers accepted the [source disk geometry](../../build/proof-dev/m6-verify-embedding-patch-disk-face-membership/report.json),
[face preservation and reflection](../../build/proof-dev/m6-verify-embedding-occurs-contract-face-forward/report.json)
and [triad and validity](../../build/proof-dev/m6-verify-embedding-occurs-contract-triad/report.json)
in continuation, fresh finitary construction, and saved-result reuse.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| embedding-patch-disk-face-membership | 2,878,071 | 1,623,916 | 16,445,861 | 1.318 |
| embedding-patch-kernel-mate-off | 780,049 | 504,523 | 5,041,559 | 0.366 |
| embedding-occurs-contract-face-forward | 32,032,538 | 11,572,166 | 132,154,342 | 14.009 |
| embedding-occurs-contract-kernel-face | 32,039,980 | 11,575,602 | 132,160,247 | 14.052 |
| embedding-occurs-contract-triad | 32,228,732 | 11,667,689 | 134,832,142 | 15.260 |
| embedding-occurs-ambient-valid-contract | 32,209,335 | 11,670,599 | 134,897,044 | 17.406 |

## M6.5.1–2 eligibility and residual obstruction

Both C checkers accepted [one-edge eligibility](../../build/proof-dev/m652-verify-map-contract-edge-eligible/report.json),
[the residual word](../../build/proof-dev/m652-verify-residual-word-endpoints/report.json),
[exact endpoint support](../../build/proof-dev/m652-verify-map-contract-residual-endpoints/report.json),
[the link and face-label laws](../../build/proof-dev/m652-verify-contraction-links-labels/report.json),
and [the obstruction lift](../../build/proof-dev/m652-verify-map-contract-residual-no-ring/report.json)
in continuation, fresh finitary construction, and saved-result reuse.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-contract-edge-eligible | 1,867,845 | 1,079,081 | 10,892,307 | 0.966 |
| map-contract-residual-word | 357,504 | 242,417 | 2,378,654 | 0.165 |
| map-contract-residual-endpoints | 1,685,912 | 978,867 | 9,873,063 | 0.766 |
| map-contract-edge-rlink | 1,565,910 | 915,633 | 9,233,559 | 0.766 |
| map-contract-edge-ring-labels | 1,576,988 | 924,443 | 9,324,266 | 0.767 |
| map-contract-residual-no-ring | 2,336,624 | 1,338,620 | 13,531,737 | 1.116 |

The bounded list proof uses the library's prefix-image and selection laws.
The ring proof reuses the established list-cycle view in both directions.
The per-row diagnostics distinguished a formal pair argument from a pair
of its projections and exposed a reversed normalized-length equation.

## M6.5.3 contract-coloring existence

Both C checkers accepted [the fixed-bound induction and its root specialization](../../build/proof-dev/m653-verify-valid-contract-coloring/report.json)
in continuation, fresh finitary construction, and saved-result reuse.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| map-contract-coloring-under-bound | 2,482,908 | 1,421,464 | 14,375,128 | 1.366 |
| map-valid-contract-coloring | 31,386,172 | 11,201,327 | 127,967,463 | 16.450 |

The natural induction reuses the existing bounded list and endpoint laws.
The root specialization prepares the geometric obstruction once.

## M6.6.1 decoded graph contraction coloring

Both C checkers accepted [the structural representative law](../../build/proof-dev/m661-verify-structure-face-representatives/report.json)
and [graph coloring](../../build/proof-dev/m661-verify-encoding-contract-graph-coloring/report.json)
in continuation, fresh finitary construction, and saved-result reuse.

| Theorem | Fresh generated calls | Fresh exported steps | Fresh bytes | Fresh prover seconds |
| --- | ---: | ---: | ---: | ---: |
| structure-diagram-face-representatives | 859,299 | 569,552 | 5,699,806 | 0.515 |
| encoding-contract-graph-coloring | 1,292,081 | 797,795 | 8,017,066 | 0.666 |

The actual dual-edge and selected-edge images give the two proof
directions. An unordered-edge equality transports the color test,
even if the chosen source dart differs between directions.

## M6.6.3 boundary observation and M6.7.1 coloring restrictions

Both C checkers accepted all three modes for the following results. Fresh
costs include named preparation.

| Theorem | Generated calls | Exported steps | Bytes | Wall seconds |
| --- | ---: | ---: | ---: | ---: |
| `boundary-agreement-empty` | 259,457 | 26,618 | 248,724 | 0.114 |
| `boundary-agreement-cons` | 310,985 | 212,662 | 2,077,832 | 0.165 |
| `boundary-color-transport` | 332,747 | 79,714 | 752,999 | 0.166 |
| `embedding-occurs-contract-remainder-coloring` | 32,148,257 | 11,644,176 | 133,778,851 | 14.846 |
| `embedding-occurs-contract-source-coloring` | 32,240,227 | 11,682,003 | 134,343,654 | 20.608 |

[Boundary report](../../build/proof-dev/m663-boundary-verify/report.json),
[remainder report](../../build/proof-dev/m671-verify-remainder-coloring/report.json),
[source report](../../build/proof-dev/m671-source-verify/report.json).
The raw map carrier expected by the face-step lemma required a checked
normalization identity. Binder re-evaluation of the boundary-rounding row
used the raw conditional representation of rounding.

## M6.7.2 joint occurrence coloring witness

Both C checkers accepted [the joint witness](../../build/proof-dev/m672-joint-verify/report.json)
in continuation, fresh finitary construction, and saved-result reuse. The fresh
proof generated 34,467,651 calls and exported 12,714,469 steps in 150,992,216
bytes, taking 22.964 seconds. Continuation from the checked seam stages
generated 240,445 calls and exported 143,209 steps in 1,870,873 bytes.
The native semantic input regression also passed both checkers on cf001,
cf004, and cf219, with arbitrary coloring inputs and rejection of a corrupted
prefix. All three boundary schemas now come from ordinary theorem getters.

## M6.6.2 first occurrence ranks and M6.8 decoded code validity

Both C checkers accepted all three modes. Fresh costs include named
preparation.

| Theorem | Generated calls | Exported steps | Bytes | Wall seconds |
| --- | ---: | ---: | ---: | ---: |
| `palette-first-key-facts` | 266,342 | 182,960 | 1,776,526 | 0.165 |
| `palette-first-key-injective` | 296,210 | 202,095 | 1,971,064 | 0.164 |
| `palette-key-rank-order` | 603,673 | 417,905 | 4,161,235 | 0.367 |
| `palette-first-permutation` | 620,907 | 429,712 | 4,284,807 | 0.368 |
| `encoding-occurrence-code-valid` | 1,076,370 | 652,655 | 6,545,688 | 0.565 |

[Key report](../../build/proof-dev/m662-key-verify/report.json),
[rank report](../../build/proof-dev/m662-rank-verify/report.json),
[code report](../../build/proof-dev/m681-code-verify/report.json).

## M6.8 occurrence and M6.9 compiler providers

Both C checkers accepted fresh finitary construction, continuation and
saved-state reuse. Fresh costs include named preparation.

| Theorem | Generated calls | Exported steps | Bytes | Wall seconds |
| --- | ---: | ---: | ---: | ---: |
| `palette-order-coloring-normal` | 682,437 | 464,537 | 4,634,690 | 0.466 |
| `encoding-occurrence-normalize-candidate` | 960,227 | 595,739 | 5,971,994 | 0.618 |
| `encoding-occurrence-transport` | 34,798,585 | 12,914,949 | 154,405,947 | 20.813 |
| `encoding-color-edge-rule` | 1,094,412 | 676,194 | 6,794,329 | 0.567 |
| `palette-interval-split` | 79,725 | 53,363 | 501,567 | 0.064 |
| `palette-interval-rule` | 88,159 | 37,486 | 351,732 | 0.065 |
| `sparse-structure-soundness` | 671,650 | 452,044 | 4,510,453 | 0.415 |

[Normalization](../../build/proof-dev/m682-normalization-verify/report.json),
[occurrence](../../build/proof-dev/m682-occurrence-verify/report.json),
[query laws](../../build/proof-dev/m691-query-verify/report.json),
[sparse adapter](../../build/proof-dev/m692-sparse-verify/report.json).
The [final continuation](../../build/proof-dev/m6-final-continuation/report.json)
reproduced the fresh occurrence challenge and certificate hashes exactly.

### Native exclusion comparison

The four witness-input hashes matched for each before/after pair. All rows
used the shared pruning exporter and both C checkers. Wall time and peak
RSS are for the exporter. The baseline memory cap was 2304 MiB. The new
pruned runs used 4096 MiB because the cf001 exporter reached the old cap.
Final slot extents include reusable and temporary allocations.

| Fixture | Generated calls | Exported steps | Bytes | Wall seconds | Final slots | Peak RSS KiB | Fixed assumptions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [cf001 sparse before](../../build/four-color/m6-cf001-shared-baseline/summary.json) | 9,134,078 | 4,197,109 | 55,760,840 | 5.078 | 1,161,675 | 810,960 | 8 |
| [cf001 sparse after](../../build/four-color/m6-cf001-release/summary.json) | 42,125,161 | 16,030,836 | 214,384,373 | 30.485 | 2,833,945 | 2,702,744 | 0 |
| [cf004 dense and reflected before](../../build/four-color/m6-cf004-reflected-dense-baseline2/summary.json) | 9,713,224 | 4,483,553 | 59,771,543 | 5.364 | 1,172,899 | 872,504 | 7 |
| [cf004 dense and reflected after](../../build/four-color/m6-cf004-reflected-dense-release/summary.json) | 42,300,122 | 16,097,709 | 215,839,590 | 30.762 | 2,835,165 | 2,662,732 | 0 |
| [cf001 and cf004 sparse, shared](../../build/four-color/m6-paired-reuse/summary.json) | 42,443,259 | 16,215,834 | 217,132,495 | 38.098 | 2,848,037 | 2,670,020 | 0 |

In cf001 the boundary library used 86,712 calls and the occurrence library
used 33,445,912. The pending structural getter deltas for the sparse
adapter, edge rule, interval split and prefix rule were 100,096, 34,105,
13,144 and 17,848 calls respectively. Candidate compilation took 65,267
calls, the occurrence application took 164, and the candidate witness
template used 119 preparation and 29 instantiation calls. The concluding
refutation and exclusion cost 177 calls. In reflected cf004 the corresponding
costs were 86,714 and 33,466,878 for the two libraries, 79,844 for the candidate,
165 for occurrence application, 119 and 29 for witness preparation and
instantiation, and 175 for closure. Reflection added 283,487 calls. The two
release runs recorded 2,833,942 and 2,835,162 peak live slots. The baselines
recorded final slot extents.

In the paired run the second graph used zero boundary and occurrence library
calls. The four structural getters took 1, 1, 2 and 1 calls. Its candidate
used 48,435 calls with the same 164-call occurrence application, 29-call
witness instantiation and 174-call closure. Both graphs used the existing
Boolean input, SAT proof and Kempe replay. Peak live slots were 2,848,034.

The full native occurrence proof exposed an allocation indexed by the
entire symbol table. Observer-law storage now allocates pages only when a
law is requested and retains handle identity until the arena closes. The
observer regression checked repeat requests with zero new kernel calls.
Loading the occurrence library also exposed an already named selection
body in the active-count recurrence. An explicit kernel equality aligns
that body with the existing list-filter proof. The
[active-count and positive-count report](../../build/proof-dev/m69-count-selection-verify/report.json)
records independent fresh/continuation/reuse checks.

The [conditional degree-5 run](../../build/four-color/m6-conditional-degree5-results.json)
exercised streamed graph preparation and collection. The binary-mask and
mask-program templates now use the definition's unary representation at the
formal argument, which keeps their exact statements stable across graphs.
Both checkers accepted 58,391,790 raw steps in 800,850,460 streamed bytes.
The streamed pipeline took 30.4 seconds and the exporter peaked at
465,000 KiB. Only the first graph prepared the boundary and occurrence
libraries. The prefix retains 33 fixed assumptions in the downstream
uniform-bound, degree-5 and final-assembly consumers, and degrees 6–11 are
explicit hypotheses. The recorded final assembly assumptions are empty
interval, interval extension, degree coverage, positive-hub elimination,
drawing color transport and Euler positive charge.

Prefix reload replayed the same proof bytes as fresh two-graph streaming.
The prefix loader rejected the altered prefix and the unmatched input list.
The observer cache, native edge query and semantic candidate checks passed.
The structural replay also passed in direct, sparse and indexed modes.
The [external goal counter](../../build/proof-dev/m6-final-continuation/tokens.json)
spans the checked M5 checkpoint through the M6 verification.

## M5/M6 completion audit (2026-11-29)

The review confirmed completion at the handoff's scope: ordinary finitary
minimal-map/patch/exterior mathematics, contract coloring and the native
occurrence-to-candidate theorem, integrated with bounded configuration
exclusions. It did not replay the full 633-configuration catalog or discharge
the later discharging and planar-drawing obligations.

Inspected the unchanged minimal-counterexample predicate and the equivalent
refactoring of configuration exclusion, the exact occurrence theorem and its
provider, the root-bound contraction induction, the joint source/exterior
coloring, and the boundary/query providers. The native occurrence proof uses
semantic lemmas directly. The remaining experimental admission mechanism is
still present for later stages; its presence alone does not mean this
configuration-exclusion path uses it.

Fresh native generation from the finitary prefix, reusing only hash-checked
untrusted computational inputs, reproduced the previous counts exactly:

| Audit fixture | Generated calls | Exported steps | Certificate bytes | Producer seconds | Fixed assumptions |
| --- | ---: | ---: | ---: | ---: | ---: |
| [cf001 sparse](../../build/four-color/m6-audit-cf001/summary.json) | 42,125,161 | 16,030,836 | 214,384,373 | 21.117 | 0 |
| [cf004 dense + reflection](../../build/four-color/m6-audit-cf004/summary.json) | 42,300,122 | 16,097,709 | 215,839,590 | 19.961 | 0 |

Both check-solution and the alternative C checker returned `challenge proven`
in both runs; each checker took about 0.66–0.69 seconds. Producer peak RSS was
2,701,496 and 2,662,976 KiB. No Python checker was used. The native runner removed
temporary dumps/certificates and retained the reports and check logs.

The two DAGs reference 328 distinct named M5/M6 theorems. Before this audit,
317 had a retained checked standalone report, including 295 with a fresh
standalone check. The remaining eleven were checked in
[the helper coverage run](../../build/proof-dev/m56-audit-helper-coverage/report.json)
against the saved occurrence-theorem state: each reused an existing theorem
with 6 generated calls and 4 exported steps (40 bytes). This was a continuation
check with check-solution, not eleven new fresh proofs or eleven additional
alternative-C checks. The fresh native integration checks above exercise the
mathematical dependency chain; this does not claim every library helper was
separately rebuilt fresh during the audit.

Only stale documentation was corrected. No proof, axiom or checker code was
changed. Workspace usage after verification was 3.7 GB.
