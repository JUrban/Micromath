# Four-color continuation

## Current coverage task (2026-11-24)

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
