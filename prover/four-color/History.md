# Earlier four-color continuation records

These records describe earlier milestones. Their “next” actions and admission
counts are historical; consult [Current.md](Current.md) for the active obligation.

## Color codec and direct clause rows (2026-11-23)

Ordinary finitary proofs, with no added admissions: color-cases, color-distinct,
color-codec-0..3, color-edge-clauses, color-contract-clauses. Fresh edge batch:
44,746 generated / 20,862 exported / 199,161 bytes; fresh contraction batch:
44,819 / 20,949 / 199,887. In a continuation after the edge batch, contraction
adds 1,640 / 1,222 / 11,469. Saved theorem reuse is 6 calls / 4 steps.
Verification: `build/proof-dev/color-clauses-verify/report.json`; all 81 finitary
challenges pass the standard and independent checker.

The consumer benchmark uses actual DiagramInput clauses, testing both edge
and contraction rows for every adjacent pair of arbitrary color values. It
does NOT prove that an arbitrary graph is properly colored: each row retains
its equality/inequality premise. Reports live in
`build/four-color/color-clauses-{before,results}.json`.

| Vertices | Rows | Generated | Exported | Bytes | Seconds | Slots |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 36 | 69,167 | 22,290 | 213,014 | .011 | 5,216 |
| 7 | 72 | 70,739 | 22,625 | 216,403 | .012 | 5,850 |
| 32 | 372 | 83,839 | 25,418 | 244,656 | .014 | 11,446 |
| 100 | 1,188 | 119,471 | 33,010 | 341,424 | .020 | 26,619 |

Fixed preparation costs 67,594 generated calls in this test. Instances use
25.7 calls per row; the test's final conjunction adds 18 per row. Extracting
rows after whole-batch specialization instead cost 184,062 generated / 74,938
exported / 749,635 bytes at 100 vertices; that runtime path was replaced.
Both checkers accept every fixture; a wrong clause sign is rejected. Temporary
artifacts are automatically deleted. These are small-library interface costs,
not an updated full-catalog or cf219 measurement.

Workflow: native theorem-shape diagnostics exposed a named/unfolded toColor
alias during library preparation. It is aligned once with kernel equality,
not unfolded for every graph application. Named-lemma failures now identify the
actual lemma and expected/actual body. A challenge-builder compound-literal
lifetime error was fixed before the independent regression. `make
check-four-color-color-clauses` reproduces the consumer benchmark.

## Earlier records

### Semantic edge compiler (2026-11-23)

`make check-four-color-semantic-edges` checks the source-to-SAT edge interface
on cf001, cf004 (both orientations), and cf219. Each result is the actual
decoded graph's graphContractColoring premise implying all edge/contraction
rows. It does not yet include one-hot/palette clauses or boundary descriptor
transport. Three fixed mathematical assumptions: structural soundness,
encoding soundness, and encodingColorEdgeRule. All concrete lookups and queries
are kernel proofs, and the assumption inventory is identical across graphs.

| Case | Edges / clauses | Edge query + transport calls | Clause + test assembly calls | Total generated | Total exported | Bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| cf001 | 21 / 88 | 7,279 | 6,340 | 3,049,189 | 1,374,194 | 13,902,710 |
| cf004 | 25 / 116 | 10,283 | 8,312 | 3,077,914 | 1,402,753 | 14,201,086 |
| cf004 reversed | 25 / 116 | 10,315 | 8,312 | 3,077,946 | 1,402,773 | 14,201,391 |
| cf219 | 49 / 200 | 17,084 | 14,432 | 3,225,129 | 1,879,715 | 19,100,600 |

Totals include fresh structural/library preparation, not only the new consumer.
Color-library preparation adds 36,268 calls in each fixture. cf219 takes about
2.1 seconds and 605,034 slots. Reports: `semantic-edges-results.json` under
`build/four-color`. Large artifacts are removed by the regression harness.

Integration exposed anonymous constructor registrations leaking from the
structural compiler into later mathematical recipes. Scoped vocabulary
registration fixes that without runtime unfolding or altered theorem trust.
The proof-recipe suite (864 checks plus raw replay), mathematical recipe suite
(368 checks), and existing two-fixture structural/coloring assembly all pass.
No fol.c workaround remains; prior unrelated changes in that file are preserved.

New interfaces: `definitions/four-color/covers.{h,cpp}` builds the Catalan
recurrence over chord variables (balanced projections of X), restricted by mask
bits, and a universally closed coverage formula. `prover/four-color/covers.cpp`
proves recurrence expansions and unions of canonical matching sums. The cache
keys use port count and mask family, not graph/direction/palette. Complementary
masks share exact formula nodes. Preserve sorted-prefix cover unions: balancing
those sums was measured and rejected. Temporary algebra is released after rule
preparation; the derived rules remain live. Persistent cross-process generated
lemma lookup is not implemented.

Consumer shape: `Q = good && Q`, `Q = C && P`, with C the closed coverage fact.
Prove C, then derive `P = good && P`. Do not assert `P = good && Q`: coverage is
an assumption, not a consequence of P. The regression checks this distinction.

Reproduce: `make check-four-color-covers`. It covers all port counts through 14,
independent matching enumeration, mask/order/complement sharing, zero-call reuse,
unchanged axioms and missing-mask rejection with both checkers. Count, native,
compatibility, flip-schema, flip, finitary and combined-diagram regressions pass.
Cf219 command: [MatchingCovers.md](MatchingCovers.md). Temporary large outputs
are removed; workspace remains about 2.2 GB.

Earlier stages: [CountScans.md](CountScans.md), [FlipScans.md](FlipScans.md),
[CompatibilityScans.md](CompatibilityScans.md), [NativeScans.md](NativeScans.md).

Previous mathematical milestone: [finitary foundations](Foundations.md), nine
ordinary proofs from finitary axioms. Three new general list-tail laws also
pass fresh/continuation/reuse; the full 44-law list suite passes.

The ongoing mathematical task replaces experimental interfaces using
[AdmissionPlan.md](AdmissionPlan.md). It audits all 70,986 cf219 admissions,
separates definitions, graph instances, finite-object instances and global
theory, and specifies a finitary combinatorial minimal counterexample. The
first gates are semantic definitions and proved scan/cover interfaces; the
eventual consumer is exclusion of a configuration from that counterexample.
Gate A is only partly implemented; the unchecked obligations remain explicit.

Latest milestone: [small-case optimizations](SmallOptimizations.md).
Ten smaller diagrams now total **1,976,461 generated calls; 1,585,579 exported
steps; 22,425,189 bytes**, saving 27.8% of steps and 26.5% of bytes from the prior
batch. Individual exclusions beat broad families on all ten, including their
changed SAT proofs. The driver defaults to individuals for rings <=12, families
above 12; explicit switches remain available. This heuristic is sample-based.

Seed preparation now removes the checked interior predicate once per family,
then closes each seed in three substitutions. A shared cheap left-identity law
makes it worthwhile even on cf001. The previous path remains selectable with
`MICROMATH_DIAGRAM_SEEDS=0`. Cache capacities are chosen after dependency
pruning (`--evaluation-cache auto`): every cache comparison gives byte-identical
proofs/snapshots, with cf001's peak theorem slots down to 13,778. Tuple transport
and eager SAT preparation were tested and rejected as general defaults.

The cf219 control still uses broad families, with **4,040,354 generated calls;
3,419,294 exported steps; 51,526,285 bytes**. Both checkers pass in raw/pruned
mode; the prefix stays at 70,986 experimental admitted equations. This is not
ordinary-theory 4CT. With its saved layout, pruned export takes 3.11 s / 674 MiB;
raw takes 1.41 s / 282 MiB and 59,418,956 bytes. Peak slots: 1,025,669.

Reports: `build/four-color/small-final-batch/summary.json`,
`build/four-color/small-final-cf219/summary.json`,
`build/four-color/small-final-cf219-raw/summary.json`. Intermediate comparisons
and precise commands are in SmallOptimizations.md. Large artifacts removed;
workspace about 2.1 GB. Run `diagram-survey.py --comparison cache --inputs
individuals --output build/four-color/NEW-RUN` for the final smaller-case pair.

For cf219, regenerate the witness as in [DiagramCertificate.md](DiagramCertificate.md)
and use `diagram-replay.py --witness PATH --block-layout 5,3,2,1,1,1,1 --output
build/four-color/NEW-RUN`. Omitting the saved layout adds about 1.45 s of planning.
Use `--fixed-blocks --block-size 5` and `MICROMATH_DIAGRAM_BLOCKS=0` to compare the
pre-block observer. SAT defaults remain lazy filter exchange in this driver.

Checks: complete comparative batch with both checkers, four-color families/
flips/assembly, legacy seed regressions, cf219 raw/pruned, and raw wheel through
automatic defaults. No changes to the shared SAT backend were retained.
Next: follow the admission-removal gates in [AdmissionPlan.md](AdmissionPlan.md).
The full theorem's remaining branches are in [Plan.md](Plan.md). Do not reuse the
old target-DAG estimate, which omitted its negative-root proof.

Previous milestone: [derived block recipes and retained dependencies](BlockRecipes.md).
All 11,794 cf219 targets pass both kernel and independent checkers. Four-label
edge recipes are derived from the existing admitted single-label interfaces;
recipe preparation is included in the measured proof. The best measured
three-pass witness exports **2,388,880 steps / 35,654,163 bytes**, with
**2,682,625 generated calls**. This saves 45% of exported steps and 51% of
construction calls from the previous 4,348,764-step baseline. Generation/export
is 2.16 seconds / 462 MiB RSS; witness search is 39 seconds. One shared-cost
pass is faster (19 seconds search) and exports 2,402,233 steps / 35,857,530 bytes.
Raw streaming of the smallest witness: 2,682,625 steps / 39,662,226 bytes,
0.84 seconds / 151 MiB RSS. Both evaluation caches have 65,536 slots.

Reproduce: `make check-four-color-families check-four-color-flips`, then
`python3 prover/four-color/experiment/optimization-survey.py --modes shared-dag
--encodings edges --block-size 4 --count-cache 65536 --cover-shapes
--output build/four-color/NEW-RUN`. Use `shared-dag-three` for the extra two
optimization passes, or `--raw` for streaming. Reports are linked in BlockRecipes.md;
large generated dumps, proofs and intermediate witnesses are removed after checking.

Outstanding mathematical obligations include the trace/list and generic Kempe
interfaces, separating matching coverage from its good-flip premises. Canonical
cover transport remains open: 20,956 exact schemas reduce to 2,880 matching
coverage shapes, but this is a host-checked count, not another kernel saving.
These remain admitted-interface experiments, not ordinary-theory reducibility.
No new assumptions were needed for the block/DAG/count-cache optimizations.

Previous investigation: [families of Kempe consequences](FamilyBlocks.md).
cf219 seeds compress to 74 mask families covering 15,180 palette classes, but
whole-family Kempe covers save only 2.76% of branches beyond a better singleton
cover selection. Eager compatible-family unions cost 131,671 extra retained
proof nodes and are not recommended. The incidental cover-selection improvement
is substantial: choose flips jointly across available earlier predecessors,
instead of fixing a minimum-depth predecessor per matching first. The unchanged
experimental kernel replay now exports 5,175,918 steps / 79,825,656 bytes
(previously 11,748,706 / 183,925,826); both checkers pass. This still assumes the
generic Kempe interfaces, not ordinary-theory reducibility. New family rules
have host audits, not kernel proofs. No new assumptions were added by this work.
Reproduce: `make check-four-color-families check-four-color-flips`, then
`python3 prover/four-color/experiment/family-survey.py --kernel` (fresh output).
Report: `build/four-color/cf219-family-survey/summary.json`. Next computational
obligation: preserve the stronger cover-selection baseline, investigate concrete
repeated correlations before introducing a more expensive family language.
Mathematically, generic Kempe soundness and seed certification remain outstanding.
Large generated certificates were removed; workspace remains about 2 GB.

Previous milestone: [list-flip kernel experiment](ListFlips.md). All cf219 targets
are derived conditionally on seed goodness, using explicitly admitted generic
transducer/count/sufficient-flip interfaces. Both kernel and independent checker
pass. Raw no-cache: 22,295,076 steps / 336,463,846 bytes. Pruned: 11,748,706 steps /
183,925,826 bytes. A bounded 65,536-entry suffix cache reduces generation to
15,318,790 calls and slightly improves time; 1M entries saves more calls but was
slightly slower. All pruned certificates and challenge snapshots match bytewise.
The admitted prefix contains 142,843 equations, including 48,438 generic cover
schemas; their mathematical proofs are excluded. No computed good-boundary fact
is an axiom. This is not a standard-theory reducibility proof.
Report: `build/four-color/cf219-list-flips-summary.json`; reproduce with
`make check-four-color-flips check-four-color-swap-cost` and `flip-survey.py`
as documented in ListFlips.md. The runner measures and checks both backends,
then removes large artifacts. Current workspace is about 2 GB. A 2 GiB exporter
address-space failure is recorded; pruned runs pass with a 4 GiB cap, peak RSS
about 1.7 GiB. Raw streaming peaks near 319 MiB. Next mathematical obligation:
prove/organize the assumed generic list and cover interfaces; computationally,
remaining repeated flip evaluations and global cross-configuration reuse are
still possible optimization targets, not measured savings.


Latest scheduling change: **one publication at a time**, FIFO within each arity,
with immediate cheaper-work preemption and deduplicated dirty source/arity
queues. See [the comparison](SwapCosts.md#interrupting-a-batch-after-each-derivation).
cf219: all targets resolved; 1,817,801 shared matching cases / 685,826 cover
choices, maximum depth 462. Versus batch priority: cases -3.61%, covers +1.76%;
search about 11 s rather than 59 s. This implements the requested scheduling,
not minimum total shared cover cost. Eight targets still need some 429-case split.
Report: `build/four-color/cf219-single-publication-summary.json`; full table and
cover report: `build/four-color/cf219-segments-single/`. Reproduce with
`--algorithm segments-single` (fresh output required); regression:
`make check-four-color-swap-cost`. The independent vertex oracle checks FIFO
notifications, publication ranks, arities/depths and cover counts. No kernel
Kempe certificate yet. Next useful optimization metric is shared cover work,
not just the maximum arity or host search effort.


Latest experiment: **case-splitting cost**, not just depth. Seed-only
`--algorithm segments` prioritizes smaller Catalan matching splits and measures
acyclic predecessor DAGs. For all cf219 targets, needed matching cases fall from
2,921,037 to 1,885,787 (35.44%); maximum depth rises 36 -> 229. This is a
branching-priority heuristic, not minimum total shared cost; one sample worsens.
See [the comparison](SwapCosts.md#prioritizing-smaller-case-splits),
`build/four-color/cf219-case-split-comparison.json`, and the two linked run tables.
Reproduce with `make check-four-color-swap-cost` and the commands in SwapCosts.md.
Cover measurement now preserves that same DAG: 1,885,787 Catalan cases are
covered by 673,995 recoloring choices (baseline 877,121). See the cover subsection
in SwapCosts.md and `cf219-segments-first/covered.cases.json`.
No kernel Kempe certificate yet. Next: use these per-case witnesses to investigate
sharing/packaging mathematical matching arguments; do not mistake host search
queries or maximum depth for certificate cost. Workspace remains about 2 GB.

Latest extraction: three complete local cf219 matching covers at depths 1, 18,
36, with respectively 5/2/14 matching cases and 3/2/9 shared moves. See
[SwapCosts.md](SwapCosts.md#extracted-local-derivations) and
`build/four-color/cf219-derivation-samples.json`. Reproduce with
`python3 prover/four-color/experiment/sample-derivations.py`.
Every case selects a cheapest predecessor; an independent host audit checks
coverage, recoloring and minimum successor cost. Direct fillings are checked
against the graph. Nonzero predecessors are premises, not recursively expanded;
no kernel Kempe certificate yet. `make check-four-color-swap-cost` also tests
the extracted cover and rejects malformed witnesses.

Latest completed measurement: [SAT target-set coverage](TargetSets.md), separate
from Kempe reasoning. All **633/633** diagrams independently pass: **237,076,782
exported steps / 3,114,725,264 bytes**, 314,155,998 generated calls. The shared
target DAG reduces cf219 from 4.87M exact-clause steps to 535,102. Full campaign
took 300.47 s with two workers; temporary proofs were deleted after checking,
sampled shared scratch peaked at 68 MiB. Reports:
`build/four-color/target-catalog-dag.json` and `target-catalog-summary.json`.
Reproduce with the commands in TargetSets.md; regression is
`make check-four-color-targets`. These prove Boolean contracted-coloring ⇒ target
membership. Graph interpretation, palette symmetry, and Kempe semantics remain
separate library obligations. Next mathematical/computational interface is the
shared cost-layered Kempe derivation, not additional SAT enumeration.

Latest measurement: [seed-only layered cf219 closure](SwapCosts.md), using the user's revised
unit of one arbitrary permitted matching-family recoloring, rather than one
physical component swap. All 11,794 targets are measured: 3,322 cost zero,
634 cost one, maximum 36. A fresh synchronous search over all 199,291 proper
boundary classes starts only from 15,180 direct-extension seeds and computes
each new layer from the previous one. It uses no prior ranks or resolved set.
All 95,520 resolved costs agree with the previous calculation. Search 4.86 s;
total fresh run 5.75 s. Report/table: `build/four-color/cf219-layered-cost/`. Reproduce with
`make check-four-color-swap-cost` and
`python3 prover/four-color/experiment/swap-cost-survey.py --output build/four-color/cf219-cost-repeat`.
The later case-splitting experiment above extracts per-case predecessor DAGs
in memory and records their costs. Kernel Kempe semantics remain unproved;
do not restart the failed independent family-discovery search.

## Earlier fixed-exterior experiment

Explicit exterior-swap arguments, with the interior chosen
freely at the end, are illustrated in [ExteriorArguments.md](ExteriorArguments.md) and its
[three-swap figure](figures/cf219-exterior-argument.svg). The self-contained JSON
beside the figure is the reproducible input/report. `make check-four-color-exterior`
checks the exact distance histogram with independent C++/Python searches,
fixed-argument premise minimization, and rejection of a partial component.

The example fixes one exterior and does
not prove full cf219 reducibility. Its Boolean premise implication independently
passes Micromath: 23,070 generated calls, 14,729 exported steps / 138,715 bytes.
The witness-driven full cf219 searches remain incomplete; auxiliary family
coverage certificates are not full refutations. Whole-graph swap distances and
bulk pruning rounds are not the requested exterior-component swap metric.

## Earlier measurements and superseded next steps

Representative large retained block: [clause 3012](figures/cf219-large-conflict.svg).
It fixes 13 boundary colors; two completions differ only at v12. One has the
cut repair `{v2,v6}`, the other has no original interior extension of its fixed
boundary (exhaustively checked). This isolates why boundary/exterior handling
is essential beyond the simple interior-cut interface. Reproduce with
`python3 prover/four-color/experiment/draw-large-conflict.py`.

Latest milestone: [separator classification and SAT rerun](SeparatorClassification.md).
The cf219 rerun needs **33 explicit separator clauses + 3,151 bulk blocks**,
instead of 3,391 bulk blocks. Boolean replay independently passes with
1,264,806 steps / 17,652,950 bytes; generated calls 1,979,839. Report and typed
witness manifest: `build/four-color/cf219-separators-final/`. The exhaustive
small-graph regression passes (`make check-four-color-separators`).
Next consumer: certify those 33 clauses using shared cut facts for 10 regions.
These witnesses are host-checked; their kernel semantics remain unproved.
The older whole-table prototype below is not the path for these separator cases.

Latest concrete example: [cf219 cut recoloring](figures/cf219-kempe-cut.svg),
reproduced by `experiment/draw-kempe-cut.py`. Region `{v1,v3}`, exceptional edge
`v1-v2`, separator `{v0,v4,v5,v7,v8,v13,v15,v16}`. Swapping 2/3 inside the
region fixes the exceptional edge if v1=v2=2 and the separator avoids 2/3;
the boundary is unchanged. The displayed coloring has a checked contracted
SAT completion and a checked repaired original coloring. This is an
illustration/host check, not yet a kernel Kempe theorem.

The new isolated `experiment/kempe-certificate.c` replays the whole shared
pruning recurrence under assumed generic tree/Kempe laws. It really clamps
input coordinates via paired roundBool values, and produces ordinary balanced
OR clauses in the SAT absorption interface. Five cf001 core blocks pass the
independent checker. **Do not scale this baseline:** the first cf219 streaming
trial was interrupted after round 31/36 and 797,058,286 calls. It certifies far
too much intermediate table computation and has per-operation instantiation
overhead. The full cf219 block batch has NOT been checked by this prototype.
Reports: `build/four-color/kempe-cf001-final2/report.json`; stopped run log:
`build/four-color/kempe-cf219-stream/generation.log`. The streaming supervisor
counts compressed bytes without keeping a large proof on disk. Next focus:
longer, easily justified witness conflicts, starting with the cut example,
instead of minimizing clauses against a globally recomputed survivor table.

Latest design: [KempeCertificates.md](KempeCertificates.md). Certify shared
excluded boundary families with universal matching coverage and earlier-family
targets, then derive the LRAT-needed blocks by inclusion. These interfaces are
proposed, not kernel-proved. Next: extract/audit witnesses for cf219 blocks 7671,
433 and 2988 (direct, Kempe-only, mixed); measure their shared certificate DAG
before implementing full kernel replay. Palette-renaming compression is deferred.

Current work: the full-diagram SAT/theory experiment in [FullDiagram.md](FullDiagram.md).
Latest analysis: [cf219 LRAT dependency core](ConflictDependencies.md).
Only 3,391 of 12,848 blocks occur in the final contradiction's dependency
closure: 7 direct-only, 237 Kempe-only and 3,147 mixed. Widths 4–13; 1,972
patterns up to palette renaming. The reduced CNF/LRAT independently passes
Micromath (1,306,507 exported steps). Source CNF/challenge/proof hashes match
the catalog. Artifacts: `build/four-color/cf219-lrat-core/`; run report:
`build/four-color/cf219-lrat-core.json`. No worker is running. The next theory
certificate interface should target those blocks, with sharing, rather than
automatically proving every emitted block. The blocks currently carry no
single-/multi-flip witnesses; internal chain prerequisites may still extend
beyond the retained output blocks.
Latest completed retry: **all 633/633 checked**, totaling **72,419,292 exported
steps / 905,482,087 bytes** (103,166,100 generated calls). Report/log:
`build/four-color/catalog-600s-2jobs-1536.{json,log}`. All jobs are finished and
temporary files removed. The last two cases, cf219 and cf562, completed in
116.71 / 124.48 s with two workers, a 600-second allowance, 1.5 GiB per job and
shared 1 GiB temporary disk. No arbitrary bulk-operation or round cap remains.
The previous 120-second/four-worker report is retained separately. Host block
minimization/auditing remains the bottleneck: these last two cases spent about
109 / 115 s encoding blocks, versus 1.10 / 0.55 s generating their Boolean
kernel certificates. There were no memory failures at 1.5 GiB; sampled RSS
across that setting peaked at 1,089.79 MiB.
cf613 needed 115 rounds and passed after removing an old 100-round experiment
cap; the descent audit and independent checks remain unchanged.
For any larger per-job memory limit, reduce worker count; do not exceed the
current 6 GiB allowance. No larger memory limit was needed. The 30-second and
1 GiB reports are preserved separately.
This exports boundary blocks and Boolean certificates, not yet kernel
certificates for Kempe chains.
The offline catalog uses lex-only palette symmetry: v0, boundary, remaining
interior vertices. There are no explicit color assignments; all selected edges
equate their endpoints. SAT colors the whole contracted diagram. The older
incremental prototype still fixes its single red edge to color 0.
The target is reducibility with an arbitrary compatible planar exterior, not
merely a single endpoint recoloring. A concrete cf110 coloring already connects
the red endpoints in all three `(0,c)` subgraphs; `component-probe.cpp` reproduces
that diagnostic.

**Earlier 30-second baseline.** See
[Catalog.md](Catalog.md). All 633 cases attempted: 557 normally completed,
76 limited, no failed completed checks. The 557 Boolean certificates total
46,472,811 exported steps / 553,994,156 bytes (66,143,264 generated calls).
All limits occur on ring size 14; cf615 finished checking before a teardown
timeout and is conservatively excluded from those totals. Peak worker-group
RSS was 720.92 MiB; temporary artifacts were removed. The report is
`build/four-color/catalog-lex-onehot.json`.
It uses one-hot colors, minimized blocks, lex-only symmetry and multiple
contractions, with 30 s per case, 1.5 GiB address space per process, 2 GiB group
RSS, and 512 MiB temporary disk. Do not combine it with the older interrupted
explicit-assignment report `catalog-onehot.json`.
The next unresolved interface is a kernel proof of the Kempe/block semantics;
the measured certificates only prove the resulting Boolean refutations.
Host block minimization/auditing, not SAT, is the current scaling bottleneck.
Retries should follow a relevant improvement (`--resume --retry-limited`);
plain resumption retains capped cases instead of spending their budget again.
The lex-only cf110 certificate is 79,801 steps / 762,800 bytes and independently
checks. The underlying Kempe computation remains outside this certificate.

**Latest result: minimized offline cf110 blocks with one-hot colors.** The complete bulk Kempe
recurrence supplies repaired boundary states. `experiment/boundary-blocks.py`
then drops color conditions against the FULL palette-expanded survivor set
(never just contraction survivors). A separate violation-count audit checks
validity, inclusion minimality and target coverage; its explicit-set predecessor
is retained as a regression oracle. This supports multi-switch
repairs without requiring one common switch sequence for all completions.

Historical cf110 measurements before the lex-only change:
58,656 exact blocks become 813 blocks of width 2–7. Minimization costs 0.294 s,
its audit 1.392 s. Direct one-hot vertex colors further reduce the Boolean
certificate from 115,091 steps / 1,106,643 bytes to 79,613 / 761,099, with 92
SAT variables. SAT takes a few milliseconds. Both LRAT and Micromath check.
The bulk recurrence still costs about 2.57 s and is NOT certified by that kernel
proof. The offline driver now defaults to `--colors onehot`; `--colors hybrid`
retains the earlier encoding. The incremental driver is unchanged.
Reports: `build/four-color/{exact-repeat,minimized,onehot}-cf110.json`.
See FullDiagram.md for the semantic boundary and detailed measurements.

Reproduce the latest milestone:
```
make check-four-color-enumerated
python3 prover/four-color/experiment/enumerated-diagram.py --blocks minimized --colors onehot --kernel --output build/four-color/onehot-cf110.json
```

Implemented hybrid:
- `component-theory.h` observes partial assignments with a backtrackable trail.
  It fires only for an endpoint's possible bichromatic component enclosed away
  from both the other endpoint and the boundary. Unknown exterior connectivity
  must never be silently discarded.
- A successful separator triggers vertex-deletion minimization. A complete
  coloring surviving these checks reaches the multi-step matching/family solver.
  Its source restrictions are minimized by whole vertices, only after success.
- Matching/component patterns are cached. Deferred queries retain a blocking
  matching, rechecked against new knowledge before reuse. Optional `--retry-repairs N` restarts target passes using guarded deferrals.
  Default 0 keeps pass-boundary retries: N=128 made cf006's certificate larger.
- `full-check.py` reconstructs theory inputs and validates all separator cuts.
  It independently checks incremental RUP traces of the repair-family proofs.
  The final Boolean LRAT can also be independently replayed in Micromath.

Enumeration now defaults to the measured `tuned` profile (`ilb=2`,
inprocessing off), following the just_count investigation. `--enumeration default|ilb|tuned` provides controlled comparisons. Source search uses small
fixed-color matching SAT queries; successful results alone enter symbolic
source minimization. Coloring solvers materialize certified-family clauses
only when a model requires one. An indexed family lookup preserves the former
earliest-witness choice; cf006 final CNF/challenge/proof hashes match.

Checked commands:
```
make check-four-color-full
python3 prover/four-color/experiment/full-survey.py --configuration cf006 --seconds 20 --kernel
python3 prover/four-color/experiment/full-survey.py --configuration cf110 --seconds 300 --kernel --output build/four-color/indexed-long-cf110.json
```
The runner removes temporary CNFs, traces and certificates, retaining its JSON
report. Current summaries are in `build/four-color`. It also records source
support widths, distinguishing wide Kempe conflicts from exact model blockers.

cf110 60-second comparison before the witness index: default options spend
39.3 s in coloring SAT and derive 5,294 repairs; ILB spends 11.6 s and derives
10,010; tuned spends 2.7 s and derives 10,796. All independently audit, but all
are UNKNOWN. See FullDiagram.md for scope and the older baselines.

Current complete cf006 tuned result: 0.339 s production, 529 repair derivations,
184,958 final exported kernel steps / 1,825,916 bytes. Independent checking
passes. The final standalone Boolean certificate is larger than the older
27,368-step eager-family experiment; faster theory discovery has not established
certificate minimization. Do not sum intermediate RUP additions and kernel steps.

The indexed 300-second cf110 prefix remains UNKNOWN after 3 passes and 79,247
repair derivations (versus 21,565 without the index). Switch processing fell
from 187.4 s to 12.6 s, but rebuilding symbolic family proofs now takes 107.8 s.
All 79,247 results independently audit with 1,613,951 RUP additions; the audit
took 189.9 s. Temporary traces (about 809 MB cumulatively, processed sequentially)
were removed. Report: `build/four-color/indexed-long-cf110.json`.
This is still far worse than the complete offline baseline, despite the local
speedups; do not keep optimizing the same discovery schedule blindly.

The small complete fixtures pass all three enumeration profiles, incremental
RUP auditing, and independent Micromath checking. The graph/Kempe mathematical
interface remains host-checked, not proved from Micromath's axioms.

Next consumer obligation: improve incremental theory discovery to approach the
completed offline cf110 baseline, retaining separate theory and SAT costs.
The remaining cost shifted from coloring SAT to theory work and supporting-family
lookup; the latter now has a bitset index and bounded positive cache. Read the
latest report: UNKNOWN is not a proof even when all intermediate facts audit.

The earlier fixed-boundary 12/14-position experiments remain documented in
[SymbolicSAT.md](SymbolicSAT.md) and [ConflictMinimization.md](ConflictMinimization.md).
The complete set-recurrence baseline is in [Sharing.md](Sharing.md). No kernel,
standard axioms, implementations/ or Mathematics.md changes are authorized.

## Before resuming generated-interface removal


Latest milestone: [first-chord decomposition](MatchingSplit.md).
`matching-first-split`, for X=(n,m), N=toNat(n), j=m(0), proves under matching
and 0 in N that j is in N with natParity(j)=true, and that restricting m to
I=(0,j) and O=N minus ordSucc(j) gives noncrossing matchings on those exact
carriers. Original port labels are retained. The oddness proof uses the
existing finite-insertion parity law, not evaluated cardinal subtraction.

New reusable results: `ordinal-zero-partition` in the set library;
`matching-edge-selection` and `matching-selection-union` in four-color.
The latter needs no matching or subset hypothesis. Existing restriction and
finite-evenness results supply the remaining mathematical work.

Fresh split: **643,521 generated / 438,354 exported / 4,365,572 bytes**,
about 0.294 CPU seconds; 9,630 target calls and 633,881 named preparation.
Continuing from matching-even, the three new matching results together cost
**81,270 generated / 55,079 exported / 710,433 bytes**.
Report: `build/proof-dev/matching-first-split-continuation/report.json`.
Use `proof-dev.py latest four-color-finitary` for the retained checkpoint.

Next consumer: **recursive interval decomposition for Catalan semantics**.
The first-port theorem is for a natural initial segment. I and O are not
initial segments: extend the interface to arbitrary consecutive intervals
while retaining labels, or prove the necessary order-preserving translation.
Do not silently reapply the theorem with an interval as toNat's argument.
Then interpret the finite chord recurrence and its mask restriction, with
matching extensionality identifying the selected chords with the original
matching. See [MatchingSemantics.md](MatchingSemantics.md) for obligations.

Reproduce:
`python3 tools/proof-dev.py four-color-finitary matching-selection-union
 matching-edge-selection matching-first-split --fragment finitary --mode verify --profile`.
`make check-four-color-finitary` passes all 21 statements with both checkers;
union and edge also pass without caches/recipes. The full
`python3 tests/test-set-theory.py` suite passes. Ordinal zero partition has
its own fresh/continuation/reuse report under `build/proof-dev/ordinal-zero-partition`.

View boundaries: align isTransitiveSet with subset(bigunion(N),N) before the
raw transitive-member recipe; align packed projections in complement laws
before conditional rewriting. Existing tools suffice. Workspace about 2.2 GB.
No kernel/axiom/implementations/Mathematics edits. No experimental admission
was removed: **21,713** remain. Older cold recipe-disabled cardinal preparation
issues remain documented in [MatchingEvenness.md](MatchingEvenness.md).

Latest computational result remains [checked finite matching covers](MatchingCovers.md):
6,468 shared covers feed 21,516 rule instances; cf219 passed both checkers with
7,217,763 generated / 5,640,621 exported steps / 82,243,148 bytes and peak
slots 1,493,752. This bulk experiment was not rerun for the ordinary closure
milestone. Reports: `build/four-color/covers-final-cf219/summary.json` and
`build/four-color/covers-control-cf219/summary.json`.

Shared cover interfaces remain in `definitions/four-color/covers.{h,cpp}` and
`prover/four-color/covers.cpp`. Cache keys omit graph, direction, and palette.
Keep sorted-prefix cover unions; balancing them was measured and rejected.
Reproduce cf219 as documented in [MatchingCovers.md](MatchingCovers.md), using
`build/four-color/scans-current/cf219.witness` and layout `5,3,2,1,1,1,1`.

The experiment's conditional rule must remain `Q = good && Q`, with
`Q = coverage && predecessorPremises`; coverage is a hypothesis, not a
consequence of predecessor goodness. The regression checks this distinction.

[Earlier continuation records](History.md) retain the computational history.


## Continuation snapshot before adjacent-summary consolidation (2026-11-22)

## Latest milestone: shared list-map projection interfaces

The group-key and edge-key constructors now specialize the same `listMap`
interface. Six separate assumptions are replaced by two general cons/concat
laws and an ordinary empty-map proof. `listMap` lives in `definitions/lists.c`;
its empty theorem lives in the ordinary list prover. No operation is opaque.
The exact endpoints used by table/query recipes are unchanged.

Indexed structure+encoding: **166 interfaces = 82 ordinary proofs + 12
conditional specializations + 72 admissions**. The two new admissions quantify
over arbitrary list data and an arbitrary element body; they contain no graph,
size, index, or concrete key. Derivation costs are shared once, not per list.

cf219: **771,331 calls / 549,967 steps / 5,556,345 bytes**. Compared with the
previous fold baseline: +1,550 calls / +1,119 steps / +11,282 bytes (~0.20%).
Calls outside schema preparation fell by four; per-query recipes are unchanged.
Latest report: `build/four-color/generic-map-final-cf219/summary.json`;
comparison: the sibling `comparison.json`. Tests and exact contracts are in
[StructuralLaws.md](StructuralLaws.md).

The earlier proposed bulk-readback task remains mathematical work: it already
is a single graph-independent law, and replacing it by an equally difficult
more general admission would not improve the generated interface. Next target:
consolidate sorted-summary join/query specializations across key orders around
one generic comparator/summary interface; keep semantic order hypotheses explicit
rather than assuming arbitrary comparators are strict orders. Then readback and
fold/ordering soundness need mathematical proofs. Do not unfold concrete lists
at their consumers.

## Previous milestone: generic fold specializations and cleanup

Eight bulk-tree constructor admissions now derive from two arbitrary-algebra
fold laws. The indexed structure+encoding inventory is **163 interfaces:
79 ordinary proofs, eight conditional proofs, 76 admissions**. The consumer
shapes and per-lookup recipes are unchanged. Both checkers validate the isolated
eight-law proof using exactly two assumptions, and cf219 using the full inventory.

cf219: **769,781 calls / 548,848 steps / 5,545,063 bytes**, an increase of
3,084 calls / 2,261 steps / 22,862 bytes over the previous foundation baseline.
The increase is shared preparation, not repeated lookup work.
See [StructuralLaws.md](StructuralLaws.md) for contracts and measurements.
Report: `build/four-color/generic-fold-cf219/summary.json`.

Next consumer: bulk readback (lookup in the list interpretation agrees with
its value-tree projection when the index range is valid). Design a generic fold
relation/induction interface before specializing it; preserve native query
endpoints and avoid per-index generated admissions. Nonempty list query laws
and sorted summary joins remain further candidates. Do not conflate this with
proving the generic well-founded fold equations themselves.

Removed about 1.06 GB of obsolete experiment artifacts, retaining reference
inputs and compact measurements. Catalog surveys now discard per-graph details
unless `--keep-details` is requested. Workspace after cleanup: about 1.9 GB.

## Previous milestone: structural admission removal

[StructuralLaws.md](StructuralLaws.md) records the exact proof interfaces,
independent foundation-only check, and preparation accounting. Of the indexed
structure+encoding inventory, **79/161 schemas are now proved and 82 remain
admitted**. This includes all 62 base/successor equations for its 31 finite scans,
list normalization/length, empty lookup/count/intersection, four empty summaries,
and several natural/equality laws. The standalone conjunction passes both
checkers with **zero experimental assumptions**: 410,520 exported steps,
4,097,341 bytes (618,253 generated calls).

cf219 with recorded preparation: 766,697 calls / 546,587 exported steps /
5,522,201 bytes. Preparation owns 612,522 calls; the remaining 154,175 calls
are comparable to the prior 154,755. These are cold individual recordings,
not a new summed catalog cost. Named getters share the proved schemas and their
library prerequisites in a combined session. Remaining semantic interfaces
and the coloring/unavoidability coverage gaps below are unchanged.

Next: nonempty list access/concatenation/count laws, then sorted summary joins
and queries, preserving native theorem endpoints. Do not conflate the four
proved empty cases with sorted-tree soundness. The native evaluator now also
separates closed expressions from evaluated constructor data; ordinary library
preparation exposed that distinction in local-bound replay.

Reports: `build/four-color/proved-laws-final-cf219/summary.json`;
regression: `python3 tests/test-four-color-structural-laws.py`.

## Previous milestone: sorted structural queries

The follow-up [lookup/routing attribution](RoutingCosts.md) breaks down the two
largest operation buckets and explains the 105,486 concrete views (166.64 per
graph, mainly nested row lists). Both traces preserve all 633 proof hashes.

Read [OrderedTrees.md](OrderedTrees.md) for the definitions, native theorem
shapes, strict-order choice, intersection algorithm and measurements. The
original graph lists are preserved. Checked sorted views cover numeric keys,
edge pairs and tagged names; shape-preserving projection maps cover group and
unordered-edge counts. Summaries combine strictness and extrema once per subtree.
Positive containment retains the one-call prepared witness interface.

All **633 structure + encoding certificates passed both checkers**, with
identical input, challenge dump, executable and fixed inventory between modes:

| | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Previous execution path | 111,281,553 | 102,091,233 | 1,039,464,296 |
| Sorted trees | 95,112,570 | 86,441,675 | 880,990,744 |

Savings: **15,649,558 exported steps (15.33%)**, 158,473,552 bytes; no graph
regressed. Generation CPU 159.90 -> 146.04 seconds; maximum slots 222,252 ->
186,626; peak child RSS 71,020 -> 62,340 KiB. Timings were not isolated.
These are separate per-graph recordings, including repeated preparation,
excluding coloring and presentation unavoidability. Indexed structure /
structure+encoding use **129 / 161 fixed schemas**, still admitted globally.
No per-instance admissions, ordinary axiom changes or universes were added.

Reports: `build/four-color/full-ordered{,-baseline}/summary.json` and
`build/four-color/ordered-comparison.json`. Dumps/proofs were deleted after
checking. cf219: 154,755 generated / 140,955 exported / 1,436,834 bytes.
Raw diagnostics, direct/indexed corruption and alternate-layout regressions,
and native/legacy consumer suites passed. The final reporting-only rebuild
preserved cf219's challenge/proof hashes and all kernel costs.

## Remaining cost and next consumer obligations

Outermost queries now cost **30.99M generated calls** including descendants and
lazy preparation, without overlap (previously 47.08M):

- ordinary count-one: 6.82M; unordered edges: 2.76M; group count-one: 0.20M;
- other zero counts and absence: 3.47M;
- zero intersections: 10.03M; nonzero intersections: 7.68M;
- other positive containment: 0.028M.

Zero intersections increased from 8.89M because the first such query can own
reindexing and summary preparation subsequently reused by other queries.
Combined intersection costs fell from 23.08M to 17.71M. Query spans are not
exported dependency costs; do not add them to exclusive operation buckets.

All-context checked sorted-view preparation costs 7.27M calls across 15,170
views (included above where first requested). Major exclusive buckets are table
lookup 13.62M, X/Y routing 12.98M, scalar less 5.68M, length 5.50M, and orbit
rows 5.37M. This is now substantially preparation and argument routing, rather
than repeated full scans for uniqueness. Future candidates: consume ordered
views directly where a producer can supply them, or share shape/scalar recipes
across graph recordings. Do not remove permutation/summary checks merely because
the host sorted the data. A shared proof store remains relevant to repeated
source checks in unavoidability; U5 coverage is still outstanding below.

## Full terminal workload and remaining mathematical consumer

The previous complete hubcap survey used the frozen shared-application/list-
recipe backend (196 schemas). Its 297 separate recordings total 3.230 billion
steps / 50.343 GB. This is an overlapping collection, not a deduplicated final
proof, and does not measure the new range backend. All large files were removed.
Line 32 on the later pair backend took 3,757,890 steps / 58,212,517 bytes; this is
only a local comparison. Do not extrapolate either measurement to new backends.

That workload repeats 7,852 source checks, totaling 1.097 billion structural
calls in the frozen measurements. A shared source-proof store and direct
row-relation interfaces remain possible improvements. Preserve source exclusion,
root forcing and base hypotheses; names and host assertions are not evidence.

For coverage, U5 still needs the complete scoped presentation, complementary
splits and Similar dependencies. U6 handles other/high degrees and global charge.
The parser's 5,299 commands (2,649 splits, 1,989 hubcaps, 480 Reducible, 181 Similar)
do not establish the composed presentation theorem.

## Reproduce and inspect

```sh
make -j2 build/four-color/structure-certificate
UM4CT_PROFILE_DIRECT=1 python3 prover/four-color/experiment/structure-survey.py \
  --output build/four-color/NEW-STRUCTURES
UM4CT_SCAN_ORDERED=1 UM4CT_PROFILE_DIRECT=1 \
  python3 prover/four-color/experiment/structure-survey.py \
  --output build/four-color/NEW-BASELINE
```

Survey scripts delete dumps/proofs immediately after both checks. Keep at most
two large jobs and the workspace below 5 GB. Do not overwrite a survey binary
while it is running. No current mathematical theorem is claimed from these
experimental admissions.

[Native consumers](NativeConsumers.md), [list recipes](ListRecipes.md),
[indexed orbits](OrbitCertificates.md), [guarded bounds](GuardedBounds.md),
[typed refinements](TypedRefinements.md), [scoped presentations](ScopedPresentations.md),
[U1–U6 obligations](UnavoidabilityCertificates.md),
[structural/coloring assembly](StructuralAssembly.md).


## Adjacent-summary milestone before query consolidation (2026-11-22)

## Current milestone: shared adjacent-summary fold

The natural-, edge- and name-key summaries specialize one defined fold with
arbitrary leaf/comparison bodies. Six singleton/concat admissions are replaced
by two general constructor laws. Empty-fold and join associativity are ordinary
proofs; associativity uses direct Boolean algebra, with **no order hypothesis**.
Strict-order properties are still needed for query soundness and are not assumed
for arbitrary comparators. Native per-query theorem shapes are unchanged.

The indexed structure+encoding inventory is **169 equations: 83 ordinary
proofs, 18 conditional specializations, 68 admissions**. The isolated foundation
suite additionally proves join associativity (84 equations); graph replay does
not prepare that unused lemma while the general concat law is still admitted.

Latest cf219: **774,301 generated / 552,159 exported / 5,578,648 bytes**.
Against the previous shared-map baseline: +2,970 calls / +2,192 steps /
+22,303 bytes (~0.4%). Preparation owns 620,152 calls; outside preparation is
154,149 (16 fewer). This is a single cold graph, not a new catalog total.

Reports: `build/four-color/generic-summary-final-cf219/{summary,comparison}.json`.
Both checkers and all targeted structural/native/assembly regressions passed.
Contracts, isolated suites and regression scope: [StructuralLaws.md](StructuralLaws.md).
Definitions: `definitions/four-color/ordered-trees.c`; specialization compiler:
`prover/four-color/summary-laws.c`. Completed measurements and previous cost
breakdowns are in [History.md](History.md), [OrderedTrees.md](OrderedTrees.md)
and [RoutingCosts.md](RoutingCosts.md).

## Exact next obligations

- Factor the count/disjointness query interfaces across key orders. First define
  their shared semantic contract: transitivity/irreflexivity on valid keys,
  and the relationship between successful leaf summaries and original values.
  Do not infer these from a comparator's name or from adjacent tests alone.
  Reuse the summary fold; preserve the direct native application endpoints.
- The two generic summary constructor equations need proofs by finite-list
  recursion; join associativity is already available without assumptions.
- Bulk readback is already one graph-independent theorem; replacing it by an
  equally hard admission does not improve the compiler. Its indexed-fold
  induction proof remains mathematical work.



## 2026-11-22 — summary-model certificates derived

Split endpoint faithfulness from strict ordering. Two ordinary leaf proofs
(normalized naturals and shared identity leaves) and three small model-assembly
proofs replace the full model certificates. The three remaining premises assert
only strict ordering; admission count remains 63. Indexed inventory is now
181 = 85 ordinary + 33 conditional + 63 admitted.

cf219: 778,718 generated / 554,197 exported / 5,599,729 bytes; +1,260 exported
steps and +12,818 bytes over the previous query baseline. All extra generation
is shared preparation; native query adapter and graph processing costs are
unchanged. Both checkers and targeted structural/native/assembly regressions
passed. See [StructuralLaws.md](StructuralLaws.md#proved-model-leaves-and-explicit-order-premises-2026-11-22)
and `build/four-color/model-validity-final-cf219/` for contracts, measurements,
and compact validation logs. Large trial artifacts were removed.


## 2026-11-22 — natural and edge orders proved

Removed two order admissions using membership irreflexivity, transitivity of
natural ordinals, and a four-case lexicographic proof. Named raw natural-order
rules are shared with edge ordering; this saved 2,265 exported steps versus
reproving their witness instances. All comparisons stay folded during equality
transport. Current indexed inventory: 181 = 89 ordinary + 31 conditional + 61
admitted; name ordering is still an assumption.

cf219: 786,992 generated / 560,408 exported / 5,662,428 bytes (+6,211 steps and
+62,699 bytes over the previous model-validity milestone). The increase is
shared mathematical preparation; outside preparation is two calls lower.
The 90-equation foundation certificate has no experimental assumptions and
passes both checkers. Isolated adapters and structural/native/assembly
regressions also passed. See [StructuralLaws.md](StructuralLaws.md#natural-and-edge-order-certificates-2026-11-22)
and `build/four-color/strict-orders-final-cf219/` for contracts and reports.
Workspace remains 2.2 GB; intermediate binary artifacts were deleted.


## 2026-11-22 — name ordering reduced to bit-list transitivity

Proved bit-list irreflexivity by diagonal-scan induction, and name irreflexivity
using disjoint 0/1 tags. The complete name-order certificate now follows from
one bit-list transitivity premise by two checked lexicographic compositions.
Rounding is propagated through proved Boolean formulas; recursive comparator
roundedness is not silently assumed. The remaining transitivity proof is open.

Current indexed inventory: 184 = 91 ordinary + 32 conditional + 61 admitted.
The admission count is unchanged: the larger name-order assumption was replaced
by bit transitivity. cf219: 798,372 generated / 568,586 exported / 5,745,562 bytes
(+8,178 exported steps and +83,134 bytes over the previous order milestone).
The 92-equation ordinary suite and 22-equation conditional query suite pass both
checkers, as do targeted structural/native/assembly regressions. See
[StructuralLaws.md](StructuralLaws.md#diagonal-bit-scan-and-composed-name-order-2026-11-22)
and `build/four-color/name-order-shared-cf219/`. Trial dumps were removed;
workspace remains about 2.2 GB.


## 2026-11-22 — four boundary/constructor admissions removed

Proved list-head lookup, the two empty-word bit comparisons, and the generic
singleton summary using ordinary finitary list/ordinal/recursion laws.
The three singleton model adapters become unconditional. Indexed inventory:
184 = 98 ordinary + 29 conditional + 57 admitted. Bit-list transitivity remains
open; no replacement assumption was introduced.

cf219: 852,115 generated / 592,151 exported / 5,984,672 bytes; +23,565 steps /
+239,110 bytes over the prior name-order milestone. Added work belongs to shared
preparation; graph processing has two fewer calls. The 99-equation ordinary
suite and the summary suite with only concatenation admitted pass both checkers.
See [StructuralLaws.md](StructuralLaws.md#empty-comparisons-and-singleton-summaries-2026-11-22)
and `build/four-color/boundary-laws-cf219/` for costs, tests and preparation-order
alias handling. No full 633-graph campaign was repeated.


## 2026-11-22 — list-map constructors fully proved

Replaced both map constructor admissions with ordinary list-library proofs.
New reusable validity/length/value/singleton theorems support concatenation by
function extensionality; cons then takes 123 exported continuation steps.
All six group/edge key-map adapters are unconditional. Indexed inventory:
184 = 104 ordinary + 25 conditional + 55 admitted.

cf219: 895,281 generated / 632,435 exported / 6,392,595 bytes. The increase
(+40,284 steps / +407,923 bytes) is shared background; outside preparation is
one call lower. The 105-equation foundation suite and nine-equation map suite
have zero experimental assumptions and pass both checkers. New list challenges
pass fresh/continuation/reuse tests. See
[StructuralLaws.md](StructuralLaws.md#list-map-laws-from-the-ordinary-function-interface-2026-11-22)
and `build/four-color/map-laws-checked-cf219/`. No full catalog rerun.


## 2026-11-22 — scalar successor/base admissions removed

Ten Boolean/equality/order/recursion equations now use ordinary finitary
proofs. The scalar provider keeps the numerical replay shapes unchanged and
shares zero-in-successor with head lookup. Indexed inventory:
184 = 114 ordinary + 25 conditional + 45 admitted.

cf219: 918,847 generated / 640,429 exported / 6,477,271 bytes. Removing the ten
assumptions adds only 7,994 exported steps / 84,676 bytes (1.32%) of shared
preparation; outside preparation is two calls lower. Both checkers accept the
115-equation ordinary suite and cf219. See
[StructuralLaws.md](StructuralLaws.md#scalar-successor-interface-2026-11-22)
and `build/four-color/scalar-laws-cf219/`. No full catalog rerun.


## 2026-11-22 — structural arithmetic bridge

Removed concatenation-length and subtraction-from-zero admissions. The first
uses a named induction relating structural addition to ordinary integer addition;
the second uses the zero fixed point of bigunion. Exact numerical replay shapes
are unchanged. Indexed inventory: 184 = 116 ordinary + 25 conditional + 43 admitted.

cf219: 925,131 generated / 643,329 exported / 6,505,970 bytes, adding 2,900 steps
and 28,699 bytes (0.44%) of shared preparation over the scalar baseline. Outside
preparation is one call lower. Both checkers pass cf219, the 117-equation ordinary
suite and isolated adapter suites. See [StructuralLaws.md](StructuralLaws.md#arithmetic-bridge-and-zero-fixed-point-2026-11-22)
and `build/four-color/arithmetic-laws-final-cf219/`. No full catalog rerun.


## 2026-11-22 — successor subtraction and tail access

Removed `subtract-successors` by natural induction and `at-tail` using a new
ordinary list-value theorem with explicit domain guard. Structural access still
returns zero outside the domain; the numerical replay equations are unchanged.
Indexed inventory: 184 = 118 ordinary + 25 conditional + 41 admitted.

cf219: 929,775 generated / 644,106 exported / 6,513,817 bytes. The change adds
777 exported steps / 7,847 bytes (0.12%) of shared preparation. The 119-equation
ordinary conjunction and cf219 pass both checkers. The new list theorem has
956 target calls and passes fresh/continuation/reuse checks. See
[StructuralLaws.md](StructuralLaws.md#successor-cancellation-and-total-tail-access-2026-11-22)
and `build/four-color/index-laws-cf219/`. No full catalog rerun.


## 2026-11-22 — right-offset concatenation access

Removed `at-concat-right` using a reusable natural-prefix membership theorem.
The full bound equivalence preserves zero outside the domain. The proof shares
the existing addition bridge and concat-right value law; no signed-order theory
is imported. Indexed inventory: 184 = 119 ordinary + 25 conditional + 40 admitted.

cf219: 935,234 generated / 647,780 exported / 6,551,330 bytes, adding 3,674 steps /
37,513 bytes (0.58%) of shared preparation. The 120-equation ordinary conjunction
and cf219 pass both checkers. The new arithmetic theorem passes fresh,
continuation and reuse checks, including a saved-theory refolding fix. All 129
arithmetic challenges and the broad structural regressions pass. See [StructuralLaws.md](StructuralLaws.md#right-offset-lookup-and-natural-translation-2026-11-22)
and `build/four-color/concat-right-final-cf219/`. No full catalog rerun.

## 2026-11-22 — total concatenation access

Removed `at-concat`, including out-of-range access. A reusable bounded natural
remainder theorem and a named structural subtraction-cancellation proof connect
it to total right-offset lookup. No signed subtraction bridge was needed.
Indexed inventory: 184 = 120 ordinary + 25 conditional + 39 admitted.

cf219: 952,134 generated / 661,576 exported / 6,691,061 bytes. Added shared
preparation: 13,796 exported steps / 139,731 bytes (2.13%); per-graph evaluation
and encoding are unchanged. Both checkers pass the 121-equation ordinary
conjunction and cf219; all 130 arithmetic challenges, saved-state continuation,
and broad structural regressions pass. Explicit sum-view conversions resolve
older saved arithmetic formulas without unfolding whole expressions. See
[StructuralLaws.md](StructuralLaws.md#total-concatenation-lookup-2026-11-22)
and `build/four-color/concat-total-cf219/`. No catalog rerun.

## 2026-11-22 — cons equality and empty-right intersection

Removed two fixed admissions. `list-cons-equality` reuses head/tail laws and
compares normalized tails. A named prefix induction proves intersection with
an empty right list is zero. Indexed inventory: 184 = 122 ordinary + 25
conditional + 37 admitted. Bit-list transitivity is still open.

cf219: 960,236 generated / 661,576 exported / 6,691,061 bytes. Both new laws are
unused by that pruned certificate, so export is unchanged; eager preparation
adds 8,102 calls. The 123-equation foundation conjunction checks both laws with
no experimental admissions. Both checkers pass. All 54 list challenges pass
fresh/continuation/reuse; saved prerequisites and broad structural regressions
also pass. See
[StructuralLaws.md](StructuralLaws.md#cons-equality-and-empty-intersection-2026-11-22)
and `build/four-color/cons-empty-inter-cf219/`. No full catalog rerun.

## 2026-11-22 — cons counting and head membership

Removed `list-count-cons` by natural-prefix induction and commutation of two
conditional increments. Derived `list-present-head` from it in 165 preparation
calls. Both statements remain total. Indexed inventory: 184 = 124 ordinary +
25 conditional + 35 admitted.

cf219: 970,288 generated / 667,627 exported / 6,752,026 bytes, adding 6,051
exported steps / 60,965 bytes of shared preparation (0.91%). The 125-equation
foundation conjunction and cf219 pass both checkers; isolated adapter suites
also pass. See [StructuralLaws.md](StructuralLaws.md#cons-counting-and-head-membership-2026-11-22)
and `build/four-color/count-head-cf219/`. No full catalog rerun.

Broad direct/indexed structure, encoding, native-consumer, scoped-presentation,
typed-split and structural/coloring assembly regressions also pass with both
checkers and negative cases. The final C entry-point rename preserves cf219
challenge and proof hashes. Workspace: 2.2 GB.

## 2026-11-22 — concatenation counting and absence

Removed three admissions using bounded prefix comparison, suffix induction,
and a cached zero-sum test. The reverse absence equation reuses its forward
proof in nine calls. Indexed inventory: 184 = 127 ordinary + 25 conditional +
32 admitted. No ordinary axioms or definitions changed.

cf219: 1,013,579 generated / 687,487 exported / 6,952,265 bytes. Shared preparation
adds 19,860 exported steps / 200,239 bytes (2.97%); concrete evaluation and
encoding calls are unchanged. Both checkers pass cf219 and the admission-free
128-equation foundation; the four isolated adapter suites also pass. See
[StructuralLaws.md](StructuralLaws.md#concatenation-counting-and-absence-2026-11-22)
and `build/four-color/concat-count-cf219/`. No full catalog rerun.

Broad direct/indexed structural and encoding regressions, native consumers,
scoped presentation, typed splits and structural/coloring assembly also pass
with both checkers, including malformed witnesses and corrupt certificates.
Final source cleanup preserves the cf219 challenge/proof hashes and all counts.
Compact logs and `final-check.json` are in the milestone report directory.

## 2026-11-22 — indexed occurrence

Removed `list-present-at` by a shared zero-prefix induction. Successor counts
exclude both previous indices and the new index; no count-naturalness proof,
case split, or integer inequality is needed. Closing the interface directly
with a Boolean meet avoids two redundant contraposition conversions.

cf219: 1,019,737 generated / 690,858 exported / 6,986,410 bytes. Added shared
preparation: 3,371 exported steps / 34,145 bytes (0.49%); concrete evaluation and
encoding calls are unchanged. Both checkers pass cf219, the admission-free
129-law foundation, and the four isolated adapter suites. Indexed inventory:
184 = 128 ordinary + 25 conditional + 31 admitted. See
[StructuralLaws.md](StructuralLaws.md#indexed-occurrence-2026-11-22)
and `build/four-color/occurrence-cf219/`. No full catalog rerun.

Broad direct/indexed structure and encoding, native consumers, scoped
presentation, typed splits, and structural/coloring assembly all pass with both
checkers, including malformed-input and corrupted-certificate rejection.
Compact regression logs are stored with the milestone report. Workspace: 2.2 GB.

## 2026-11-22 — numeric range singleton

Removed `numeric-range-singleton` by sharing the adjacent-summary singleton
recursion reduction, with separate leaf finishing. A named one-minus-one proof
avoids 261 repeated generated calls. Numeric range concatenation remains open;
its join requires a different associativity argument.

cf219: 1,020,032 generated / 690,858 exported / 6,986,410 bytes. Export is unchanged
because cf219 does not use this law. The 130-equation foundation does, adding
114 steps / 1,173 bytes. Both checkers pass foundation, isolated adapters,
direct/indexed structure+encoding and structural/coloring assembly, including
negative cases. Inventory: 184 = 129 ordinary + 25 conditional + 30 admitted.
See [StructuralLaws.md](StructuralLaws.md#numeric-range-singleton-2026-11-22) and
`build/four-color/range-singleton-cf219/`. No full catalog rerun.

## 2026-11-22 — numeric range join algebra

Three admission-free foundation equations establish leaf/join normalization
and join associativity with natural extrema. They supply the algebra for the
pending numeric-range concatenation proof; the indexed admission count remains
30. Integer endpoint-selection recipes reuse min/max lattice laws and existing
natural order, rather than duplicating comparison mathematics.

Foundation: 895,708 calls / 574,096 steps / 5,757,423 bytes (+19,766 steps).
cf219: unchanged 1,020,032 calls / 690,858 steps / 6,986,410 bytes. Both checkers
cover the new equations explicitly and raw lookup diagnostics cover intermediate
facts unused by graph conclusions. No full633 rerun. See
[StructuralLaws.md](StructuralLaws.md#numeric-range-algebra-2026-11-22).

## 2026-11-22 — intersection self and singleton laws

Three more structural admissions removed: self-intersection and both singleton
orientations. Self-intersection uses bounded induction and the existing
occurrence law. Singleton-right uses equality of recursion bodies, avoiding
induction entirely. No changes to definitions, axioms or concrete evaluator.

cf219: 1,026,619 calls / 691,606 steps / 6,994,045 bytes (+748 steps / 7,635 bytes).
Foundation: 136 equations, 902,518 calls / 577,305 steps / 5,789,801 bytes, with
no experimental assumptions. Indexed inventory: 184 = 132 ordinary + 25
conditional + 27 admitted. The additional work is shared preparation;
concrete evaluation is unchanged. Both checkers and the broader structural,
lookup and assembly regressions pass. No full633 rerun. Range/summary concat
remains open; factor the count proof before proving intersection cons/concat.
See [StructuralLaws.md](StructuralLaws.md#intersection-constructors-2026-11-22).


## 2026-11-22 — shared count/intersection constructors

Removed intersection cons and concatenation admissions by parameterizing the
existing count proof's row observation and sharing natural-addition recipes.
Inventory: 184 = 134 ordinary + 25 conditional + 25 admitted. Foundation:
941,042 calls / 595,037 steps / 5,969,032 bytes, zero admissions.
cf219: 1,064,983 calls / 704,471 steps / 7,123,916 bytes; +12,865 steps compared
with the previous milestone, entirely preparation. Concrete evaluation and
encoding are unchanged. Arithmetic sharing saved 801 steps against the first
implementation. Both checkers, specialization, lookup, six-shape structural/
encoding and two assembly fixture suites passed. No full633 rerun.
See [StructuralLaws.md](StructuralLaws.md#shared-count-and-intersection-constructors-2026-11-22).


## 2026-11-22 — projected group and unordered-edge counting

Removed two active projected-count admissions using list-map index/length
laws and bounded counting induction. A cached three-case edge step handles
loops and disjoint orientations; the unselected orientation stays symbolic.
Inventory: 184 = 136 ordinary + 25 conditional + 23 admitted.
Foundation: 973,317 calls / 615,695 steps / 6,177,362 bytes, zero admissions.
cf219: 1,097,114 calls / 725,661 steps / 7,337,399 bytes; +21,190 steps and
213,483 bytes, entirely preparation. Concrete evaluation/encoding unchanged.
Both checkers and the structural, encoding, lookup, specialization and assembly
regressions pass. No full633 rerun. Range/summary concatenation remains open.
See [StructuralLaws.md](StructuralLaws.md#projected-counts-2026-11-22).


## 2026-11-22 — concatenation equality at an equal split

Added/proved the reusable finitary list-concat-equality theorem and removed
encoding-eq-concat. Function extensionality, existing index laws and addition
cancellation avoid a new scan/induction. Inventory: 184 = 137 ordinary + 25
conditional + 22 admitted. Foundation: 982,773 calls / 622,844 steps / 6,250,238
bytes (+7,149 steps). cf219: 1,107,188 calls / 725,661 steps / 7,337,399 bytes;
exported size unchanged because its final proof does not use the shortcut.
Forced raw-replay fixtures cover equal differently shaped blocks, unequal
blocks, empty ends and unequal split fallback. Both checkers, broader structural/
encoding/assembly regressions and list fresh/continuation/reuse checks pass.
No full633 rerun. See [StructuralLaws.md](StructuralLaws.md#aligned-concatenation-equality-2026-11-22).


## 2026-11-22 — general list equality from conjunction scanning

Removed encoding-list-equality using one prefix induction and ordinary list/
function extensionality. Shared exact bounded-quantifier equations, a public
list extensionality callback, and the bounded structural lookup adapter keep
this independent of concrete list lengths. Inventory: 184 = 138 ordinary + 25
conditional + 21 admitted. Foundation: 1,005,460 calls / 638,807 steps /
6,411,882 bytes (+15,963 steps). cf219: 1,129,851 calls / 725,661 steps /
7,337,404 bytes: unchanged steps because it does not retain this fallback.
Raw fixtures explicitly exercise the equation, including empty lists, unequal
lengths/entries and different constructions of equal lists. Both checkers and
structural/encoding/assembly/negative regressions pass. No full633 rerun.
See [StructuralLaws.md](StructuralLaws.md#list-equality-scan-meaning-2026-11-22).

## 2026-11-22 — right-intersection reindexing from preserved counts

Removed sorted-view-inter-right as an independent admission by one shared
prefix induction using sorted-view-count. Count preservation remains explicitly
admitted; inventory is 184 = 138 ordinary + 26 conditional + 20 admitted.
cf219: 1,137,149 calls / 730,493 steps / 7,386,355 bytes, adding 4,832 exported
steps and 48,951 bytes of fixed preparation. Concrete encoding is unchanged.
The 142-equation ordinary foundation retains identical costs. An isolated new
suite derives the rule with only count preservation admitted, from a fresh
finitary setup; both checkers pass. Raw sorted-view lookups and six-shape
structural/encoding, assembly and negative tests also pass. No full633 rerun.
See [StructuralLaws.md](StructuralLaws.md#right-intersection-reindexing-2026-11-22).

## 2026-11-22: indexed sorted-count specialization

Removed `numeric-sorted-count-at` as an independent admission by composing
ordinary indexed presence and nonempty length with existing summary uniqueness
and characterization. Inventory: 138 ordinary + 27 conditional + 19 admitted.
cf219: 1,139,410 generated / 730,493 exported / 7,386,355 bytes; +2,261 generated,
unchanged exported steps/bytes because cf219 does not consume this shortcut.
The isolated query suite and raw numeric lookup diagnostics verify the new
proof independently. See [the detailed record](StructuralLaws.md#indexed-uniqueness-from-summary-uniqueness-2026-11-22).

## 2026-11-22: shared recurrence splitting for structural fold proofs

Proved ordinary `nat-recursion-split` with arbitrary seed/step, normalized
prefix/suffix indices and correct context rebasing. This is the common algebraic
dependency of the two seeded list-fold concatenation interfaces, not another
experimental assumption. Their consumer proofs remain pending; inventory stays
138 ordinary + 27 conditional + 19 admitted.

Initial version: 250,680 generated / 174,470 exported / 1,689,983 bytes. Replacing
the unnecessary natural translated-interval theorem by natural addition closure
reduced this to 236,210 / 164,681 / 1,591,104. The target itself costs 16,732 calls;
219,468 are named prerequisites. Fresh, continuation and reuse all checked.

Workflow: the existing folded addition-translation adapter was required to
avoid an exposed definition in an arithmetic endpoint. Small context-composition
alignment suffices for the transported step; the recursor stays folded. No
search-budget increase or unrestricted normalization was needed. The managed
proof-dev runner bounded failed artifacts and verified saved-result reuse.
See StructuralCompletion.md and `build/proof-dev/recursion-split-verify3/report.json`.

## 2026-11-22: bounded recurrence agreement and concrete prefix consumers

Proved `nat-recursion-congruence` from ordinary finitary axioms; the step
agreement is required only below the requested count. Used it for the two
count/intersection concatenation prefix proofs in count-laws.c, replacing
separate inductions. This is preparation for the summary concatenation proofs;
no structural admission was removed (19 remain).

cf219 now costs 1,155,993 generated / 741,823 exported / 7,501,234 bytes,
+16,583 / +11,330 / +114,879 against count-at. Fixed preparation 1,001,909;
outside 154,084; slots 295,745; generation 0.915 s. This fixed cost buys the
shared bounded recurrence interface, not a runtime saving. Foundation costs
are 1,021,999 / 650,067 / 6,526,096, with all 142 equations admission-free.

Fresh/continuation/reuse proof-dev checks pass; all 132 arithmetic challenge
proofs replay. Isolated structural library suites and raw indexed diagnostics
pass both checkers. Reports: `build/proof-dev/recursion-congruence-verify/`,
`build/four-color/recursion-prefix-cf219/`, `build/four-color/recursion-prefix-tests/`.
The agreement interface worked on the concrete structural consumers without
extra context conversion helpers or relaxed bounds. The next missing premise
is explicitly recorded in StructuralCompletion.md.

The broader structural/encoding and assembly suites also completed successfully:
six shapes in direct and indexed modes, two integrated fixtures, both checkers,
and their malformed-witness/corrupted-proof regressions. Workspace remains 2.2 GB.

## 2026-11-22: adjacent-summary concatenation admission removed

The concrete seeded prefix, algebraic suffix induction and both empty cases
now prove summary-fold-concat. All three key-order specializations are ordinary
proofs as a result. Inventory: 184 = 142 ordinary + 24 conditional + 18 admitted.
The new list helper proves normalized emptiness from length zero by existing
function extensionality. No axioms or definitions were changed.

cf219 from the same options: 1,251,889 calls / 793,786 steps / 8,025,857 bytes;
1,097,809 preparation / 154,080 outside; 309,228 slots, 1.000 s generation,
155,452 KiB peak RSS. Against recursion-prefix-cf219: +95,896 calls / +51,963
steps / +524,623 bytes, all attributable to the new fixed proof preparation
apart from four fewer outside calls. No catalog-wide cost is inferred here.

The isolated foundation has 146 ordinary equations; the summary suite has 15
and zero assumptions. Named prefix/suffix reuse reduced generation by 52,762
calls without changing its 526,827 steps / 5,270,655 bytes. All isolated suites,
raw lookups, six-shape direct/indexed structural+encoding tests and two assembly
fixtures pass both checkers, including malformed witnesses/certificates.
Reports: build/four-color/summary-concat-cf219/summary.json and
build/four-color/summary-prefix-trial/{tests,lookups,integration}.log.

Workflow: bounded term-mismatch diagnostics identified the remaining context
view errors; retaining the comparator/leaf binder while rebasing the model was
essential. The exposed prefix/suffix equations let us check those interfaces
before full assembly. ptrace is unavailable here, so short local stage markers
were used while debugging and removed afterward. Trial certificates are pruned;
workspace remains around 2.2 GB. Numeric-range concatenation remains the next
consumer, with its normalized-extrema invariant still required.

The full 55-challenge list regression also passes fresh/continuation/reuse
verification from finitary axioms; log: summary-prefix-trial/lists.log.

## 2026-11-22: numeric-range concatenation admission removed

Both seeded folds now use the same C proof engine. The extra numeric proof is
normalization of every natural-length raw prefix; its validity flag is not
assumed. That invariant justifies the three normalized inputs to min/max join
associativity. Named prefix/suffix and algebra lemmas are reused. No assumptions,
definitions, axioms or kernel changes. Inventory: 184 = 143 ordinary + 24
conditional + 17 admitted (15 computational laws, 2 global soundness interfaces).

Foundation: 1,184,882 calls / 724,968 steps / 7,283,612 bytes, 147 ordinary
interfaces. Increase over previous milestone: +65,335 / +23,114 / +234,867.
The adjacent summary suite remains 806,647 / 526,827 / 5,270,655. Caching the
numeric algebra equations saves 606 generated calls and 33 exported steps
relative to this turn's first successful uncached foundation run.

cf219: 1,348,531 calls / 793,728 steps / 8,025,262 bytes; preparation 1,194,453,
outside 154,078, 319,336 slots, 1.039 s, 160,252 KiB reported peak RSS. Against
summary-concat-cf219: +96,642 calls / -58 steps / -595 bytes. The range proof is
largely unused there because of sorted-summary shortcuts; the isolated
foundation and raw lookup tests cover it explicitly. This is not a claim of
zero-cost coverage. Report: build/four-color/range-concat-final-cf219/summary.json.

All six isolated suites, raw lookup diagnostics, six-shape direct/indexed
structure+encoding and two assembly fixtures pass both checkers, including
malformed witnesses and corruptions. Logs: range-concat-trial/{tests,lookups,
integration}.log. No full633 rerun. Workspace about 2.2 GB; trial certificates
removed after checking, small reports retained.

Workflow friction: proving a unary law earlier exposed stale explicit f(X,X)
views in recipe setup. The fix is an exact checked definition conversion at
DirectGround::start, with no runtime unfold. Narrow algebra-view matching keeps
recursion folded when native substitution exposes record projections. The
shared engine avoided duplicating the concatenation induction; the next task
is the summary flag/endpoint invariant and its query consumers.

## Numeric sorted-summary characterization (2026-11-22)

Removed `numeric-sorted-summary` without changing its definition or production
equation. The new generic endpoint theorem observes the low/high projections
of a raw adjacent prefix; it works for arbitrary leaf/comparator models and
does not assume pair eta. A numeric prefix induction identifies the flag with
the defining bounded universal over ordSucc(n). The preceding universal
supplies the last entry's natural-valuedness, allowing one boundary comparison
to shed its normalization. Existing length-predecessor and empty-quantifier
laws close the whole-list equation.

Cached theorems: lemma.fourcolor.summary.endpoints.v1 and
lemma.fourcolor.summary.numeric-prefix.v1. No per-entry proof generation or
runtime unfolding was introduced. Inventory is now
184 = 144 ordinary + 24 conditional + 16 admitted (14 computational + 2 global).

| Measurement | Previous | Current | Difference |
|---|---:|---:|---:|
| Foundation generated | 1,184,882 | 1,223,330 | +38,448 |
| Foundation exported | 724,968 | 750,793 | +25,825 |
| Foundation bytes | 7,283,612 | 7,545,136 | +261,524 |
| Cf219 generated | 1,348,531 | 1,386,882 | +38,351 |
| Cf219 exported | 793,728 | 793,728 | 0 |
| Cf219 bytes | 8,025,262 | 8,025,262 | 0 |

Cf219 fixed preparation: 1,232,819; outside: 154,063; evaluation: 110,927;
encoding: 28,850; runtime unfolds: zero; slots: 326,045; generation: 1.124 s;
reported peak child RSS: 164,140 KiB. The unchanged export size is because this
path does not need the new characterization, not because proving it is free.
Proof hashes differ; no byte-identity claim is made.

All six isolated suites pass both checkers. Foundation: 148 admission-free
equations. Summary: 16 admission-free equations, 816,490 generated / 533,325
exported / 5,336,028 bytes. Query: 24 derived interfaces with five assumptions
(the four general query laws and bit-order transitivity), 555,051 generated /
371,175 exported / 3,696,367 bytes. The query suite checks the new theorem from
a different preparation order. Raw lookup tests cover numeric/edge/name queries,
empty/duplicate/gapped data and rejected false permutation witnesses. Six-shape
direct/indexed structural and actual encoding suites plus two assembly fixtures
pass both checkers, with corrupted proofs and malformed witnesses rejected.
No full633 rerun.

Report: build/four-color/summary-invariant-cf219/summary.json.
Small logs: build/four-color/summary-invariant-trial/{tests,lookups,integration}.log.
Trial dumps/certificates were deleted after checking; workspace about 2.2 GB.

Workflow: the existing recurrence and endpoint contracts avoided a duplicate
scan proof. Small API mismatches were diagnosed locally: fol_evaluate supplies
an evaluated proposition (not an object-value endpoint), and guarded rewriting
of the defined comparison uses binder-aware fol_object_congruence. Registering
the leaf as unary during recurrence transport prevents eager internal expansion.
No general unfolding limits were raised and no prover validation was weakened.

## Numeric range from sorted summary (2026-11-22)

Removed `numeric-range-from-sorted`. One paired-recurrence induction proves:
for natural n, an adjacent prefix flag equal to True implies range-prefix =
adjacent-prefix and low=high or structuralLess(low,high). The checked natural
order transitivity law handles the only order step. Under the new comparison,
the minimum/maximum selectors reduce directly to the previous low and new high;
the two flags agree by Boolean algebra. No additional endpoint scan or integer
min/max theory is needed. The final native equation is unchanged.

The numeric characterization is now itself cached as
lemma.fourcolor.summary.numeric-sorted.v1. The coupled invariant is cached as
lemma.fourcolor.summary.range-prefix.v1. They contain no graph-specific data.
The original consumer guard p0(summary) is preserved, with its roundedness
established through the checked characterization in the nonempty case.

Inventory: 184 = 145 ordinary + 24 conditional + 15 admitted (13 computational,
2 global soundness). The admission-free foundation contains 149 equations:
1,242,519 generated / 761,438 exported / 7,653,364 bytes. Against the preceding
milestone: +19,189 calls / +10,645 steps / +108,228 bytes. Its new range bridge
builder costs 20,089 generated calls, including first-use helper preparation.

Cf219: 1,405,900 calls / 793,728 steps / 8,025,262 bytes. Fixed preparation
1,251,848; outside 154,052; evaluation 110,930 (+3), encoding 28,850, zero runtime
unfolds. Slots 328,720; generation 1.246 s; reported child peak RSS 163,264 KiB.
Versus summary-invariant-cf219: +19,018 generated, unchanged export size. The
optimized cf219 path prunes the new bridge; the foundation explicitly exports
it. Query suite: 554,694 calls / 371,163 steps / 3,696,200 bytes, five remaining
assumptions; the other isolated suites retain their previous counts.

Reports: build/four-color/range-sorted-cf219/summary.json and
build/four-color/range-sorted-trial/{tests,lookups,integration}.log.
All isolated suites and numeric/edge/name lookup diagnostics pass both checkers.
The six-shape direct/indexed structure and encoding suites and two assembly
fixtures also pass both checkers, including rejection of malformed witnesses
and corrupted proofs. No full633 rerun in this milestone.
Workspace about 2.2 GB; retain small reports, remove trial dumps/certificates.

Workflow friction: a raw projected recurrence flag is not syntactically a known
proposition. Asking the induction helper to remove its rounding causes unwanted
recursion unfolding. The invariant instead uses an explicit eq(flag,True)
guard; a purely Boolean conjunct-extraction proof and the already checked
numeric characterization connect it to the original consumer. This preserves
the exact target and avoids weakening any validity check. Generic summary query
work must honor rounded model observations rather than assume arbitrary flags
are propositions.

## Checked exterior count for arbitrary valid summary models

`summary-query-count-zero` is an ordinary finitary proof. A single prefix
induction carries both endpoint order (low=high or low<high) and zero count
for a query outside the endpoints. The extension uses the model's strict-order
transitivity and leaf faithfulness to exclude the new entry, then applies one
count recurrence update. Empty folds cannot have a successful flag.

The prefix is retained as `lemma.fourcolor.summary.exterior-count-prefix.v1`.
The invariant counts an explicit `(word,query)` pair, never assuming pair eta
for arbitrary X. Observations use Eq(round(value),True); arbitrary model flags
and comparators need not be rounded. The general equality library now proves
`eq_round_true`, and the nonempty prefix view shares existing predecessor and
fold-selection proofs. No concrete list scan or runtime unfolding was added.

Inventory: **184 = 148 ordinary + 22 conditional + 14 admitted**; 12 remaining
computational admissions and two global soundness assumptions. Numeric and
edge-order zero-count adapters are now ordinary; name ordering still depends
on bit-order transitivity.

Compared with range-sorted-cf219, same inputs/options:

| Metric | Before | After | Change |
|---|---:|---:|---:|
| Generated calls | 1,405,900 | 1,463,782 | +57,882 |
| Fixed preparation | 1,251,848 | 1,309,733 | +57,885 |
| Outside preparation | 154,052 | 154,049 | -3 |
| Exported steps | 793,728 | 829,545 | +35,817 |
| Certificate bytes | 8,025,262 | 8,388,772 | +363,510 |
| Theorem slots | 328,720 | 337,226 | +8,506 |

Generation 1.184 s; reported child peak RSS 173,716 KiB; zero runtime unfolds.
This is fixed proof preparation, not multiplied by the number of queries or
graphs. The admission-free foundation now checks 150 equations:
1,300,483 generated / 797,201 exported / 8,016,227 bytes (188,937 slots,
0.965 s in the standalone run). Its increase is 57,964 calls / 35,763 steps /
362,863 bytes. Both checkers pass all six isolated suites and raw lookup tests.
Cf219 also passes both checkers; report `build/four-color/summary-query-cf219/summary.json`.
The six-shape direct/indexed structural and encoding suites and two assembly
fixtures pass both checkers, including malformed witnesses and corrupt-proof
rejection. Logs: `build/four-color/summary-query-trial/`. No full633 run yet.

Workflow: exact guarded rewriting exposed harmless context aliases; a local
alignment wrapper now resolves those before applying existing checked rules.
The final explicit-pair mismatch was substantive and corrected in the invariant,
rather than bypassed. Existing bounded diagnostics and the isolated foundation
suite identified both; no larger unfolding budget was needed.

## Checked occurrence uniqueness for valid ordered summaries

`summary-query-count-one` is now an ordinary proof. A prefix induction proves
that every query has count zero or one. For a matching new entry, leaf
faithfulness and the boundary comparison put the query above the previous high
endpoint; the existing exterior-count prefix theorem gives previous count zero.
One counter update gives one. For a nonmatching entry the counter is unchanged.
The consumer's nonabsence condition excludes the zero alternative.

The proof is cached as `lemma.fourcolor.summary.unique-count-prefix.v1`; it
retrieves the already proved exterior-count prefix. Successful whole-summary
extraction is shared by both query builders. Counts still use explicit paired
data, and arbitrary model observations remain rounded. No new assumptions,
concrete scans, or runtime unfolding were introduced.

Inventory: **184 = 152 ordinary + 19 conditional + 13 admitted**: 11
computational admissions plus two global soundness assumptions. In addition
to the generic law, numeric and edge-order count-one adapters and the indexed
numeric uniqueness interface now have no experimental dependencies.

Same cf219 inputs/options as summary-query-cf219:

| Metric | Before | After | Change |
|---|---:|---:|---:|
| Generated calls | 1,463,782 | 1,488,940 | +25,158 |
| Fixed preparation | 1,309,733 | 1,334,893 | +25,160 |
| Outside preparation | 154,049 | 154,047 | -2 |
| Exported steps | 829,545 | 843,486 | +13,941 |
| Certificate bytes | 8,388,772 | 8,530,345 | +141,573 |
| Theorem slots | 337,226 | 340,446 | +3,220 |

Generation 1.287 s; reported child peak RSS 172,528 KiB; zero runtime unfolds.
The additional cost is fixed preparation. Admission-free foundation: 151
schemas, 1,325,717 generated / 811,145 exported / 8,157,789 bytes, adding
25,234 calls / 13,944 steps / 141,562 bytes. Both checkers pass all six isolated
suites, raw lookup diagnostics and cf219. Report:
`build/four-color/summary-one-cf219/summary.json`; logs:
`build/four-color/summary-one-trial/`. Six-shape direct/indexed structural and
encoding suites and two assembly fixtures also pass both checkers, with
malformed witness/encoding and corrupt-proof rejection. No full633 rerun.

Workflow: reusable exterior bounds and count-step interfaces made the new
induction straightforward. The first proof run succeeded. The inventory test
caught an additional newly independent consumer (indexed numeric uniqueness),
and its expected dependency counts were corrected to the actual checked graph.

## Checked zero intersection for separated summaries

`summary-query-inter-zero` is now proved over the ordinary finitary library.
A prefix induction on the left list keeps the right summary fixed. Each of
its two separation orientations transfers to the shorter left prefix, using
strict-order transitivity and the existing weak endpoint-order invariant.
Faithful leaf endpoints put the new entry outside the right summary's range;
the previously checked count-zero theorem makes its intersection row false.
One recurrence update then preserves zero. Empty left summaries cannot have
a successful flag; the singleton base uses the same count-zero interface.

The prefix is cached as
`lemma.fourcolor.summary.separated-intersection-prefix.v1`. The complete
exterior-count theorem is now cached too, avoiding 5,559 repeated generated
calls in this preparation without changing the exported dependency graph.
The right summary is an already computed value and must be lifted whole;
its internal model bodies are rebased only when actually evaluated. Dependency
preparation happens before the consumer's fold scope. No new assumption or
concrete list traversal was added, and runtime unfolding remains zero.

Inventory: **184 = 155 ordinary + 17 conditional + 12 admitted**; ten
computational admissions and two global soundness assumptions remain. Numeric
and edge-order intersection-zero adapters are now ordinary; name ordering
still needs bit-list transitivity.

Same cf219 input/options as summary-one-cf219:

| Metric | Before | After | Change |
|---|---:|---:|---:|
| Generated calls | 1,488,940 | 1,535,222 | +46,282 |
| Fixed preparation | 1,334,893 | 1,381,175 | +46,282 |
| Outside preparation | 154,047 | 154,047 | 0 |
| Exported steps | 843,486 | 870,344 | +26,858 |
| Certificate bytes | 8,530,345 | 8,802,865 | +272,520 |
| Theorem slots | 340,446 | 346,829 | +6,383 |

Generation 1.681 s; reported child peak RSS 175,356 KiB. Timing was collected
alongside regression tests and should not be interpreted as a speed comparison.
The added cost is fixed library preparation, not per-graph/query evaluation.
Admission-free foundation: 152 equations, 1,372,056 calls / 837,984 steps /
8,430,055 bytes (+46,339 / +26,839 / +272,266).
All six isolated suites and raw lookup tests pass both checkers, as does cf219.
Report: `build/four-color/summary-inter-cf219/summary.json`; logs:
`build/four-color/summary-inter-trial/`. Six-shape direct/indexed structural and
encoding suites and two assembly fixtures also pass both checkers, including
malformed witness/encoding and corrupt-proof rejection. No full633 rerun.

Workflow: exact diagnostics located a prerequisite prepared under the wrong
fold scope and a lifted-value/rebased-body confusion. Fixing these at their
interfaces let the induction and final assembly check without larger unfolding
budgets. The existing exterior-count result and intersection recurrence avoided
new arithmetic or membership theories.

## Checked right-concatenation intersection and completed summary queries

`summary-query-inter-right` now has an ordinary finitary proof. Three reusable
interfaces avoid any new concrete list processing:

- `lemma.fourcolor.arithmetic.small-sum.v1`: a natural sum equal to zero or one
  has a zero summand. Its symbolic successor case reuses the existing zero-sum
  test, with no integer-order theory.
- `lemma.fourcolor.count.small-concat-disjoint.v1`: a concatenated occurrence
  count of zero or one means the query is absent from at least one block.
  This reuses count concatenation and proved naturalness of the counters.
- `lemma.fourcolor.intersection.disjoint-right.v1`: if every object is absent
  from at least one of two right blocks, intersection with their concatenation
  adds the two intersection counts. A prefix induction shares the existing
  recurrence, count closure and conditional-addition recipes.

The summary-specific assembly uses ordered count uniqueness to discharge that
no-overlap premise at the quantifier's actual counterexample. It does not need
comparator totality or separately successful summaries for the two blocks.
The complete count-one theorem is now cached under
`lemma.fourcolor.summary.unique-count.v1`, just like count-zero.

All four generic summary queries are now ordinary proofs. Inventory:
**184 = 158 ordinary + 15 conditional + 11 admitted**. Nine computational
admissions plus the two global soundness assumptions remain. All numeric/edge
query adapters are ordinary. The name model still depends on bit transitivity.

Same cf219 input/options as summary-inter-cf219:

| Metric | Before | After | Change |
|---|---:|---:|---:|
| Generated calls | 1,535,222 | 1,564,712 | +29,490 |
| Fixed preparation | 1,381,175 | 1,410,665 | +29,490 |
| Outside preparation | 154,047 | 154,047 | 0 |
| Exported steps | 870,344 | 888,972 | +18,628 |
| Certificate bytes | 8,802,865 | 8,991,809 | +188,944 |
| Theorem slots | 346,829 | 350,896 | +4,067 |

Generation 1.372 s; reported child peak RSS 175,616 KiB; no runtime unfolds.
Admission-free foundation: 153 equations, 1,401,593 generated / 856,592 exported /
8,618,789 bytes (+29,537 / +18,608 / +188,734).
The isolated query suite is 954,311 calls / 618,227 steps / 6,201,671 bytes:
its larger increase also includes count-concatenation and arithmetic preparation
already present in the full structural pipeline. Only bit transitivity is
assumed there; 22 query/model interfaces are ordinary and six conditional.

Both checkers pass all six isolated suites, raw lookup diagnostics and cf219.
Report: `build/four-color/summary-right-cf219/summary.json`; logs:
`build/four-color/summary-right-trial/`. Six-shape direct/indexed structural
and encoding suites and two assembly fixtures also pass both checkers, with
malformed witness/encoding and corrupt-proof rejection. No full633 rerun.

Workflow: searching the existing counter library found both concatenation
absence and the generic sum-zero test, avoiding duplicate proofs. The one
proof mismatch was a base-case normalization: integer addition returned toInt(0),
so the base now uses the existing natural-sum-zero interface rather than trying
to unfold that normalization definition. No extra unfolding budget was needed.

## Bit-list cons comparison: ordinary reverse-scan proof

Removed `bit-less-cons` from the admission set. Its native equation is unchanged:
for X=(a,u), Y=(b,v),

    bitLess(cons(a,u),cons(b,v)) = (eq(a,0) && eq(b,1))
                                      || (eq(a,b) && bitLess(u,v))

The cached `lemma.fourcolor.bit.cons-prefix.v1` uses natural-recursion
congruence to compare exactly len(u) updates. The seed compares successor
lengths; each update uses at-tail, successor comparison and subtraction.
`four_color_subtract_before` reuses the existing bounded additive remainder and
prefix cancellation theorems to show that the relevant index is a successor.
It also supplies naturalness, so no index argument is silently assumed typed.
The final update uses the natural-recursion successor theorem directly, reads
the two heads, and refolds the tail comparison. An equality-transitivity argument
rules out equal heads simultaneously equal to 0 and 1, allowing the final
Boolean rearrangement. Equal arbitrary non-bit heads remain valid.

Both reusable facts are ordinary named kernel theorems; no new assumptions or
per-instance laws are introduced. Current inventory:
**184 = 159 ordinary + 15 conditional + 10 admitted**. Eight computational
admissions and the two global soundness interfaces remain.

Same cf219 input/options as summary-right-cf219:

| Metric | Before | After | Change |
|---|---:|---:|---:|
| Generated calls | 1,564,712 | 1,588,035 | +23,323 |
| Fixed preparation | 1,410,665 | 1,433,992 | +23,327 |
| Outside preparation | 154,047 | 154,043 | -4 |
| Exported steps | 888,972 | 902,116 | +13,144 |
| Certificate bytes | 8,991,809 | 9,124,359 | +132,550 |
| Theorem slots | 350,896 | 354,096 | +3,200 |

The four-call outside reduction is Boolean preparation; evaluation (110,927)
and encoding (28,850) are unchanged. No runtime unfolds. Generation 1.660 s
and reported child peak RSS 208,196 KiB were measured alongside independent
regression processes, so this is not a controlled timing comparison.
The admission-free foundation now contains 154 equations: 1,425,078 generated /
869,610 exported / 8,750,072 bytes (+23,485 / +13,018 / +131,283).

Reports: `build/four-color/bit-cons-cf219/summary.json` and
`build/four-color/bit-cons-trial/`. All six isolated suites, raw lookup diagnostics
and cf219 passed both checkers. Full catalog replay remains reserved for closure
of the computational admission inventory.

Workflow: the bounded-remainder library avoided another subtraction induction.
Two integration pitfalls were caught by checked construction: recursive
operations require binder-aware object congruence, and generic structural
schema builders must be applied at their advertised X/Y template before
instantiation. The final scan update instead uses its known-natural count
directly, avoiding an unnecessary normalization round trip. No unfolding budget
was increased and no prover/kernel boundary was changed.

The subsequent six-shape direct/indexed structural and encoding suites and
two assembly fixtures also passed both checkers, including malformed witness,
encoding and corrupted-proof rejection. No full633 rerun. Trial dumps and
proofs were pruned; the workspace remains about 2.2 GB.

## Bit-list transitivity and ordinary name-query interfaces

`bit-order-transitive` is now proved. Induction is on the middle list's length,
quantifying the three lists as one paired tuple. The empty-middle case uses the
general empty-right comparison; the nonempty case reconstructs lists through
`list-nonempty-decomposition` and invokes the existing four-branch lexicographic
calculation with the tail induction hypothesis. That helper now accepts a
common guard; old unconditional callers retain their direct path. Equal heads
need not be bits. Zero/non-list inputs are handled by proved normalization.
The induction records exact truth of the raw implication under a rounded guard,
rather than requiring a separate roundedness induction for the bit scan.

The new list challenge is ordinary finitary library infrastructure: a nonempty
normalized list is cons(head,tail), and its length is the successor of the tail
length. Function extensionality, natural predecessors, cons indexing and the
existing graph builder prove it. All 56 list challenges pass fresh construction,
continuation and saved-result reuse. Standalone decomposition: 8,478 own calls,
220,451 exported steps / 2,156,267 bytes including prerequisites; reuse 6 calls /
4 steps / 40 bytes. Report:
`build/proof-dev/list-nonempty-decomposition-verify/report.json`.

The bit transitivity assumption is gone. Its name-order/model/query consumers
are now ordinary as well: **184 = 166 ordinary + 9 conditional + 9 admitted**.
Seven computational admissions remain (two numeric-range queries, two sorted
views, three bulk-tree laws), together with the two global soundness assumptions.
The nine conditional interfaces are eight bulk specializations and right
sorted-view intersection. The isolated 29-equation query suite now has no
experimental assumptions.

Added optional `UM4CT_PROFILE_SCHEMAS=1`, which writes
`PREFIX.schema-profile.log` for fixed preparation. It exposed accidental
unfolding in the empty-right helper: keeping comparison/list operations folded
reduced its own calls from **85,728 to 2,782**. The full transitivity preparation
fell from 120,138 to 37,192 inclusive calls. Final named own costs in the
foundation run (add exclusive costs only):

| Builder | Own generated calls |
|---|---:|
| Transitivity | 16,327 |
| Comparison normalization | 9,629 |
| Empty-right comparison | 2,782 |
| Nonempty list decomposition, with existing preparation | 8,200 |

This optimization also removes 18,371 exported steps / 187,251 bytes from
cf219 compared with the first passing transitivity implementation. Profiling
on/off gives byte-identical dumps and certificates; both checkers accept them.
The logs and compact named breakdown are in `build/four-color/bit-trans-trial/`.

Against the previous checked bit-cons-cf219 baseline, same input and options:

| Metric | Before | After | Change |
|---|---:|---:|---:|
| Generated calls | 1,588,035 | 1,624,944 | +36,909 |
| Fixed preparation | 1,433,992 | 1,470,901 | +36,909 |
| Outside preparation | 154,043 | 154,043 | 0 |
| Exported steps | 902,116 | 926,286 | +24,170 |
| Certificate bytes | 9,124,359 | 9,370,251 | +245,892 |
| Theorem slots | 354,096 | 359,782 | +5,686 |

Graph evaluation (110,927), encoding (28,850) and zero runtime unfolding are
unchanged. Generation 1.609 s; reported child peak RSS 209,052 KiB, collected
alongside tests rather than as a controlled timing comparison. Report:
`build/four-color/bit-trans-fold-cf219/summary.json`.

The admission-free foundation now checks 157 equations: 1,469,175 calls /
897,897 steps / 9,037,920 bytes. The isolated query suite checks 29 equations:
1,061,889 calls / 687,782 steps / 6,906,223 bytes. Both checkers pass all six
isolated suites, raw lookups and cf219. No full633 rerun; that remains a final
computational-closure gate.

Workflow: ordinary list decomposition closed the missing structural-induction
interface; reuse of lexicographic transitivity avoided duplicating the head
case analysis. The cost profile caught the important unfolding detour before
repeating it across graphs. A normalized length application retained in an old
definition is now aligned through its actual kernel definition equation, not
an expanded recursive body. No axioms, kernel or independent implementation
were changed.

Final six-shape direct/indexed structural and encoding suites, plus two
assembly fixtures, passed both checkers after the fold optimization. Malformed
witnesses/encodings and corrupted proofs were rejected. Temporary trial
certificates are pruned; compact reports and logs remain.

## Numeric range queries removed from admissions

Both numeric range counting equations now have ordinary finitary proofs,
sharing one range/count prefix invariant and cached min/max order lemmas.
The proof covers unsorted lists, duplicates, empty input and invalid entries
without changing the consumer equations. The seeded-prefix view is shared
with the already checked adjacent fold implementation.

Inventory: **184 = 168 ordinary + 9 conditional + 7 admitted**; five remaining
computational admissions, two global soundness assumptions.
Foundation (159 equations): 1,536,047 generated / 937,603 steps / 9,442,075 bytes
(+66,872 / +39,706 / +404,155). Cf219: 1,694,148 / 926,286 / 9,370,257;
the exported step count is unchanged because this path prunes the new range
query proofs. Fixed preparation grows by 67,793; outside grows by 1,411, almost
all recipe preparation, with concrete recipe applications/compositions unchanged.

Both checkers passed all six isolated suites, raw lookups, cf219, six-shape
direct/indexed structural and actual encoding checks, and two assembly fixtures.
Negative witness/encoding and corrupted-proof tests passed. Full633 pending.
Details and named exclusive costs: StructuralLaws.md; current report:
`build/four-color/range-count-cf219/summary.json`. Trial artifacts pruned;
workspace remains about 2.2 GB. Existing fold views and endpoint alignment were
sufficient; no additional diagnostics or kernel/axiom changes were required.

## Checked finite reindexing

The two remaining permutation admissions, `sorted-view-count` and
`sorted-view-inter-left`, have ordinary proofs in `reindex-proofs.c`.
Right-intersection transport was already derived from count preservation and
is now admission-free too. Indexed inventory: **184 = 171 ordinary + 8
conditional + 5 admitted**. Only bulk-fold-leaf, bulk-fold-fork and bulk-readback
are computational admissions; structure-soundness and encoding-soundness remain
global mathematical obligations.

The checked witness supplies a left inverse, bounded indices and equal values.
The shared functionGraph model is injective and onto its finite index domain.
Three new general cardinal results live in `prover/sets/finite-count.inc`:
counting a predicate equals cardinality of selected indices; a finite injective
endomorphism is onto; an injection preserves selected-image cardinality. One
prefix induction connects the witness checker to its universal row statement.
No graph-specific induction or concrete permutation traversal is introduced.

Cf219 with indexed orbits and actual encoding: 2,465,890 generated calls,
1,418,658 exported steps, 14,376,738 bytes; fixed preparation 2,310,321,
443,944 theorem slots, 2.0461s generation, reported child peak RSS 254,708 KiB.
Against range-count-cf219: +771,742 calls, +492,372 steps, +5,006,481 bytes.
Only 115 additional calls are outside fixed schema preparation; runtime
unfolds remain zero. This is added mathematical evidence replacing assumptions,
not an optimization of the original admitted certificate.

Admission-free foundation: 162 interfaces, 2,315,846 calls / 1,427,686 steps /
14,422,465 bytes. The isolated three-interface reindexing proof is 1,304,485
calls / 886,234 steps / 8,930,428 bytes. Inclusive preparation for count is
726,157 calls, left intersection 26,605, right intersection 7,483; these include
shared named prerequisites and must not be summed with their descendants.
The checked-row invariant itself is 6,430 inclusive and the permutation model
7,306. Counter-to-cardinality adapters cost 429 / 499 calls.

Verification: all six isolated suites, raw lookups including five false
permutation witnesses, cf219, six-shape direct/indexed structural and actual
encoding suites, and two assembly fixtures pass both checkers. Each new cardinal
challenge also passes fresh, continuation and saved-theorem reuse verification;
reuse costs 6 generated / 4 exported / 40 bytes. Full633 is deferred until bulk
closure. Reports: `build/four-color/reindex-checked-cf219/summary.json`,
`build/four-color/reindex-trial/preparation.json`, and
`build/proof-dev/filter-transport-verify/report.json`.

Workflow: isolated admission-free suites tested consumers unused by cf219;
fresh runs exposed lazy graph-recipe preparation under constructor folds.
The fix prepares those recipes before installing folds and opens only the
named domain/image/application wrappers at the representation boundary.
Explicit rounded-predicate evaluation avoids confusing roundBool with its ite
body. No kernel, ordinary axiom, or mathematical statement was weakened.

## Descendant induction for bulk-tree valuation

Three ordinary finitary support theorems are checked: tc-members, tc-successor,
and tc-induction. Fresh costs respectively: 28,097 / 20,078 / 187,633;
23,355 / 16,968 / 158,275; 54,886 / 39,087 / 365,834
(generated calls / exported steps / bytes). Continuing tc-successor after
members costs 8,321 / 5,741 / 53,192. Reuse costs 6 / 4 / 32 each.
Reports: closure-descendants-verify and closure-induction-verify4 under
build/proof-dev. The source is prover/sets/closure.inc.

The induction strengthens P(x) to P on tc(succ(x)), so immediate-member
induction supplies P on every proper descendant. This avoids importing rank
or universe machinery into the bulk-tree recursion proof. The remaining three
bulk admissions are unchanged; the required valuation integration is recorded
in StructuralCompletion.md, with no placeholder proof supplied.

Fresh checking caught an application-form universal-insertion recipe where an
exact equation was required to specialize both sides. Setting its equation
flag fixes the reusable interface; existing isolated structural suites still
pass both checkers and the foundation shrinks by 224 generated / 100 exported
steps. All set-theory definitions and proofs pass check-set-theory, including
recursion cost guards, continued theory, printing and saved-theorem reuse.
No kernel, axioms, implementations or Mathematics.md changes were made.

## Descendant-recursive solution engine checked

The existing membership-recursive local-graph proof now shares its construction
with transitive-descendant recursion. The predecessor set is x or tc(x); the
induction rule is membership-induction or the already proved tc-induction.
Transitive domains contain the needed histories by tc-least. The rest of the
agreement, compatible union, extension, existence and restriction argument is
shared C code, not a duplicate graph theory.

Fresh generated / exported / bytes:

| Challenge | Generated | Exported | Bytes |
| --- | ---: | ---: | ---: |
| tc-recursion-agreement | 71,654 | 51,450 | 482,581 |
| tc-recursion-union | 95,854 | 69,139 | 649,687 |
| tc-recursion-extension | 53,136 | 37,777 | 354,626 |
| tc-recursion-existence | 151,600 | 106,762 | 1,005,972 |
| tc-recursion-domain | 169,900 | 120,238 | 1,141,981 |

These inclusive proofs overlap and must not be summed as a combined library
cost. In the sequential verification, exact-domain adds 33,621 calls / 24,691
steps / 312,522 bytes. Every challenge passes fresh/continuation/reuse checking;
reuse takes 6 generated / 4 exported. The tc-singleton equation also passes all
three modes (fresh 42,488 / 24,569 / 229,787).

Report: build/proof-dev/descendant-recursion-final/report.json; singleton report
in descendant-domain-verify2. The full set-theory regression passes, including
alternating membership/descendant engines in one saved theory in both orders.
Existing membership-recursion is unchanged at 137,864 generated / 99,480
exported; all six isolated structural suites pass both checkers with unchanged
foundation costs. This milestone does not remove the three bulk admissions:
rule locality and the choice-valuation connection still need actual proofs.

Workflow friction: callback/parameter identity distinguishes temporary recipes,
but derive_many persistent keys use names, so both need separate identities for
the two engines. Mode is scoped around nested named theorem builds. Explicit
history bounds caught the two genuine proof changes in existence: its indexed
family and its inserted value must both use tc(x), not x. No ranks, universes,
new axioms or unchecked host facts were introduced.


## 2026-11-22: chosen bulk valuation and leaf constructor

Removed bulk-fold-leaf admission. Inventory 184 = 176 ordinary + 4 conditional
+ 4 admissions (fork, readback, two global soundness facts). Kuratowski set
proofs moved from rationals into prover/sets/pairs.c; their rational consumers
pass fresh/continuation/reuse. kuratowski-descendants costs 16,223 generated /
11,536 exported / 107,259 bytes from finitary axioms.

The proof caught an incorrect ordinary lifting of algebra bodies in the bulk
choice predicate. v2 uses X=(node,valuation), binding algebra Y, and ctxKeep
rebasing across both binders. All branches evaluate a body; the default body
is supplied the node. Existing computational consumer equations are unchanged.

Fresh costs (generated / exported / bytes):
- bulk-rule-locality: 33,436 / 23,979 / 224,444.
- bulk-fold-valuation: 202,757 / 137,615 / 1,317,465.
- bulk-rule-leaf: 14,908 / 10,236 / 95,269.
- bulk-fold-leaf: 209,910 / 143,345 / 1,375,624.
All four pass fresh/continuation/reuse; final leaf with preceding library
prepared adds 4,635 calls / 3,614 exported / 46,081 bytes.
Report: build/proof-dev/bulk-leaf-final/report.json.

cf219: 2,942,310 generated / 1,683,412 exported / 17,068,571 bytes, 495,727
slots, 1.87 seconds generation. Both checkers pass. Relative to the previous
closure-support baseline, preparation +476,606 generated; total +476,668.
Evaluation remains 111,718, encoding 28,853, runtime unfolds zero. Direct
recipe counters are identical except preparation +30. The binder work is
fixed shared theorem preparation, not per-instance computation. Export +264,779
steps / +2,692,133 bytes includes newly proved background formerly admitted.

Six isolated structural suites pass both checkers. The general foundation
contains 163 ordinary interfaces; the bulk suite has one fork admission,
nine derived interfaces (five ordinary, four conditional). Remaining work:
chosen-valuation agreement using tc-recursion-agreement, the fork equation,
and contiguous-range readback. No new axioms or per-instance assumptions.

Workflow: preserving named operators during witness evaluation avoids raw
choice/context expansion. Evaluating with explicit scopes then consuming the
proved equation avoids repeating the normalization at existential introduction.
The real binder error was detected by a failed context law; it was corrected
in the definition, not bypassed with a new assumption.

Consumer verification: all 61 four-color finitary challenges pass fresh/reuse
with both checkers, as does the full set-theory regression. Six-shape direct
and indexed structural/encoding suites pass, including malformed witnesses;
two structural/coloring assembly fixtures and raw lookup suites pass both
checkers. Logs: bulk-leaf-library-regressions.log, bulk-leaf-consumers.log,
bulk-leaf-assembly.log, bulk-leaf-lookups.log in build/four-color. Workspace
remains 2.2 GB. No full-633 rerun claimed at this partial closure milestone.


## 2026-11-22: bulk fork admission removed

The chosen bulk valuation is proved to satisfy descendantRecursionSolution;
existing tc-recursion-agreement identifies its values with each child's fold.
Both constructor laws and all eight specializations are now ordinary proofs.
Inventory: 184 = 181 ordinary + 0 conditional + 3 admissions: readback and the
two global soundness theorems. Default-node behavior is independently checked
in preparation for readback's induction on arbitrary objects.

Fresh costs (generated / exported / bytes): solution 209,807 / 142,548 /
1,367,803; agreement 212,908 / 144,819 / 1,390,730; rule fork 17,395 / 11,934 /
111,067; fold fork 224,753 / 153,683 / 1,480,689; default 206,863 / 140,115 /
1,343,170. Report: build/proof-dev/bulk-fork-final2/report.json. All five pass
fresh, continuation, and reuse. In the prepared chain the fork adds 9,053 calls,
5,843 exported steps, 74,867 bytes; reuse takes 6 calls / 4 steps.

cf219: 2,969,330 generated / 1,700,806 exported / 17,245,577 bytes; 498,989
slots; about 2 seconds. Compared with the leaf milestone, +26,988 fixed
preparation calls, +17,394 exported steps / +177,006 bytes. Computational
calls stay 111,718 evaluation and 28,853 encoding with zero runtime unfolds;
all direct recipe counters unchanged except fixed preparation +32. No binder
processing or graph-solution conversion is introduced per tree node.

Six isolated suites pass both checkers; the ordinary foundation has 164
interfaces and bulk has ten with no admissions. Six-shape direct/indexed
structure and encoding tests, both assembly fixtures, and all 66 finitary
challenges pass both checkers. The continuation chain initially exposed a
named/expanded Kuratowski view mismatch at subset application. An explicit
proved alignment fixes it; the exact saved-state order is now a regression.
Only readback remains before the final full-633 structural audit.

## 2026-11-22: computational structural admissions closed

`bulk-readback` is now an ordinary finitary proof in its original native
consumer shape. Inventory: 184 = 182 ordinary + 0 conditional + 2 admitted.
Only the global structure-soundness and encoding-soundness interfaces remain.

The proof separates global list validity (plain constructor cases), range
length (descendant induction), readback inside a prefix/suffix (descendant
induction), and the final empty-prefix specialization. Using roundBool(flag)
throughout the invariant matches ite and avoids extra typing/roundedness
invariants. Arbitrary payloads, totalized lists, and malformed nodes are all
covered. No per-tree binder proofs or new assumptions are introduced.

Fresh generated / exported / bytes, including prerequisites:
- list validity: 436,131 / 282,913 / 2,788,357;
- range length: 485,491 / 314,702 / 3,112,799;
- block readback: 580,253 / 371,681 / 3,692,134;
- final readback: 581,504 / 377,299 / 3,746,773.
These inclusive costs overlap and must not be summed. In the saved constructor
chain, list validity adds 241,489 calls, range length 67,817, block readback
106,558, final assembly 2,479. Final assembly exports 1,449 steps / 18,139
bytes. Every named result passes fresh, continuation, and reuse; reuse is
6 calls / 4 exported steps. Report: build/proof-dev/bulk-readback-chain/report.json.

cf219: 3,066,290 generated / 1,754,738 exported / 17,793,707 bytes;
508,126 slots, generation/export 1.98 s. Compared with the fork milestone:
+96,955 fixed preparation calls, +53,932 exported steps, +548,130 bytes.
Evaluation is unchanged at 111,718 calls, encoding 28,853. Direct recipe
counters are identical except preparation +5; runtime unfolding remains zero.
The extra cost is a globally shared proof, not work proportional to each tree.
Report: build/four-color/readback-cf219-3/summary.json.

Fresh and mixed-library verification exposed named versus expanded
function/domain views in retained graph recipes. Composition now establishes
an actual endpoint conversion after lazy consumer preparation. The ordinary
list singleton-value proof follows the same discipline. A second continuation
failure involved a retained expanded Kuratowski pair at descendant membership;
that transport now aligns its exact input first. The expanded saved-state
chain in test-four-color-finitary.py catches this case. The set-theory suite,
including alternating membership/descendant recursion states, passed.

Six isolated structural suites pass both checkers: 165 foundation laws and
11 bulk laws, each with zero experimental admissions. Raw lookup diagnostics
also pass. Full-catalog audit and consumer-suite final results are recorded
below once complete. The survey supports 1..4 independent workers; each child
keeps the existing memory/file/time bounds and deletes its artifacts before
starting another case. Inventory validation and totals remain serialized.

Additional validation: all 70 four-color finitary challenges and the expanded
saved-state chain pass with both checkers. Six-shape direct/indexed structural
and encoding suites and both coloring/structure assembly fixtures pass,
including corrupted witness rejection. The general list regression passes
all 56 challenges with fresh/continuation/reuse. Logs:
readback-consumers-final.log, readback-lists-regression.log and
readback-isolated-checked.log under build/four-color. The final cf219 proof and
challenge hashes equal the pre-continuation-fix versions, with identical costs.


Closure audit: all 633 catalog structures and actual vertex encodings pass
both checkers, with no failures and exactly the same two global assumptions.
Report: build/four-color/readback-final633/summary.json; costs.json separates
preparation. Independent cold recordings total 1,938,070,386 generated calls,
1,105,313,892 exported steps and 11,205,691,633 bytes. Of the generated calls,
1,842,381,408 repeat schema preparation, leaving 95,688,978 other calls:
68,110,873 structural evaluation and 18,106,716 encoding, with the remainder
covering constants, Boolean preparation and assembly. Do not interpret the
cold-export sum as a deduplicated final certificate.

Maximum slots 545,691; maximum generator RSS 319,632 KiB. Aggregate CPU seconds:
generation/export 3,112.85; kernel checking 102.30; independent checking 105.64.
Four bounded workers finished in 874.99 wall seconds; timings were concurrent,
not isolated benchmarks. No .umd/.ump artifacts remain in the survey tree;
workspace is 2.2 GB. Computational structural closure is complete. This does
not close mathematical soundness, coloring/reducibility or unavoidability.
# Four-color continuation

**Active goal:** implement the end-to-end 4CT pipeline under fixed global
mathematical assumptions, with no admitted computational instances. Follow
[EndToEndPlan.md](EndToEndPlan.md) and [AssemblyContracts.md](AssemblyContracts.md).
Full large export and hard mathematical proofs remain deferred. Kernel, ordinary
axioms and implementations are unchanged. Tooling preference: use apply_patch
and reviewable script files; large inline Python shell edits have interrupted
the user's unattended work with approval prompts. Do not ask whether to continue.

## Current implementation milestone

**Final consumer and retained witnesses (2026-11-23).**
[FinalAssembly.md](FinalAssembly.md) documents the new definitions, native
consumer, fixed mathematical interfaces, bounded tests and large-run command.
`full-replay.py` now connects seven presentation archives, live configuration/
reflection proofs and the uniform degree cap to the unchanged geometric
`four-color` recipe in one recording. This code has NOT had a full successful
run; degrees 7–11 and full resource usage remain open. A separately prepared
prefix/load interface is still an E9 task; currently the exporter writes its
own matching snapshot before recording.

The conditional geometric consumer passes both checkers: 2,927 generated /
2,184 exported / 20,493 bytes. With the fixed Euler conservation theorem,
it is 2,647 / 1,998 / 18,696 bytes, still conditional on all eight computational
degree obligations. No computed component is admitted. The real full-entry
negative test accepts the actual degree-5 root and rejects substituting it for
degree 6 before snapshot/recording. Ordinary/kernel axioms are unchanged.

**Live final-path integration also passes both checkers.** It proves nine
original exclusions, one reflection, actual degree 5 and the uniform cap in
one recording, then reaches the geometric target with degrees 6–11 retained
in its challenge. 15,213,410 raw steps / 211,653,205 bytes, 441 fixed
assumptions, 11.55 CPU seconds, 519,712 KiB RSS, 3,174,238 slots. Final consumer:
1,369 calls. Report `build/four-color/final-live-results.json`; reproduce with
`make check-four-color-final-live`. Temporary dump/proof removed afterward.

The canonical closed endpoints are now actual `excludedPositiveChargeArity(n)`
and `excludedDegreeOutside(5,12)` terms. Their readbacks use a recorded
substitution, not host identification. Degree-5 regression: 3,761,078 generated /
2,082,984 exported / 28,567,472 bytes (+7 calls/+5 steps). Live degree cap:
13,928,111 raw steps / 192,640,017 bytes, 427 assumptions, 10.52 CPU seconds,
496,696 KiB RSS; both checkers pass. Reports: `final-assembly-results.json`,
`degree5-assembly-results.json`, `uniform-cap-native/summary.json` under
`build/four-color/`.

Witness archives pass exact-token checks, degree-5 replay in both kernels,
checksum/size/degree/output-preservation failures and a 5,300-node archive.
The parser now accepts lists/numerals through 65,536; a genuine 5,300-element
source-bound input also passes both kernels. The former 4,096 cap cannot hold
the 5,299/4,423 commands of degrees 7/8. The first degree-7 archive attempt
completed host search but failed on that old serialization cap; its partial
archive was deleted. This was not a proof failure. Its failure log is
`build/four-color/degree7-witness.log`.

**Live job:** exec session **93100**, corrected degree-7 archive search:
`degree-replay.py --degree 7 --plan-only --search-seconds 1800 --output
build/four-color/degree7-archive`, 1.5 GiB AS limit, 2,100-second outer timeout;
log `build/four-color/degree7-archive.log`. Poll this handle; do not duplicate
the search. It uses the corrected inert serializer and preserves the whole
proposal for later replay. The degree-11 archive is complete:
`build/four-color/degree11-archive`, 17,490,548 uncompressed bytes /
1,878,268 compressed bytes, 80 terminals, 22 originals and nine mirrors.
Its live replay passed all 22 originals and nine reflections, but hit the
1.5 GiB cap during presentation processing. A 2 GiB retry also exhausted
memory: 1,930,540 KiB RSS, 29.76 CPU seconds, 481,033,173 partial streamed
bytes, **not a certificate**. Report:
`build/four-color/degree11-live-2g/stream-resources.json`. The relay now retains
resource/partial-byte diagnostics even on failure; its failure/timeout and
successful-stream regressions pass.
A single-exporter 3 GiB attempt is now running with `degree-replay.py --degree
11 --from-plan build/four-color/degree11-archive --pipe --seconds 300
--memory-mib 3072 --output build/four-color/degree11-live-3g`;
log `build/four-color/degree11-live-3g.log`. Do not infer a checked degree
from the host archive or the partial attempts. Workspace remains 2.3 GB.

Next: retrieve that archive, check its exact complete input sizes/coverage, and
exercise degree-7 proof generation with bounded resources. Add current archives
for 8–11 without losing completed searches. Continue the prefix/load and final
integration checks; never infer full success from the conditional test. Recent
passing checks: final assembly, final-input rejection, proposal archive,
degree-5, source/uniform/cap (including wide input), and live streamed cap.

**Uniform source bound and unbounded degree exclusion are checked (2026-11-23).**
`uniform-replay.py` proves actual exclusions of cf001/cf003/cf006/cf009/cf025/
cf139/cf182, transports cf006's mirror, checks the four source bounds (arities
5–8), actual rule-arity support and complete unrestricted initial-part coverage.
The final challenge is `positiveChargeDegreeRange`: every degree below 5 or at
least 12 is excluded for a positive-charge minimal-counterexample hub. All eight
source premises are discharged. The mathematical charge-cap law is conditional
on the proved outgoing bound 5. The prefix has **427 fixed assumptions**.

**13,928,146 generated/raw steps / 192,640,538 bytes**, streamed to both
checkers; exporter 8.99 CPU s, 506,804 KiB peak RSS. Uniform phase: 2,217,149
calls; reflection: 34,853; eight source queries close in 122 calls. Report:
`build/four-color/uniform-cap-live/summary.json`. Reproduce:
`python3 prover/four-color/experiment/uniform-replay.py --output
build/four-color/NEW-RUN`. `--score-only` stops at the outgoing bound:
426 assumptions, 13,926,101 raw steps / 192,612,119 bytes, report
`build/four-color/uniform-live/summary.json`.

The source DAGs have 9/75/79/13 nodes and tables of 6/14/40/11 rules. They reuse
the DAG proposer with explicit tables but have distinct checker semantics from
two-sided hubcap bounds. The standalone four-case proof costs 2,895,678 pruned
steps / 37,420,736 bytes; uniform assembly adds about 11,000 generated calls.
`check-four-color-source-bound` tests malformed DAGs, missing source matches,
omitted arities, reordered cases, restricted initial parts and wrong bounds.
Contracts: [uniform source bound](AssemblyContracts.md#uniform-source-bound-and-degree-cap).

**Next:** bounded presentations 7–11 and final combinatorial/geometric
assembly. E5 is closed relative to fixed mathematics. The old degree-7 host
proposal completed (2,469 terminals); `build/four-color/degree7-plan/plan.json`
predates recursive source tracking and is not a complete catalog manifest.
The old degree-8 host proposal also completed (2,102 terminals, report
`build/four-color/degree8-plan/plan.json`). Both old reports have stale source
tracking and are proposal evidence only, not checked degree roots. No old
proposal process remains pending. No new long search was started this turn.
On the next search retain the actual compiled witness, not merely statistics:
the complete host searches took roughly 25 and 40 minutes respectively.
All large trial proof/dump files from this milestone were removed; workspace
is back to 2.3 GB. Source/uniform/degree-cap, shared-catalog, degree-5 and old
guarded-bound regressions pass. No kernel, implementation or ordinary-axiom
code was changed.

**Complete degree-6 assembly is checked (2026-11-23).** One recording proves
20 actual original exclusions, transports 14 mirrors, and checks all commands
of `present6.v` (including 236 hubcaps and 21 explicit Reducible terminals).
Both checkers accept `excludedPositiveChargeArity(6)` under 430 fixed global
mathematical assumptions. No source/branch/computational instance is admitted.
The 41 selected quiz names use 34 distinct original/mirrored sources; the final
consumer queries 32 of them. Alternative quiz roots retain the original source.

**55,573,711 generated/raw exported steps / 886,259,371 bytes**, streamed to
both checkers without storing the certificate. Exporter: 137.86 CPU seconds,
1,066,120 KiB peak RSS, 7,376,508 slots. Checker CPU: 11.30 s / 9.64 s; checker
wall times include waiting for the generator. Full pipeline wall: 138.74 s.
Presentation: 34,275,078 calls; reflection: 229,898; remaining coloring/catalog:
21,068,735. Actual source-premise closure: 31,883 calls (included in presentation).
Report: `build/four-color/degree6-canonical-pipe/summary.json`.
Reproduce: `python3 prover/four-color/experiment/degree-replay.py --degree 6
--pipe --memory-mib 1536 --seconds 300 --output build/four-color/NEW-RUN`.
Optional full regression: `make check-four-color-degree6-assembly`.

Two integration gaps were fixed: recursive range plans now report sources from
both children (formerly cf004 was missing), and embedded source records carry
an explicit canonical-table encoding marker. Otherwise contraction-edge pairs
were mistaken for interval boxes and the same map acquired a different list
term in the presentation. No equality adapter or extra assumption was needed.
Catalog misses now report which source fields differ; this is diagnostic only.

`--pipe` has exact raw-proof hash parity with file export on the two-source/
two-mirror regression, and bounded failure/timeout tests. Current tests also
pass degree 5, presentation, scoped presentation and malformed scope/input
cases. `--shared-only` avoids duplicate cold runs; degree replay uses it by
default. Host proposals now have a `--search-seconds` deadline. Workspace: 2.3 GB.

The degree-6 next-consumer note is superseded by the uniform-bound milestone
above. Continue bounded presentations 7–11 and final assembly; keep the same
native families and measure costs before multiplying complete-root workloads.

**Complete degree-5 assembly is checked (2026-11-23).** One shared recording
proves actual cf001/cf002/cf005 exclusions, then checks the entire reference
presentation and discharges its source premises. Both checkers accept
`excludedPositiveChargeArity(5)`. The prefix contains 429 fixed mathematical
assumptions; no per-configuration or branch instance is admitted. Omitting cf005
is rejected. Contracts/costs:
[AssemblyContracts.md](AssemblyContracts.md#complete-degree-5--live-catalog-consumer).

**3,761,071 generated calls / 2,082,979 exported steps / 28,567,402 bytes**,
2.47 s exporter wall time, 426,400 KiB peak RSS, 741,477 slots. The actual
three-source premise closes in 660 calls. The shared exclusion-only recording
costs 2,869,388 / 1,444,435 / 19,465,991 bytes. Reports:
`build/four-color/degree5-live-checked/summary.json` and
`build/four-color/degree5-catalog-checked/summary.json`. Reproduce:
`python3 prover/four-color/experiment/degree-replay.py --degree 5
--output build/four-color/NEW-RUN`.

The earlier next consumer, degree 6, is now closed as described above.

Shared semantic recording is `flip-certificate --batch-exclusions`; optional
final argument is the complete scoped presentation. Its fixed prefix owns
shared schemas, preventing temporary retain/release from invalidating a later
graph's input. Presentation/hubcap safe-fold recurrences are now registered and
proved. The standalone and catalog paths share `presentation-proof.h`.
Verified regressions: complete degree-5 assembly and missing-source rejection;
shared coloring interfaces; actual/reflected source assembly and corrupt table
rejection; initial roots; hubcap, presentation and scoped presentation consumers;
ordinary structural/query/reindex laws; legacy hubcap and scoped consumers.
Small reports/logs remain under `build/four-color`; large generated inputs,
snapshots and certificates were deleted. Workspace: 2.3 GB.

Workflow lesson: exercising multiple semantic diagrams in one recording was
essential to expose borrowed-prefix theorem ownership, which separate fresh
runs missed. The native compiler also rejected previously unregistered safe
folds instead of silently unfolding their quantified bodies. Both gaps are now
covered by the end-to-end degree regression.

**Reflected exclusions are connected (2026-11-23).** `diagram-batch.py --reflect`
proves the original configuration's exclusion, checks the reflected permutation
tables and reversed ring, and concludes the reflected exclusion through one
fixed global reflection lemma. No coloring is rerun for the mirror. Both
checkers pass cf001/cf004/cf219; the prefix now has 415 fixed assumptions.
The catalog round-trip includes two distinct actual sources (original/mirror).
See [the exact contract and costs](AssemblyContracts.md#reflected-exclusions--checked-finite-transport).

cf219 raw: **11,947,587 generated / 11,947,593 exported / 164,499,147 bytes**,
an increase of 46,052 steps / 652,211 bytes over original exclusion. Reflection
itself uses 45,046 calls including 7,045 shared recipe-preparation calls;
source-premise closure is 26 calls. Reports:
`build/four-color/reflection-final/summary.json` (small compact runs) and
`build/four-color/reflection-cf219/summary.json`. Reproduce:
`python3 prover/four-color/experiment/diagram-batch.py --reflect --raw
--configurations cf219 --memory-mib 1536 --output build/four-color/NEW-RUN`.

The degree-5 shared-catalog integration proposed at this milestone is now
completed above, as are degree 6 and the uniform-degree assembly. Do not repeat
coloring for mirrored sources. Full bounded degrees 7–11 remain open.

**Live exclusion closes a discharging bound (2026-11-23).**
`diagram-batch.py --bound FILE` proves cf001's exclusion from its actual coloring
certificate, then supplies it to a real guarded-bound consumer. Both checkers
accept the resulting closed bound; cf004's exclusion is rejected for that same
source obligation. The isolated prefix has 417 fixed assumptions (414 from the
exclusion pipeline plus the consumer's three existing mathematical interfaces).
No concrete exclusion is added as an assumption.

The normal CLI run uses **3,101,517 generated calls / 1,798,630 exported steps /
24,617,460 bytes**, 2.07 s exporter wall time, 421,188 KiB peak RSS and 969,951
theorem slots. Bound generation accounts for 830,182 calls, including recipe
preparation; its actual exclusion lookup and final premise closure take 34 calls.
Report: `build/four-color/catalog-bound-live/summary.json`. Reproduction and
contracts: [AssemblyContracts.md](AssemblyContracts.md#supplying-actual-configuration-exclusions--first-consumer-checked).

`ExclusionCatalog` retains checked facts by exact source, exports a balanced
conjunction, and imports proved conjunctions without assumptions. The live test
round-trips one actual source; a duplicate conjunction tests recursive import
and zero-call duplicate insertion. Multiple distinct live sources remain to be
integrated. Prepared structural recipes and direct evaluator gates now retain
their definition roots across intervening SAT garbage collection. The test
explicitly forces collection before consuming the catalog.

Checked: structural/coloring assembly, guarded bounds, presentation roots,
cross-graph sharing, and diagram selection. Large artifacts were deleted after
checking; workspace is 2.3 GB.

**Actual configuration exclusion is checked (2026-11-23).**
`diagram-batch.py --exclude` now proves the existing `GB_EXCLUDED(D)` for the
actual source, consuming the live structural/encoding/Kempe/LRAT proofs.
One new fixed mathematical occurrence/contraction/palette interface retains all
three structural/encoding premises; no computed instance is admitted. Prefix:
414 mathematical assumptions. The exact formula and deferred proof argument
are in [AssemblyContracts.md](AssemblyContracts.md#diagram-to-exclusion--selected-input-refutation-implemented).
The unchanged exclusion definition is shared with guarded-bound consumers.

Both checkers pass cf001/cf004/cf219. Compact small cases:
cf001 2,269,875 generated / 1,079,582 exported / 14,364,229 bytes;
cf004 2,336,535 / 1,125,606 / 15,078,741 bytes.
cf219 raw: **11,901,535 generated / 11,901,541 steps / 163,846,936 bytes**,
5.42 s exporter wall time, 430,884 KiB peak RSS, 1,991,158 slots.
Relative to the previous raw semantic endpoint: +4,953 calls / +63,195 bytes.
Occurrence-premise application: 165 calls. Existential closure: 6,119 shared
lemma-preparation calls, 37 instantiation calls and 103 final logical calls.
No concrete graph is unfolded in that shared quantifier preparation.
Reports: `build/four-color/occurrence-checked/summary.json` and
`build/four-color/occurrence-cf219-profiled/summary.json`.
The latter instrumentation-only run has identical calls/steps/bytes to
`occurrence-cf219-raw`; both were independently checked and artifacts deleted.

Reproduce: `python3 prover/four-color/experiment/diagram-batch.py --exclude
--raw --configurations cf219 --memory-mib 1536 --output build/four-color/NEW-RUN`.
Regressions cover the earlier default/semantic modes, cross-graph fixed prefix,
changed graph/contraction/ring data, and existing reflected guarded-bound
consumers. No ordinary axioms, kernel or implementations were edited.

**Next:** populate the catalog with distinct configurations for scoped
presentation roots and safe-hub folds; preserve exact source identity.
Reflected-source transport is now checked above. Then complete degree presentations 6–11 and uniform-degree assembly
as in E3–E5. Indexed structural adaptation and cross-graph semantic sharing
remain efficiency/integration tasks; full catalog export remains a later gate.
Do not mistake the new individual exclusion theorem for full 4CT.

**Semantic candidate → compiled existential is checked (2026-11-23).**
`candidate-input.cpp` constructs the balanced bit witness from arbitrary color
data and proves `diagramColorCandidate((code,(contracts,order)),F) -> exists(P)`.
Every base clause and boundary descriptor is checked; no instance correspondence
is assumed. cf001/cf004/cf219 pass both checkers. The isolated prefix has eleven
fixed laws: the five semantic structural/palette laws, three existing bit-path
laws and three boundary-agreement laws. The latter are still mathematical
admissions, not new ordinary axioms.

cf219: 3,357,388 generated / 1,972,764 exported / 21,608,719 bytes, 2.17 s,
624,468 slots, 389,456 KiB peak RSS. Boundary compilation costs 2,213 calls;
packed-input preparation 46,214; witness packing 4,131; final closure 2,734.
Rounding the fixed candidate rather than traversing the entire CNF reduced
closure from 70,929 to 2,734 calls (including shared lemma preparation).
Reports: `build/four-color/semantic-input-results.json`, `candidate-input-before.json`.

`BitPathCompiler` compiles each closed descriptor once and reuses shared pair
readback. Two 4,096-leaf assignments take 24,578 instance calls (~3/read),
62,963 readback calls and 196,580 one-time path-preparation calls. Both checkers
cover 0..4096 leaves, arbitrary/repeated payloads and wrong-descriptor rejection.
Core closed-definition constancy is now shared with structural evaluation;
open terms are rejected and repeat requests emit no kernel calls.

**Live semantic exclusion is checked on cf001/cf004.** Set
`MICROMATH_DIAGRAM_SEMANTIC=1` on `flip-certificate --structure ...`, or use
`diagram-batch.py --semantic --configurations ...`. The driver constructs the
actual candidate witness and consumes the existing live Kempe/LRAT
`!exists(P)` theorem. Its final challenge is `!diagramColorCandidate(...)`,
not a conjunction of disconnected checks. Final assembly costs 42 calls.
cf001: 2,267,904 generated / 1,078,290 exported / 14,347,343 bytes;
cf004: 2,334,506 / 1,124,690 / 15,080,284. These include cold structural/library
preparation; they are not the incremental cost over the old interpreter-based
structural test. Report: `build/four-color/semantic-assembly-results.json`.
The prefix is 413 fixed mathematical assumptions (408 coloring/boundary +
5 structural/color/palette), with identical coloring fingerprints across graphs.
Concrete graph/contract mismatches are rejected. Default coloring-only mode
retains its 405-law inventory and passes selection/sharing regressions.

**cf219 full live semantic run also passes, using raw streaming.**
11,896,582 generated / 11,896,588 raw exported steps / 163,783,741 bytes;
5.67 s exporter wall time including setup (3.68 s recorded generation),
434,832 KiB peak RSS, 1,991,013 theorem slots. Each checker takes ~0.65 s.
Semantic conversion costs 199,650 calls; structural proof 2,212,656 (including
1,966,760 shared preparation); SAT replay 1,575,172. Final assembly is 42 calls.
Report: `build/four-color/semantic-live-cf219-raw/summary.json`.
Compact export hit the unchanged 1.5 GiB address-space cap while retaining the
proof for dependency pruning; that failure is recorded separately in
`build/four-color/semantic-live-cf219/`. Do not compare raw bytes directly with
the earlier dependency-pruned coloring-only certificate. No large artifacts
remain. Reproduce with `diagram-batch.py --semantic --raw --configurations cf219
--memory-mib 1536 --output build/four-color/NEW-RUN`.

The combined build exposed and fixed two named/expanded function boundaries
in graph/cardinal helpers and an order helper's assumption that toNat(X,X)
always has an application node. Fresh/continuation/reuse cardinal checks pass:
`build/proof-dev/4ct-semantic-cardinal-regression/report.json`. The new path
compiler now borrows permanent prefix laws rather than releasing their slots;
a destruction regression checks this explicitly.

The occurrence-to-exclusion consumer is now connected as described above.
The indexed structural adapter and cross-graph semantic compiler sharing remain
open; semantic exclusion alone is not catalog/presentation assembly.

**E2 packed-input compilation is implemented and independently checked.**
`prover/four-color/input-compiler.cpp` proves the exact equation
`let(pack(bits), P) = badProgram(round(bits))` for arbitrary bit functions.
The definitions-only input, interior/boundary tuples now share one balanced
layout. Readback visits each branch once; repeated leaves, unrounded objects,
uneven tuples, and functions depending on X/Y need no extra assumptions.
Native readback facts seed one shared substitution of the compiled program.

Context transport is prepared once using ordinary proved global laws. Runtime
body compilation uses native application templates; it does not unfold graph
semantics at each Boolean node. The same evaluator is wired into the existing
selected-input refutation, which still proves **!exists(P)** with the identical
405-admission inventory. No new experimental assumption was added.

cf219: **9,695,222 generated / 7,271,407 exported / 105,610,099 bytes**,
5.85 s generation, 1,242,032 KiB peak exporter RSS, 1,784,014 slots. Relative to
the preceding selected-input result: -111,213 calls / -82,409 steps /
-1,123,190 bytes. Input evaluation falls 136,771 -> 25,396 calls; preparation
27,119 -> 27,281; closure remains 77. SAT and native-observation counters are
unchanged. Report: `build/four-color/native-input-cf219/summary.json`; both
checkers passed; large temporary artifacts were deleted.

Synthetic compiler tests (4/5/7/32/100 vertices, two assignments each) pass both
checkers without experimental assumptions. The 100-vertex/599-clause fixture
costs 197,427 calls / 165,081 steps / 2,159,600 bytes. Its first generic-evaluation
implementation needed 905,761 / 597,041 / 7,844,662; it was replaced, not retained
as another backend. Context preparation is 57,062 calls; program preparation
105,056; two packed substitutions 3,392 readback + 31,878 substitution calls.
Standalone context preparation includes prerequisites already loaded by the
coloring pipeline. Reports: `build/four-color/input-compiler-results.json` and
`input-compiler-before.json`. The tests include empty clauses, incorrect bit
count and changed-leaf rejection. Raw/rounded tuple tests cover 0..4096 leaves.

**Semantic predicates and elimination rules are now implemented.**
`definitions/four-color/color-constraints.c` defines graphContractColoring on
(graph,contract edge set), paletteSeenBefore/palettePrefix/paletteNormal on the
actual vertex order, and diagramColorCandidate on (code,(contracts,order)).
Every color observation uses toColor(graphApply(data,vertex)); list/index inputs
use toList/toNat. The candidate retains valid code, proper trace and failed
semantic goodness, not merely a compiled SAT formula.

Ordinary proved reusable challenges:
- graph-contract-edge: an actual edge has equal colors iff contracted;
  fresh 9,211 calls / 6,955 steps / 64,192 bytes.
- palette-normal-prefix: palette order supplies the exact predecessor-color
  requirement at an in-range index; fresh 17,432 / 12,870 / 120,137 bytes.
- diagram-candidate-contract: extract contracted coloring; fresh
  756 / 472 / 4,246 bytes (continuation 101 / 85 / 769).
These are one-time library preparation, not per-edge application costs. Saved
result reuse is 6 calls / 4 steps. Fresh/continuation/reuse verification:
`build/proof-dev/color-constraints-final/report.json`. All 73 finitary challenges
pass both checkers, with no admissions; `build/four-color/color-constraints-regression.log`.

**Clamped colors now reach the exact SAT edge/contraction clauses.**
`color-bits.c` defines low/high bits and proves the four rounded signed-bit
conjunctions equal the four color predicates. The ordinary proofs establish
the four color cases and their mutual exclusion; no experimental assumption
is used. `color-edge-clauses` and `color-contract-clauses` then provide the
four inequality clauses and eight equality clauses. All 81 finitary challenges
pass both checkers. Fresh/continuation/reuse reports:
`build/proof-dev/color-clauses-verify/report.json`.

`prover/four-color/color-bits.h` prepares native templates for individual rows
once; instance application needs no lookup by name, unfolding or row extraction.
The concrete consumer test compares with `DiagramInput::from_bits`, including
arbitrary X/Y-dependent and repeated values, and rejects a changed clause sign.
Four/7/32/100-vertex tests pass both checkers. At 100 vertices / 1,188 clauses:
119,471 generated, 33,010 exported, 341,424 bytes, 0.020 s, 26,619 slots.
Preparation: 67,594 calls; instances: 30,492 (25.7/row); test-only conjunction
assembly: 21,384. Preparing rows once replaces the first batch/extract version's
184,062 generated / 74,938 exported / 749,635 bytes. Reports:
`build/four-color/color-clauses-results.json` and `color-clauses-before.json`.

**Actual graph edge/contraction premises are now connected.** The optional
semantic edge compiler in `experiment/structure-proof.cpp` reuses the checked
encoding conclusion and native structural table queries. It proves bounded
adjacency, unordered contraction membership and the actual vertex-name
readbacks, then specializes the ordinary color-to-clause templates. Every row
has the same graphContractColoring premise on the actual decoded graph and
encoded contraction set. No per-edge equality/inequality hypothesis remains.

One new fixed, graph-independent mathematical schema in the isolated prefix
expresses relabelling/color transport. Its premise explicitly includes the
structural check (needed for bounded contraction endpoints), encoding
conclusion and checked edge query. It is defined in `semantic-input.c`, not an
opaque computational claim. All queries are proved by the existing evaluator.
The suite has three admissions: the existing two soundness laws plus this
transport. Ordinary axioms are unchanged. The optional compiler currently uses
the non-indexed structural checker; an indexed-check adapter remains needed
before enabling it on that backend.

cf001/cf004/cf219 and reversed cf004 edges pass both checkers; non-edges are
rejected, and the admission inventory is identical across graphs. cf219's
49 edges yield all 200 edge/contraction clauses: 17,084 query/transport calls,
14,432 clause/assembly calls, plus 36,268 shared color-library preparation.
The full fresh isolated test, including structural preparation, is 3,225,129
generated / 1,879,715 exported / 19,100,600 bytes, about 2.1 s, 605,034 slots.
This is not a new full coloring-proof estimate. Report:
`build/four-color/semantic-edges-results.json`; reproduce
`make check-four-color-semantic-edges`. Temporary artifacts are deleted.

**The complete base-CNF compiler is now implemented and checked.**
`compile_semantic_input` in `prover/four-color/semantic-input.cpp` proves that
the actual contracted-coloring and palette-normal hypotheses imply exactly
`DiagramInput::from_bits(...).proper`. All one-hot, edge, contraction and
palette-prefix clauses retain the existing SAT order and right-associated OR
shape, then assemble into the actual balanced conjunction.

The seven one-hot templates use only two-bit Boolean reasoning: 13 instance
calls per row, no color-case arithmetic. `PaletteCompiler` uses two fixed,
defined interval interfaces in the optional experimental prefix, with every
concrete bound, successor, clamp and table read proved. Each vertex/color
observation is instantiated once, then reused across prefixes. This reduces
cf219 palette generation 69,123 -> 57,237 calls with identical export; it
removes work previously deduplicated during export, not certificate steps.
The interval laws and proof outlines are in [AssemblyContracts.md](AssemblyContracts.md).

cf219 (420 clauses): **3,302,073 generated / 1,927,732 exported / 20,885,258
bytes**, 2.07 s, 388,236 KiB peak RSS, 615,861 slots. This includes 3,157,297
structural/preparation calls, 39,544 color/one-hot preparation, 3,479 palette
preparation, 5,855 one-hot applications, 29,243 edges/contractions, 57,237
palette processing and 9,415 guard/conjunction assembly (3 remaining final
packaging calls). It is a fresh semantic-compiler test, **not a full coloring
certificate or a new total 4CT estimate**. All artifacts are deleted after
checking; report: `build/four-color/semantic-input-results.json`.

cf001/cf004/cf219 and cf004 with X/Y-dependent data pass both checkers. Deleting
a required palette literal is rejected. The isolated five-assumption inventory
is identical across graphs; existing edge-only tests still use three, and the
live selected-input coloring pipeline still uses its original 405. Structural
assembly and clause-template regressions pass. Workspace remains 2.2 GB.
Reproduce: `make -j2 check-four-color-semantic-input`.

Workflow: native application templates avoided an alias pitfall: the generic
node `Or(Not(X),Y)` is the definition of Impl, so a symbol-only equality folded
back into implication during substitution. Keeping Or as the native RHS
operator produces the exact SAT clause directly. Scoped constructor vocabularies
let the structural and mathematical compilers coexist without global leakage.

**Exact next consumer: descriptor/boundary correspondence for E2.** Prove descriptor readback
for diagramBitAt using the fixed interpreter
laws, reusing the native tuple facts (not host path distinctness). The new
`DiagramInputCompiler::pack` then supplies an explicit witness to P. Connect
this with the fixed generic occurrence/contraction/Kempe theorem and the already
proved !exists(P), to derive actual GB_EXCLUDED(D).

This is **not yet graph exclusion or complete E2**. There is no admitted
semantic-to-program equality. Only the needed semantic -> program implication
is required; clause completeness is unnecessary for contradiction. Keep the
actual code, contracts, vertex order and structural/encoding conditions explicit.
See [AssemblyContracts.md](AssemblyContracts.md).

Reproduce:

```
make -j2 check-four-color-bit-tuple check-four-color-input-compiler check-four-color-diagram-selection check-four-color-sharing
python3 prover/four-color/experiment/diagram-batch.py --configurations cf219 --separate-only --memory-mib 1536 --output build/four-color/NEW-NATIVE-INPUT
python3 tools/proof-dev.py four-color-finitary graph-contract-edge palette-normal-prefix diagram-candidate-contract --fragment finitary --mode verify --profile
```

## Earlier selected-input measurements (generic evaluator, now replaced)

Measurements for cf001/cf004, cold:
- cf001: 442,738 calls / 287,127 steps / 3,017,391 bytes.
- cf004: 479,907 calls / 306,279 steps / 4,059,690 bytes.
- New context preparation 26,426 calls; per-diagram witness evaluation
  35,392 / 47,049 calls; choice closing 74 calls.
- Combined: 559,742 calls / 361,150 steps / 4,803,076 bytes; second diagram's
  context preparation 29 calls. Reports: `build/four-color/selected-batch` and
  matched old-endpoint comparison `build/four-color/opaque-batch`.

Tests: selection regression rejects using the opaque proof against the
quantified dump; diagram suite tests uneven tuples, all input backends and
corrupt witnesses; real cf001/cf004 structural assembly and shared recording
pass both checkers. The legacy admitted-counts comparison now initializes the
lemma store/standard recipes needed by quantified closure, independently of
whether ordinary count proofs are requested.

Reproduce:

```
make -j2 check-four-color-diagram-selection check-four-color-sharing check-four-color-extension check-four-color-structure-assembly check-four-color-assembly
python3 prover/four-color/experiment/diagram-batch.py --configurations cf001 cf004 --memory-mib 1536 --output build/four-color/NEW-SELECTION
```

Matched cf219 test: 9,806,435 calls / 7,353,816 steps / 106,733,289 bytes,
6.51 s generation (9.15 s whole exporter), peak RSS 1,249,708 KiB. Relative
to the same pipeline's opaque endpoint: +164,171 calls / +120,981 steps /
+1,637,264 bytes (1.56%). Context preparation 27,119; predicate evaluation
136,771; choice closing 77. SAT replay costs 1,574,641 calls (246 fewer than the opaque comparison).
Reports: `build/four-color/selected-cf219-final/summary.json` and
`comparison.json`; both variants passed both checkers. No large artifact retained.

The first standalone cf219 selected-input certificate also passed. Its
redundant one-item batch rerun exceeded the 1.5 GiB exporter cap. The driver
now checkpoints each checked case's small report and supports `--separate-only`
so an isolated large case does not need a second recording. Temporary large
artifacts are deleted on success/failure. Do not raise caps to hide this limit.

## Presentation coverage from the preceding milestone

- Reference pinned at `c1d6b1cd5288bea4b067aac13cdde3c18dffe018`; all seven
  degree presentations parse (14,421 commands / 34,060 local bounds).
- Complete degree5 checked by both checkers: 2,164,258 generated /
  2,164,264 raw steps / 28,258,040 bytes. The defined initial-root check plus
  one fixed initial-part adequacy law removes root forcing, retaining the
  actual configuration exclusions. Report: `build/four-color/degree5-root-final`.
- Degree11 line223 subtree passed (6,188,678 raw steps / 89,084,866 bytes),
  still conditional on forcing/source exclusions. Whole degree11 exhausted
  the 1.5 GiB slot-allocation cap. Full root scaling remains open.
- Root/importer/scoped suites pass, including seven degrees and corrupted
  roots, scopes and transforms. `build/four-color/end-to-end-presentation-regression.log`.

## Completed structural baseline

**Readback is proved and wired into structural replay.** Inventory:
**184 = 182 ordinary + 0 conditional + 2 admitted**. The remaining admissions
are `structure-soundness` and `encoding-soundness`, both global mathematical
statements. No generated computational interface is admitted.

`bulk-readback` has its original exact consumer equation, arbitrary payloads,
and malformed-node behavior. The proof in `bulk-readback.c` uses:
- constructor/default laws from `bulk-recursion.c`;
- a three-case descendant-induction helper, explicitly handling malformed nodes;
- `bulk-list-valid` (plain cases, no unnecessary induction);
- `bulk-range-length` (rounded successful flag implies hi=lo+length);
- `bulk-readback-block` (readback inside arbitrary prefix and suffix).

Using the rounded flag matches ite's existing semantics and avoids proving
extra endpoint-typing/roundedness invariants. The final native equation is
unchanged. All binder manipulation and induction are global preparation;
generated tree certificates retain their existing short applications.

## Measurements and checks

cf219: **3,066,290 generated / 1,754,738 exported / 17,793,707 bytes**;
508,126 theorem slots; 1.98 s generation/export in this run. Relative to the
fork milestone: +96,955 fixed preparation calls; +53,932 exported steps;
+548,130 bytes. Evaluation stays 111,718 calls and encoding 28,853. All direct
recipe counters are unchanged except preparation (+5); runtime unfolding zero.
Report: `build/four-color/readback-cf219-3/summary.json`, both checkers pass.

Fresh readback: 581,504 generated / 377,299 exported / 3,746,773 bytes,
including prerequisites. Fresh, continuation and saved-result reuse pass:
`build/proof-dev/bulk-readback/report.json`. Reuse costs 6 calls / 4 steps.
The six isolated suites and raw lookup tests pass both checkers; the bulk
suite now proves all 11 equations without admissions.

The strengthened nine-result saved-state chain, all 70 finitary challenges,
six-shape structural/encoding tests and both assembly fixtures pass. The
general set-theory and 56-challenge list regressions also pass. Logs:
`build/four-color/readback-consumers-final.log`, `readback-regressions-final.log`
(set-theory section), and `readback-lists-regression.log`.

**Closure audit passed:** all 633 graphs, both checkers, no failures and one
identical two-admission inventory. Report:
`build/four-color/readback-final633/summary.json`; cost separation: `costs.json`.

The audit uses independent cold recordings: 1,938,070,386 generated calls,
1,105,313,892 exported steps and 11,205,691,633 cumulative bytes. It repeats
1,842,381,408 schema-preparation calls. The other generated calls total
95,688,978 (68,110,873 structural evaluation and 18,106,716 encoding). These
are not the size of a combined certificate sharing mathematical preparation.
Maximum slots: 545,691; peak generator RSS: 319,632 KiB. All dumps/proofs were
deleted after checking.

Latest checked continuation: `build/proof-dev/bulk-readback-chain/bulk-readback-theory.umd`.
Use `python3 tools/proof-dev.py latest four-color-finitary` if managed retention
subsequently moves the checkpoint.

## Reproduction and next consumer

The next execution plan is [EndToEndPlan.md](EndToEndPlan.md): E1 freezes
the exact consumers and reference inventory, then the pipeline closes full
presentation coverage and assembles experimental 4CT under fixed global laws.
Nontrivial mathematical proofs are deferred; no finite instance is admitted.
Finish the complete pipeline with bounded local fixtures first. Full catalog
export/replay is deferred to a server or measured streaming run; see the plan’s
resource staging. Neither full computation nor hard mathematics is the next task.

```
python3 tools/proof-dev.py four-color-finitary bulk-readback --fragment finitary --mode verify --profile
python3 tests/test-four-color-structural-laws.py
python3 prover/four-color/experiment/structure-survey.py --jobs 4 --output build/four-color/NEW-CATALOG
```

The computational structural goal is complete. Structural mathematics
remaining is proving the two global
soundness interfaces. This is not completion of coloring/reducibility or of
presentation unavoidability; those retain their separate obligations.

## Representation and reuse

The v2 bulk rule uses X=(node,valuation), with Y binding one algebra argument.
All three fields are bodies; ctxKeep rebases Y across graph/node binders.
`four_color_bulk_fact` uses the ordinary finitary theorem metadata identifiers.

Prepare prerequisites before local fold scopes. Keep bulkFold (binder mask2),
its specialized interpreters, list operations and arithmetic named during
transport. The readback block pairs prefix/suffix in one quantifier. Case
analysis does not assume opaque pair eta or exhaustive constructor coverage.

Graph and recursion recipe composition now align the actual stored premise
with a checked equality: saved recipes may use named function/domain views
while callers inspect their expanded fields. Match after lazy preparation.
The singleton-value list proof uses the same consumer discipline. Descendant
membership transport likewise aligns named versus expanded Kuratowski pairs.
The saved solution→agreement→fork→list→length→readback chain tests this order.

Workspace remains about 2.2 GB. Catalog workers immediately delete certificates
and snapshots; only compact reports remain.

## Reusable interfaces and pitfalls

- `range-query-proofs.c`: named `lemma.fourcolor.range.query-prefix.v1`,
  `.extrema-exterior.v1`, `.extrema-order.v1`, `.join-interval.v1`, and the two
  final native consumer equations. The prefix data X is explicitly
  pair(word,query); no pair eta is assumed.
- `four_color_range_prefix_view` shares the adjacent fold's predecessor,
  nonempty-length and value proof in `summary-laws.c`. It returns the natural
  prefix index, its ordinal successor=length, and exact raw fold value.
- `four_color_range_prefix_normalized` supplies actual normalized-extrema
  evidence. It does not imply sortedness or that an invalid entry is natural.
- The two min/max selector comparisons need natural operands; queries remain
  arbitrary. Lower bounds and upper bounds imply interval consistency and,
  through weak-order antisymmetry, the equal-extrema conclusion.
- Keep recursion, range/leaf/join, counters, indexed access, natural normalization
  and lengths folded. Align weak-order conclusions before disjunction cases:
  scalar selection aliases may have simplified during conditional transport.
- All observations of potentially unrounded flags are Eq(round(value),True).
  Rebase stored binder bodies with ctxKeep; lift already computed values whole.
- Ordinary count/summary, list decomposition, bit-order and recipe interfaces
  are recorded in [StructuralLaws.md](StructuralLaws.md).
- `UM4CT_PROFILE_SCHEMAS=1` emits PREFIX.schema-profile.log; sum named exclusive
  costs, not overlapping inclusive costs. Preparation is not graph evaluation.


## Archived continuation, 2026-11-24

The following is a historical snapshot, including superseded trial directions.
Use Current.md for the active obligation and latest status.

# Four-color continuation

**Goal:** prove the unchanged `four-color` challenge end to end, relative only
to fixed mathematical interfaces, with every finite computation certified.
Hard mathematical proofs remain deferred. The full all-catalog/final replay is
**not yet checked**. Follow [EndToEndPlan.md](EndToEndPlan.md),
[AssemblyContracts.md](AssemblyContracts.md), and [FinalAssembly.md](FinalAssembly.md).
Detailed measurements and rejected experiments belong in FinalAssembly/History,
not repeated here. Reports below are in `build/four-color/`.

Do not change kernel, ordinary axioms, implementations or Mathematics.md.
Use named scripts rather than complicated inline Python; avoid unnecessary
permission questions. Workspace is about **2.5 GB** after interrupted-run cleanup;
keep it below 5 GB. Large certificates stream to both checkers and are removed.

## Current redesign milestone

**Latest checked change:** `UM4CT_SPARSE_SUBSETS=1` compiles positive source
containment once per aligned source, leaving the queried root free. Universal
runs share proved templates. Querying another root consumes only its actual
coordinate premises. The failed indexed compiler was removed; the retained
implementation adds **no assumptions**, and its challenge dump is byte-identical
to the control. See [source containment](ScalarCounts.md#compiled-source-containment).

Six distinct degree-7 roots, all required by one challenge:
1,920,955 -> 1,919,566 generated; 651,702 -> 649,039 exported;
6,626,810 -> 6,599,837 bytes; 440,267 -> 435,955 slots.
Four source templates serve fourteen queries, ten by reuse. This is a small
complete-cost saving, **not the requested profound reduction or the 10% goal**.
Keep this option experimental. `sparse-subset-regression.json` checks the
comparison and reuse after destroying the first evaluator; the ten positive
fixtures and three rejection cases pass in `sparse-subset-final-check.json`.
All positive certificates pass both checkers. Reproduce the focused test with
`make check-four-color-source-containment`; it needs no external archive.

**Next obligation:** signed bounds whose source contribution changes below a
split. Merely giving each branch a different target upper bound is unsound:
the common conclusion must keep target and source counts together. The proposed
interface is one fixed sum of target indicators and complemented source
indicators. For `t=#targets fitting`, `s=#sources fitting`, `m=#sources`,
`t+negative <= s+positive` is equivalent to
`t+(m-s) <= m+positive-negative` when the RHS numeral is nonnegative.
Keep this same expression and free observation through all branches; a proved
positive source fit zeroes its complemented indicator. Use prepared sum/group
bounds and the existing guard merge, not a new per-branch table interpretation.
Prepare/check the complement-count identity and final witness interface once.
First test degree-7 cap 2 / bound 4, under the unchanged small-run limits; do not
run a degree/catalog replay. This interface is a plan, **not implemented**.

**Latest trial (2026-11-24):** keep the observation as free `Y` throughout
count proofs; instantiate the chosen witness only at final closure.
`UM4CT_PARAMETRIC_COUNTS=1` retains root pruning, shares actual table/count/
deficit theorems, and prepares group geometry only when its bound is consumed.
The failed full-model partition compiler and its two additional schemas have
been removed. The retained change introduces no additional mathematical schema.
Details and rejected variants: [ScalarCounts.md](ScalarCounts.md#free-observation-count-proofs).

Six distinct roots, one joint challenge requiring all six results:
2,355,566 -> 2,352,823 generated; 1,595,439 -> 1,594,269 exported;
18,694,584 -> 18,684,292 bytes; 828,259 -> 827,627 slots.
Reports: `model-band-six-control.json`, `parametric-lazy-six.json`.
This is a useful sharing interface, **not a significant total reduction**.
Cold individual fixtures add about 140–235 exported steps; keep it opt-in.
All nine positive fixtures and both rejection cases pass in
`parametric-final-check.json`, including evaluator destruction/reuse, empty
tables and coordinate covers. Both independent checkers ran on positive cases.

**Next cost obligation:** move beyond optimizing this small count sample.
The six-root report spends 400,427 calls in map validation (360,161 checking
six new source graphs, 25,776 on quizzes), 129,064 importing the shared target
table, and 34,338 in tally including deferred geometry. These overlap with
their subcounters. Shared source/catalog work must be charged once, but it must
not simply be deleted from the complete budget. The archived plans contain
34,060 bounds / 541,270 search nodes; 23,636 bounds have source terms. The new
scalar path is not yet a checked replacement for those signed bounds.
`plan-count-census.json` is a cheap host census, **not a proof-cost estimate**.
Continue redesigning the actual repeated consumers; no necessity argument or
full 10% result has been established. No degree/catalog replay is authorized by
these samples. The attempted eleven-case probe hit the unchanged 32 MiB file
cap; its temporary outputs were automatically removed. Workspace remains 2.6 GB.

Add `UM4CT_PARAMETRIC_COUNTS=1` to the bounded test command below to reproduce
the new path. Cross-hubcap joint probes now accept `--also-case CAP:BOUND`;
unlike priming, this requires each requested conclusion in the final challenge.

**Next signed consumer, now selected and tested:** `UM4CT_ROOT_CREDIT=1`
certifies source contributions already forced at the root, increases the target
allowance by that proved credit, and closes with the existing signed-arithmetic
law. No new mathematical interface is admitted. Actual degree-7 cap 0 / bound 1
has allowance -2, two forced sources and no remaining targets; both checkers
accept it. `scalar-degree7-bound1.txt` is an 887-byte regression. A raised
negative allowance is rejected. `root-credit-final-check.json` passes ten
positive fixtures and three rejection cases. This is NOT general signed-bound
coverage: source contributions first forced below a split are not yet handled.

The preceding efficiency target was its **positive source containment**:
two `localSubset(root, alignedSource)` proofs cost **5,598 calls**, their lower
count closures **90**, all source-credit work **5,961**, final signed arithmetic
**49**. `root-credit-containment.json` isolates the subset calls, with identical
total steps/bytes to `root-credit-negative.json` (1,899,878 generated / 631,052
exported / 6,411,990 bytes / 419,917 slots / 1.39s). Source/target table import is
separate, 108,110 / 25,560 calls; root pruning is 12,285. These are cold costs.
The host witness lists only 14 constrained coordinates in each source; most
are the same `(5,0)` baseline. Direct range witnesses themselves are cheap;
the subset consumer still traverses/materializes the right-hand aligned box.
The compiled interface above now avoids reconstructing it at each root. Cold
source materialization remains shared preparation, included in the measurements.
This was avoidable interface overhead, not a necessary case-split lower bound.

The guarded scalar compiler now closes **original archived bound 4**, which
needs case splits and five configuration matches. The earlier scalar compiler
already closes roots 5/6 without case splitting. Both checkers pass. The new
path keeps one sum through all branches, prunes only once at the root, groups
mutually incompatible patterns, hoists reusable bounds to their earliest guard,
and returns zero witnesses directly in the count consumer's native form. When
one empty group suffices, branches prove only that group is empty and apply a
shared group-deficit theorem; they no longer reassemble the entire count bound.
No concrete instance is admitted. See [ScalarCounts.md](ScalarCounts.md).

This is **not yet an acceptable full-cost redesign**. The measured savings are
modest in the complete certificate, and no necessary lower bound
has been found. The 10% goal remains active. Do not run a degree/catalog job.
`UM4CT_GUARDED_SCALAR=1` stays opt-in; root-only `--scalar` remains cheaper
where its single-cover proof suffices. Signed/negative-allowance coverage is
not implemented in the new path.

The latest report is `build/four-color/block-final-check.json`:

```
make -j2 build/four-color/guarded-bound-certificate
UM4CT_INTERVAL_FACTS=1 UM4CT_QUIZ_KEYS=1 UM4CT_PREDICATE_GUARDS=1 UM4CT_RUN_BOXES=1 UM4CT_ROOT_FACTS=1 \
UM4CT_BLOCK_PRUNING=1 UM4CT_MODEL_GEOMETRY=1 UM4CT_SEPARATION_TREES=1 UM4CT_REFLEXIVE_BOXES=1 \
  python3 tests/test-four-color-guarded-scalar.py
```

It checks original and sparsified bound 4, root-only bound 5, evaluator destruction
and reuse, a coordinate cover with a shared child DAG, and rejection of a wrong
bound. It also checks direct interval readback against the original raw lookup
on empty/unequal boxes, padding, rotations and out-of-range indices. Fixtures
are committed-size small inputs; no archive is needed. Older
scalar-bound and scalar-count tests pass as well. All dumps/proofs are removed;
workspace is 2.6GB. Fixed geometry witnesses are shared in the existing bounded
source store; fixed Boolean schemas are retrieved as actual named theorems.

**Latest measured redesign:** sparse bound 4 now uses 17,143 leaf-count calls,
53 zero witnesses and four shared group-deficit proofs. Folded interval
consequences reduce five intersection witnesses 8,817 -> 6,335 calls. Shared
parent/face key lists remove repeated quiz-row counting. Full cold output is
2,306,562 generated / 1,547,976 exported / 17,688,873 bytes / 788,800 slots,
versus 2,327,667 / 1,570,462 / 17,941,093 before these two changes. Eight positive
fixtures pass both checkers; malformed quiz roots and a wrong count bound fail.
The edge diagnostics compare 588 interval queries and 24 key-list count queries
with their original definitions. Default/control tests also pass. No expensive
degree/catalog job was run; workspace remains 2.6 GB.

With **distinct bound 0** prepared first, adding quiz keys reduces bound 4 from
427,248 to 408,219 generated calls. Same-input reuse is 70,345 and must not be
extrapolated to other bounds. Detailed scope, fixed schema inventory and rejected
experiments are in [ScalarCounts.md](ScalarCounts.md). Final retained binary
replays `folded-queries-final.json`, SHA256
`5306f451ca56d8d2cd9950759f24ec24cae4b96bde460cedbe1023b9ca477e94`.

**New opt-in consumer implemented:** direct Boolean branch guards, native
positive/negative consequences, and deletion-minimal sufficient positive support
for exclusion witnesses. Root `localStateAllows` and the final endpoint are
unchanged. Ten fixed mathematical schemas remain admitted; no finite witness
is admitted. Boolean preparation costs 134 calls. Padded containment already
handles a longer excluded box, so its width premise was redundant and removed.
The original-definition diagnostics test this, including nonvacuous cases.
Distinct root 0 exposed an impossible-leaf equation orientation bug, now fixed
and covered by `scalar-bound0.txt`. Nine positive fixtures and two corrupt inputs
pass the suite (both checkers for positive cases).

Bound 4: splits 4,430 -> 441 calls; total 2,301,808 generated / 1,546,362 exported
/ 17,701,776 bytes. This saves steps but slightly increases cold bytes against
folded queries. Distinct 0->4 continuation: 408,219 -> 405,309 calls and
20,998,843 -> 20,976,227 bytes. No full-catalog extrapolation is justified.
The new branch representation is useful but **not the needed cost reduction**.
See ScalarCounts.md for comparisons and the rejected shared conjunction-path
experiment (saved 90 calls but added 648 exported steps; removed).

**Current measured direction:** shared geometric blocks. Root assembly now uses
box reflexivity for identical kernel nodes (one measured 50-cell scan fell to
63 calls). Root filtering can discard an entire target-table subtree using its
checked coordinate band; separation trees replace large pairwise group conflict
sets, retaining cheap pair proofs in small blocks. Ordinary `localTableWithin`
defines the new band property. Seven additional fixed schemas in the isolated
experiment, no generated admissions (151 admitted / 190 proved total).
The final two-bound challenge requires BOTH original roots 0 and 4:
2,584,634 -> 2,581,511 generated, 1,816,888 -> 1,812,081 exported,
24,209,525 -> 24,169,977 bytes. Nine positive fixtures pass both checkers, including
band edge cases and nonidentical box comparison; corrupt inputs remain rejected.
Reports: `separation-batch-control.json`, `block-final-batch.json`.
These small total savings do not meet the goal; cold prefix/source work dominates
this sample and must be distinguished from repeated bound work.

**Previous proposed consumer (now tested; see the latest trial above):** compile reusable geometry/count summaries for the
original target models, rather than reconstructing groups for every pruned root.
The bounded host census of ALL degree-10 input finds 2,293 bounds, 64 source
graphs, 78 quizzes, 43 target models, but 2,280 distinct rotated root problems.
Whole-bound caching is not the solution. The 315,107-call map component in the
old distinct 0->4 profile was 273,225 for four new graphs, 30,384 quiz preparation,
and remaining placement/assembly work; do not multiply graph costs by bounds.
Block-band preparation is still 8,201 calls for its first 49-target subtree;
on another distinct bound in the same model a block costs 1,182. Preserve these
preparation/application distinctions, and compare challenges requiring every
sampled conclusion (`--also-bound`), not only a final result after priming.
No expensive degree/catalog proof run is justified yet. Direct guards reject
incompatible Boolean paths to the exact same state; no silent interpreter fallback.

**Direct run constructors now checked:** `UM4CT_RUN_BOXES=1` builds wildcard
interval runs directly with the existing ordinary `localUniversalPrefix`, avoiding
dense-to-prefix conversion proofs. Four fixed readback equations; total 144
admitted / 190 proved schemas. Sparse bound 4 improves 2,301,808 -> 2,294,745
generated, 1,546,362 -> 1,540,146 exported, 17,701,776 -> 17,356,640 bytes.
Five subset witnesses improve 4,335 -> 2,985 calls. Distinct 0->4 improves
405,309 -> 398,522 calls and 20,976,227 -> 20,546,972 bytes. The data is identical
after decoding, but its constructor terms change. All nine fixtures pass both
checkers, plus corrupt-input rejection and run/cons readback diagnostics.
Disabled control is byte-identical (`run-boxes-control.json`). Workspace 2.6 GB.

The host-only coordinate diagnostic finds **35** obligations in the five
exclusions: 14 need the target alone; 21 need the target plus one original
positive box; none needs two. Thus whole-positive-box construction is avoidable
on this sample. ScalarCounts.md now records exact proposed offset-fit/coordinate
consumer contracts. The resulting experiment has now been **rejected and removed**.
Root-fact sharing from that investigation is retained behind `UM4CT_ROOT_FACTS`:
sparse bound 4 uses 2,294,104 generated / 1,539,694 exported / 17,347,617 bytes;
distinct 0->4 uses 397,881 continuation calls / 20,540,726 bytes. Nine positive
fixtures pass both checkers and the two corrupt-input checks still fail.
These are small savings, not the required redesign. This does not establish
the all-catalog 10% goal or justify a full expensive run.

Do not revive the discarded fixed-box predicate compiler: compilation did not
amortize on distinct bounds. A free-observation experiment also added exported
steps and found no cross-bound sharing in 0/4, so it was removed. A generic
cache or common variable is not a replacement for changing the consumer.
The general count-tree path remains necessary when more than one missing group
is required; `UM4CT_FULL_GROUP_SUMS=1` selects it for matched comparisons.

Keep cold source/table import separate: table import costs 128,940 but drops to
46 on same-input continuation (3,138 on the earlier distinct root). Match/source
import is 384,926 cold here but about 715 warm. Do not multiply those cold costs
by all 2,293 bounds. The original archive has dense quiz witnesses; the probe's
explicit `--compact-matches` regenerates sparse witnesses and checks them,
preserving the charge data and source configurations. Merely setting the runtime
sparse flag does not alter archived witnesses. All comparisons distinguish these
inputs. Detailed costs and rejected guarded versions are in ScalarCounts.md.

## Exact next obligation and resource restriction

The efficiency target is **all non-coloring computational work at most 10% of
the coloring certificate**, including shared preparation once. The current
validator architecture is far over this budget. The user clarified that this
is not a guaranteed bound: report specific unavoidable expensive reasoning if
found, rather than treating implementation overhead as a lower bound.
The direct semantic-bound generator now exists; see
[SemanticBounds.md](SemanticBounds.md). It proves arithmetic, target splits,
coordinate splits and configuration-exclusion leaves and is wired into
presentation/combined replay behind `UM4CT_SEMANTIC_BOUNDS=1`.
Small comparisons pass both checkers; the full-catalog target is not established.
The checked 79-node local bound now drops **3,296,733 -> 2,261,747 exported
steps**, **4,022,472 -> 3,021,772 generated calls**, and **45,919,886 ->
31,228,135 bytes**. This includes cold preparation and 15 source structures.
All source facts are actual kernel theorems shared across evaluator lifetimes.
The new witness producer retains only 152 constrained match coordinates out of
910 slots; this changes witnesses, not the bound or its configuration sources.
Details and intermediate comparisons are in SemanticBounds.md.

Implemented opt-in layers: `UM4CT_LAZY_BOXES`, `UM4CT_RESIDUAL_COUNTS`,
`UM4CT_SYMBOLIC_STATES`, `UM4CT_SPARSE_MATCHES`,
`UM4CT_SHARED_EMPTY_CONSTRAINTS`, `UM4CT_SKIP_CONSTRAINT_RUNS`,
`UM4CT_EXCLUDED_TARGETS` (all set to 1).
Fused table construction removes empty/skewed mapping overhead. Residual count
equivalences preserve multiplicities and filter only surviving targets.
Symbolic states construct both children from the actual parent term, keeping
intersections folded. Direct offset constraints avoid the indexed containment
fallback. Sparse match witnesses retain only actual quiz reads. Old archived
inputs need regeneration to benefit from the last change.

The earlier equality-transport diagnosis was wrong: 45 transports cost only
170 calls. Materializing their operands cost 44,643. Symbolic states remove
that materialization; 36 intersection refinements now cost 681 calls. The first
symbolic trial regressed through indexed containment and was repaired before
retention. This was avoidable overhead, not necessary mathematics.

Merged DAGs now have certified narrower-state transport, including extra
exclusions; separate range/exclusion fixtures exercise it. Universal constraint
suffixes have reusable derived laws; internal runs use a shared prefix readback
and one skip equation. Known configuration exclusions now eliminate 26 of the
sample's 36 target splits before visiting their impossible child. Zero-count
facts are proved at the earliest applicable ancestor and transported, rather
than reproved under each intersection. Complete checked quiz matches are shared
across evaluators as well as source quizzes/graphs.

**Previous interpreter diagnostic:** remaining constraint work and presentation/
degree consumers and preparation. A repeated 79-node bound after destroying its
evaluator costs **115,228 calls**, including **86,499 evaluation calls**, versus
167,511 / 139,486 before these changes. Remaining costs include 27,763 for 25
intersection-in-exclusion witnesses, 15,547 for 109 disjointness witnesses,
11,965 for six exclusion leaves, and 9,406 for four positive containments.
Map/match evidence was 1,480 on that earlier repeat. This is a lifetime diagnostic,
not an estimate for distinct bounds. Reports: `semantic-pruned-last.json` and
`semantic-pruned-cold-last.json` (standalone fresh proof with identical steps/bytes).

The static-disjointness/required-constraint experiment was tested and removed:
it helped a repeat but made the first exported proof larger. Do not revive it
without a distinct-bound benefit. The untrusted diagnostic
`experiment/analyze-charge-cancellation.py` measures possible signed-term
matching; the 79-node root has only three cancellations and remains unclosed,
so that alone is not a demonstrated large reduction. Its useful finding was
21 target intersections already covered by configuration exclusions; that is
now connected to checked pruning. No host classification is proof evidence.
The archived degree-10 plan contains **2,293 bounds / 46,557 search nodes**;
all 2,293 bounds are source-free. This census reads the small plan, not a proof.
Thus the 79-node regression with 80 source terms is not representative of
that full-degree bottleneck. Concentrate the next redesign on direct at-most
proofs for overlapping target patterns, not signed source/target cancellation.
The first archived degree-10 hubcap has nine source-free bounds. A bounded
host-only incompatibility-grouping probe closes two directly (16/14 pairwise
exclusions instead of 23/19 search nodes); the other seven are still one or two
over their allowance with greedy grouping. See `exclusive-groups-degree10-first.json`.
Investigate direct at-most/count bounds here, rather than assuming a signed
cancellation method will help source-free instances. No new proof interface for
this grouping is implemented, and the greedy result is not a lower bound.
`experiment/bound-sat-probe.py` tested an exact interval/at-least encoding on
those nine bounds, with both Micromath checkers for the propositional portion.
Even after root simplification, that portion alone costs 18,485–110,340 exported
steps per bound. The interval/count bridge is **not implemented or included**;
do not call this an end-to-end bound proof or integrate it assuming it meets
the budget. Reports: `bound-sat-degree10-{first,simplified}.json`. This rules out
the naive sequential-counter SAT encoding as an already adequate solution,
not SAT in general or a mathematical lower bound. Consider a native at-most
certificate / shared count-expression representation before new replay runs.
Do not reintroduce validator scans or justify cost by existing implementation.
The all-catalog 10% target remains unestablished; no unavoidable lower bound
has been shown, and no expensive run is justified yet.
Source facts are kernel theorems, not host validity flags.
Reproduction: `make check-four-color-semantic-bound` runs only bounded small
comparisons and negative tests; the optional bounded 79-node command is in
SemanticBounds.md. All proof artifacts are removed after both checks.
`make check-four-color-shared-source` tests the real coloring/bound handoff;
`python3 tests/test-four-color-shared-source.py --compare` includes its control.
`make check-four-color-symbolic-bounds` exercises the new views/states/counts,
negative cases, different-bound reuse, actual coloring consumer, and eleven
sparse quiz fixtures (including inner roots, rotations and LL/RR), rejecting
15 quiz mutations. Both checkers pass. The optional depth guard
and witness-only debugger command are documented in SemanticBounds.md.
Latest verification: the complete bounded semantic target and actual cf001
sharing/control integration passed both checkers. The broader legacy guarded
regression reached its external 40-second cap without completing; it is not
reported as passed, and its temporary directory was removed. The new pruning,
unconstrained runs and merged-state fixtures also pass the complete symbolic
target (`semantic-pruning-suite.log`), including distinct-bound reuse and eleven
quiz fixtures / 15 rejected mutations. Full source-cap
and final-live suites were not rerun. The additional fixed checked-source
schema is reflected in their admission inventories; no finite fact was added.
`experiment/proof-cost-budget.py` audits exclusive costs in completed reports;
its threshold/rejection tests do not run proofs. Raw reports admit a step
partition; pruned reports currently give only a generated-call partition.

**User instruction: do not run expensive jobs.** Work on proof-step efficiency
using small bounded examples. Do not restart complete higher-degree or catalog
replays. Both formerly live jobs below were stopped by the user; tool handles
confirmed terminal exit, and their temporary directories were removed. No
expensive jobs remain active.

After meeting the efficiency gate, complete higher-degree presentation coverage,
then the all-catalog/final run.
Actual exclusions → reflections → uniform degree cap → seven degree roots →
the original geometric challenge are wired. No computational instance is an
axiom. Conditional integration checks interfaces, not the unconditional theorem.

The old complete conditional degree-7 run (session 7775) **hit its 10,800-second
deadline**. It is terminal, not a passed proof: last progress was 1,681,402,935
calls and 30,335,299,584 bytes had streamed. Both checkers were stopped with the
producer; no complete certificate or final theorem was obtained. All large
temporary files were removed. `degree7-complete-collection/stream-resources.json`
records failure and resources (1,905,432 KiB exporter RSS).

**Stopped run:** session **19795**, complete conditional degree 7, output
`degree7-normalized-stream`. Started after the normalized-query regressions and
actual final-path fixture passed. It streams to both checkers, with a 7,200 s
deadline and 2,560 MiB limit per process, using the archived input and
`presentation-candidate`; `UM4CT_COLLECT_TEMPORARIES` and
`UM4CT_TRACE_COMPONENTS` were enabled. It stopped with exporter signal 15 after
2,694 seconds and 8,269,262,848 partial streamed bytes. It is not a checked root.

**Second stopped run:** session **87663**, complete conditional degree 8, output
`degree8-incremental-stream`, driver log `degree8-incremental-driver.log`.
It uses current `presentation-certificate`, the same collection/trace options,
7,200-second deadline and 2,560 MiB per-process memory limit. Its archived input
expands to 462,531,661 bytes. Both certificates stream; no proof files are kept.
It stopped with exporter signal 15 after 1,536 seconds and 11,860,000,768 partial
streamed bytes. Neither checker accepted a completed proof. Both runs concerned
presentation roots with configuration exclusions explicit, not closed 4CT.

The stopped degree-7 binary predates incremental cache trimming; degree 8 used
that optimization. Matched complete conditional degree-6 runs retain exactly
**37,592,345 calls / 37,592,351 raw steps / 1,207,713 slots**, while exporter CPU
falls **116.33 → 63.04 seconds** and RSS changes **217,132 → 225,128 KiB**.
Both checkers pass. Reports: `incremental-trim-degree6-{before,after}`; the
control uses `UM4CT_FULL_CACHE_TRIM=1`. This saves host work, not kernel steps.
An exhaustive retention-policy check also passes complete degree 5
(`incremental-trim-degree5-verified`), as do presentation regressions, prefix
reload and the actual final-path fixture (`incremental-trim-integration.log`).
See NativeConsumers.md for the bounded journal and fallback rules.

Additional consumer regressions pass with `UM4CT_VERIFY_CACHE_TRIM=1`:
183 typed-split ground cases (17 invalid cases rejected), scoped presentations
(32 bad scopes/transforms and two warmed-cache corrupt batches rejected), and
guarded bounds (20 corrupt witnesses, wrong reflection source and dropped
exclusion premise rejected). Both checkers are exercised. Log:
`incremental-trim-consumer-tests.log`. No new assumptions were added.

Coloring export now releases its private decomposition, truth-closing and block
recipe caches after each graph. Shared scan/flip libraries keep their own
references. On the actual nine-graph final fixture, 135,247 private slots are
released; peak slots fall 2,712,759 → 2,563,694, calls/raw steps
14,764,414 → 14,763,362 and bytes 203,218,020 → 202,635,762. The challenge hash
is unchanged; both checkers and separately prepared prefix reload pass.
Reports: `private-recipes-{before,after}.json`; tests:
`private-recipes-{sharing,final,flips}.log`. These changes are in the coloring
exporter and do not affect the two live presentation-only runs.
New streaming runs also write a small, atomically replaced progress report with
partial bytes, deadline and per-child memory. Running reports are explicitly
not checked proofs. Both current jobs predate this instrumentation. Startup
failure/timeout and successful-stream tests pass (`stream-progress-tests.log`).

The next coverage target remains complete degree 7. The normalized-index
optimization now passes complete conditional degree 6: **37,592,345 calls /
37,592,351 raw steps / 526,704,293 bytes**, 103.59 CPU seconds, 218,584 KiB RSS,
1,207,713 slots. Previous implementation: 38,509,667 calls / 540,132,495 bytes,
79.88 CPU seconds; do not claim a speed improvement from that comparison.
Same new binary/input with `UM4CT_PREFIX_INDEX_COUNTS=1`: 37,997,993 calls /
532,384,276 bytes, 108.77 CPU seconds. Auxiliary compiled definitions differ
between modes, so snapshot hashes differ; mathematical interfaces are identical.

```sh
UM4CT_COLLECT_TEMPORARIES=1 UM4CT_PROOF_SECONDS=600 \
python3 prover/four-color/experiment/presentation-replay.py --degree 6 \
  --from-plan build/four-color/degree6-archive --pipe \
  --binary build/four-color/presentation-certificate \
  --output build/four-color/normalized-index-degree6-NEW
```

Reports: `normalized-index-slim-degree6-{v3,control}/summary.json`. Latest
integration (`normalized-index-integration.log`) passes prefix reload and the
actual final-path fixture: **14,764,414 calls/raw steps / 203,222,544 bytes**,
8.43 CPU seconds, 500,620 KiB RSS, **445 fixed assumptions**. This includes one
new input-independent count/map equation; no concrete queries are admitted.
`normalized-index-tests.log` passes guarded bounds, presentation/scoped/root
and typed-split tests, including corrupt/warm-cache cases and the original
recurrence comparisons on duplicated, unordered and padded index queries.
Missing degrees remain explicit. Full roots 7–9 and the full coloring catalog/
final replay remain open; do not infer them from samples.

The user's priority remains exact prepared interfaces and direct algorithms.
Normalized index queries now reuse ordinary membership/range facts through one
fixed count/map equation. Natural-key map constructor laws are derived once;
zero-count expressions are compiled to absence once, and query/range facts
survive row checkpoints within a bounded cache. The representative bound drops
4,400,700 → 4,022,472 calls, including extra preparation. The first version
regressed by eagerly importing the whole sorted/permutation library; it is now
restricted to explicit `UM4CT_SORTED_INDEX_COUNTS` comparison mode. Do not
restore that eager theory preparation. See NativeConsumers.md for the full cost
comparison and malformed/prefix/duplicate-query diagnostics.

## Checked milestones

- Structural/encoding catalog: all 633 relative to two global semantic laws.
- **Closed degrees 5, 6, 10, 11** and uniform degree cap: actual coloring source
  proofs, both checkers. Source exclusions do not remain hypotheses here.
- Latest closed degree 10 (session 94429 completed): **1,088,660,130 generated/raw
  steps / 19,989,936,673 streamed bytes**, 2,025.78 exporter CPU seconds,
  2,214,812 KiB RSS, 10,866,525 slots, 430 fixed assumptions. Includes 41 original
  configurations and 27 reflections. Presentation: 1,012,382,521 calls;
  reflection: 404,491; remaining coloring/preparation/catalog: 75,873,118.
  `degree10-closed-collection/summary.json`. This binary predates coloring-client
  retirement; do not attribute its costs to that later change.
- Closed degree 11: 348,787,248 raw steps / 6,127,838,296 bytes, 577.37 CPU
  seconds, 1,065,940 KiB RSS; 22 originals, nine reflections, 430 assumptions.
  `degree11-bounded-caches/summary.json`.
- Closed degree 6 older baseline: 55,573,711 raw steps / 886,259,371 bytes;
  `degree6-canonical-pipe/summary.json`. Not a same-build comparison.
- **Two-degree final integration passes:** 25 originals plus reflections,
  uniform cap, complete roots 5 and 6, collection between evaluators, separately
  prepared prefix reloaded. Both checkers; degrees 7–11 remain explicit.
  71,481,882 raw steps / 1,146,428,941 bytes, 136.53 CPU seconds, 723,456 KiB RSS,
  4,015,746 slots, **441 fixed assumptions**. `final-live-two-degrees-results.json`.
  Reproduce: `make check-four-color-final-multi` (opt-in heavier regression).
- Historical degree-5 final fixture and prefix reload passed: 15,270,865 steps /
  212,302,306 bytes, unchanged certificate SHA256
  `37aa960000010cfaa932ff04b062154df0be939cf30c4d05b01b10185f14c835`.
  `final-live-default-regression.log`. `final-live-results.json` now contains
  the newer normalized-query run summarized above.
- Complete conditional degree 10: 1,005,530,776 raw steps / 17,609,235,140 bytes,
  both checkers; source exclusions explicit. `degree10-count-cache-stream/summary.json`.
  This predates collection and is not directly comparable to the closed run.
- Actual hubcap + Reducible terminal for each degree 7–10, all eight checked;
  malformed scopes, warm caches, wrong roots/guards/missing facts rejected.
- **Cf312 full exclusion passes:** 14,481,954 raw steps / 207,942,073 bytes,
  8.31 exporter CPU seconds, 519,768 KiB RSS, 414 fixed assumptions.
  `closed-cf312-fixed/summary.json`. This is the actual coloring/structure/
  occurrence proof, not the old target-set Boolean benchmark.
  It exposed a one-source batch bug: a cached final theorem was followed by
  catalog helper emissions. The one-leaf branch now explicitly publishes its
  result with four kernel calls. `single-source-regression.log` tests pruned,
  raw and streamed single/mirrored batches. Other batch paths are unchanged.

Large streams above were **not retained**. Other detailed costs, tests and
reproduction commands are in FinalAssembly.md. No full-4CT size is established.

## Implemented interfaces and resource policy

`full-replay.py` consumes all seven archives in order. `--prefix-only` prepares
an experimental dump naming the original challenge and the fixed mathematical
assumptions. `--load-prefix FILE` reconstructs preparation, compares the dump
byte-for-byte, actually reloads the kernel, then records all computations.
It requires identical inputs/options/build, not a generic state importer.
Corrupt and wrong-input prefixes fail before proof output.

All seven archives exist. `full-input-inventory/inputs.json` reports
1,165,366,198 expanded bytes, all 633 originals and 538 reflected sources.
Use `--input-budget-mib 1152`; this inventory is not proof evidence.
Large full replay remains a server/streaming gate. Prepared input definitions
and trimmed witnesses accumulate before recording, so a pipe alone does not
bound RAM or all temporary disk usage.

`make four-color-replay-tools` builds the complete native pipeline (CaDiCaL
must already be built in its checkout). It includes `bulk`, previously missing
from the handoff command and several test prerequisites. Provenance now hashes
that executable too and records rebuild commands for every pipeline tool.

Drivers record reference pins, input/source/binary hashes, commands, rebuild
configuration, fixed assumption bodies and result hashes. They discard obsolete
search/CNF/untrimmed files after each graph. Memory/time options now propagate
through preparation, export and both checkers. Limits are per process/stage,
not aggregate RAM or whole-run deadlines. A separate-process workspace watchdog
stops batches at 4 GiB, leaving local headroom; `UM4CT_WORKSPACE_MIB` explicitly
configures a server budget. It is a watchdog, not a filesystem quota.
Resource, sharing and final tests pass (`limits-*-check.log`).

## Retained optimizations and caveats

- Reuse the compiler's classification of nonliteral expressions instead of
  recursively rescanning their constructor spines on every call. A bounded
  degree-7 comparison at 40M calls produced identical snapshot and prefix hashes
  with CPU 262.315 -> 97.848 seconds. These are incomplete diagnostic prefixes,
  not checked proofs. Complete degree 5 and the pre-meet final fixture stayed
  byte-identical under matched options. `data-classification/` contains logs;
  `data-classification-degree5-control/` is a complete checked result.
- Native box intersection uses one prepared cons step plus tail reuse. The
  representative bound saves 133,132 calls and 2,337,017 bytes; three fixed list
  equations are admitted globally, no finite cases. Meet-result caches are
  bounded at checkpoints. `UM4CT_INDEXED_MEETS=1` selects the control; balanced
  box comparison mode also uses it. The guarded standalone and integrated
  families share `native-bound-family.h`. See NativeConsumers.md for costs.
- `consumers.tsv` partitions actual calls by logical row/root; unlike inclusive
  operation totals, these costs can be summed. Lookup regressions verify this
  partition. `UM4CT_KERNEL_CALL_BUDGET` bounds standalone diagnostics, with
  interrupted-stream rejection tests. GDB is unavailable (ptrace denied);
  native phase timing and gprof located the classification bottleneck.

- Reuse up to 65,536 normalized-index count facts between row checkpoints.
  First degree-10 hubcap: 21,405,829 → 18,657,507 calls, same input/prefix/build;
  `index-cache-comparison.json`. `UM4CT_DROP_INDEX_COUNTS=1` is the control.
- `UM4CT_COLLECT_TEMPORARIES=1` enables opt-in strong definition collection at
  safe phase boundaries. Core lifetime tests and malformed/warm-cache tests
  pass. Future C-held vocabulary must be explicitly rooted; do not enable it
  in arbitrary callbacks. See `prover/ProofDevelopment.md`.
- Coloring clients are retired before sequential structural evaluators under
  collection. The actual final fixture and two-degree run verify this lifetime.
  `UM4CT_KEEP_COLOR_STATE=1` is the control; `color-retirement-comparison.json`.
- Two alternative disjointness traversals were measured, regressed and removed.
  Do not repeat those speculative changes; FinalAssembly.md records the evidence.
- Presentation cost is still large, chiefly local DAG validation. Collection
  reduces retained memory, not the number of required checks. Keep generated,
  exported, conditional, closed and differently prepared measurements separate.

For C comparisons, use `build/four-color/presentation-candidate` and the replay
`--binary` option. Do not edit a source while it is compiling. Do not restart a
live long replay merely to pick up a newer optimization.

## Early project overview

This overview records the experimental certificate and the work planned at
the time. See the [four-color README](README.md) for the completed proof.

The full computational certificate has now completed on the server and the
user reports successful checking against its experimental prefix (2026-11-26).
That run assumes **613 fixed mathematical equations**. M1 has since replaced
two program equations with ordinary proofs; M2 replaces 251 more
interpreter equations. New prefixes omit them. See
[remaining mathematical work](MathematicalDebt.md) for their families and
difficulty. Pending full-run gates in historical notes below predate this run.

Next: [mathematical completion plan](MathematicalPlan.md), with numbered
milestones, existing results to reuse, exact consumer gates and a separate
geometric bridge. The [program equations (M1)](ProgramLaws.md) are proved and
integrated; [color/trace and extension-witness interpretation (M2)](InterpreterLaws.md)
is complete. The [semantic interface redesign](SemanticInterfaceReview.md)
now supplies matching coverage and predecessor meaning directly, and composes
presentation claims through actual child theorems. Its fixed mathematical
soundness interfaces in M3 are now proved; M7 remains open. The next mathematical
milestone is M4, finite maps and patch soundness; its
[hypothesis and semantic-detour audit](MapAudit.md) is complete, and
[finite orbit/component laws (M4.2)](Orbits.md) are proved and independently
checked. [M4.10 structural semantics](StructuralSemantics.md) is also complete:
dense and indexed witnesses imply raw validity, connectedness and Euler
planarity. M4.11 is next, completing the structural patch fields. The
[computational plan](EndToEndPlan.md) records the preceding phase.
[Current.md](Current.md) is the continuation record; measurements below include
historical baselines.
See [current computational coverage](Coverage.md) for the optimized compiler,
bounded tests, remaining full-replay gates and the scope of the size estimates.
The [server run guide](ServerRun.md) supplies the portable bundle, exact
commands, resource controls and bounded-memory streaming optimization.

### Earlier computational milestones

The pending-run statements in this section describe their original milestones;
the reported full replay above supersedes those gates, but not the mathematical
admissions.

The [persistent-table transport pilot](SourceCostRedesign.md#checked-persistent-tuple-transport-pilot-2026-11-24)
tests a construction-based replacement for repeated graph validation. Run
`make check-four-color-tuple-patch` for bounded, independently checked pair-tree
reads and batched updates. It needs no extra assumptions, but is not yet a
graph-invariant proof or a replacement for the structural checker.
`make check-four-color-tuple-numbering` additionally checks numeric lookup
transport and canonical final table views against the existing fixed table
background. Its [cost breakdown](SourceCostRedesign.md#numbered-reads-and-canonical-final-views-2026-11-24)
separates shared preparation from concrete graph work.

The [final assembly and large-run interface](FinalAssembly.md) now connect
configuration proofs, all seven bounded degree roots and the unbounded degree
cap to the original challenge. Conditional assembly passes both checkers;
complete replay of degrees 7–9 and the full theorem is still pending.
Saved presentation archives avoid repeating long host searches.
`presentation-replay.py --degree N --from-plan DIR --pipe` checks a complete
presentation while retaining configuration exclusions as explicit hypotheses.
It tests presentation coverage without repeating coloring proofs or storing
the large certificate; this is distinct from a closed degree theorem.
The experimental prefix can also be built separately with `--prefix-only`,
then restored using `--load-prefix FILE`; see the linked large-run guide.

A complete degree-5 proof now combines the actual cf001/cf002/cf005 coloring
exclusions with every command of the reference presentation. It concludes that
a minimal counterexample has no positive-charge degree-5 hub, relative to 429
fixed mathematical assumptions. Degree 6 also passes, using 20 original
exclusions and 14 checked mirrors under 430 fixed assumptions. These are two
completed degrees, not yet full 4CT.
Degree 11 also passes with live coloring proofs: 348.79M raw steps / 6.13 GB
streamed, about 1.02 GiB peak exporter memory. See the final-assembly guide for
the exact scope and counters; this is not an estimate of the full theorem.
Run both independent checks without keeping large certificates:

```sh
python3 prover/four-color/experiment/degree-replay.py --degree 5 \
  --output build/four-color/degree5-NEW
```

The checked canonical certificate is 2,082,984 steps / 28.57 MB. See
[assembly contracts](AssemblyContracts.md#complete-degree-5--live-catalog-consumer)
for the interfaces, costs and remaining degree coverage.

For larger degree runs use `--pipe`: raw steps go to both checkers without
being saved to disk. The report includes measured certificate bytes, SHA-256,
generation and checker resources. `--raw` instead saves a temporary raw proof
and removes it after checking. Degree runs generate each coloring only once;
`diagram-batch.py --shared-exclusions` retains the separate/shared comparison
mode when explicitly wanted. `--reflect-configurations cf...` reuses the actual
original exclusions through checked reflection transports. Alternative quiz
roots use the same source map and are checked by the normal quiz machinery.
`degree-replay.py --plan-only` lists required sources without generating proofs;
`--search-seconds` bounds the untrusted presentation search.
The degree-6 streamed proof measures 55,573,711 steps / 886,259,371 bytes;
`make check-four-color-degree6-assembly` runs this larger integration separately
from routine `make check`.

The unbounded-degree part also passes: a checked uniform source-score bound,
fed by seven live coloring exclusions and one reflection, excludes every
positive-charge degree below 5 or at least 12. It uses 427 fixed mathematical
assumptions and 13,928,146 streamed steps / 192,640,538 bytes. Run:

```sh
python3 prover/four-color/experiment/uniform-replay.py \
  --output build/four-color/uniform-NEW
make check-four-color-source-bound
```

`--score-only` stops before the mathematical charge-cap adapter. The finite
support, case coverage, DAGs and source premises are checked in either mode.
See [the uniform-bound contract](AssemblyContracts.md#uniform-source-bound-and-degree-cap).

Latest structural optimization: [sorted-tree queries](OrderedTrees.md), building on [witness-based containment](Membership.md).
All 633 structure/encoding checks pass both checkers, totaling 102.09M exported
steps / 1.039 GB, relative to fixed admitted mathematical interfaces. This
excludes coloring and unavoidability; see [Current.md](Current.md) for status.

Current optimization direction: [direct computational certificates](DirectCertificates.md).
The first structure/encoding backend cuts cf219 certificate bytes by 71%, with
unchanged assumptions. Sparse incidence witnesses now save another 10–19% of
steps on seven tested graphs, using one fixed new soundness interface.
[Indexed orbit validation](OrbitCertificates.md) saves another 3.25% across the
batch. [Native quiz/local-bound consumers](NativeConsumers.md) are now the
default. All 633 original quizzes pass both checkers: their certificates shrink
from **9.30 GB to 1.97 GB**, and generated calls from 1.18 billion to 220 million.
These are quiz/structural checks under fixed experimental schemas, not the full
four-color proof. Hubcap/presentation assembly now also uses native facts and trims temporary
theorems between hubcaps. The real three-hubcap Similar branch shrinks from
52.57 million to 14.71 million raw steps (799 MB to 223 MB). [Typed fan refinements](TypedRefinements.md) now cover constructor changes and
the reference base fallback. All 480 explicit `Reducible` leaves in `present7.v`
now pass both checkers: 422 direct matches and 58 one-split covers. Grouping
consumers by source map reduces their raw certificates from 1.190 GB to 716.6 MB
in bounded fresh batches. [Local-bound pivot selection](GuardedBounds.md#choosing-local-bound-pivots-before-proof-generation)
now saves 11.5% of generated calls / 12.5% of raw bytes on ten matched hubcaps;
Eight-case recordings then save 53.6% of calls / 52.4% of bytes on a matched
sample by sharing actual source/table theorems. 209 hubcap terminals with all
local premises pass both checkers. [Direct list recipes](ListRecipes.md) then
remove another 43.5% of generated calls / 43.9% of bytes on 24 matched terminals,
using seven additional fixed generic equations (mathematical proofs deferred). Remaining work
includes other hubcap premises and full presentation replay; global mathematics
remains admitted.

The first [finitary foundations](Foundations.md) now have definitions and twenty-one
ordinary-theory proofs, including direct extension implying Kempe goodness.
These require no universes or experimental admissions. They begin the semantic
replacement work. [Count scans](CountScans.md) are now migrated: defined list
constructors and proved counter equations replace 5,370 experimental admissions.
[Flip compilation](FlipScans.md) replaces 13,455 generated assumptions with two
generic induction interfaces, whose proofs are still pending.
[Compatibility scans](CompatibilityScans.md) remove another 23,730 assumptions
with ordinary finitary proofs and no replacement assumptions.
[Native observation scans](NativeScans.md) remove another 6,720 assumptions
while preserving the binary SAT-filter interface.
[Checked matching covers](MatchingCovers.md) now supply all finite coverage
premises. The [abstract sufficient-flips argument](Closure.md) is also proved;
the general set-level interpretation of those covers and trace transport
remain deferred obligations of the fixed global interfaces.
[Uniform sufficient-flips compilation](SufficientFlips.md) now replaces all
21,516 original generated rule admissions with 152 fixed schemas, whose concrete
instances are kernel-proved. The schemas themselves are still admitted.
[Uniform extension compilation](ExtensionInterfaces.md) now derives the
graph-specific extension equation. [Uniform observation compilation](ObservationInterfaces.md)
now removes the remaining 24 concrete observer admissions and parameterizes
the sufficient-flips schemas by their actual graph/seed model.
[Matching interval semantics](MatchingSemantics.md) now proves chord-interior
invariance and mask-complement transport. [Invariant restrictions](MatchingRestrictions.md)
now preserve the full matching predicate on the original port labels.
[Finite involution evenness](MatchingEvenness.md) is proved in the cardinal
library and applied to these carriers. The [first-chord split](MatchingSplit.md)
now supplies the odd partner and the two restricted matchings. Recursive
interval handling and the complete Catalan bridge remain pending.

Next: the [step-by-step admission-removal sequence](GeneratedAdmissions.md)
prioritizes generated scan and matching-cover proofs, with an explicit count
of the remaining admissions after each stage. Planar-map theory comes last.

Latest computational result: [integrated cf219 with global interfaces only](ObservationInterfaces.md),
**6.85M exported steps / 99.78 MB**, including seed checks, Kempe derivations,
theory-input preparation and SAT replay. Both checkers pass relative to explicit
experimental generic interfaces; their mathematical proofs remain outstanding.

[Admission-removal plan](AdmissionPlan.md): what the opaque symbols should mean,
which proofs are shared globally or cached per graph/finite object, and how
the certificate will exclude a shape from a **finitary combinatorial** minimal
counterexample. Includes the historical baseline inventory. The current experiment has
403 core fixed global mathematical schemas and **zero generated admissions on the
default integrated path**. A dependency audit checks for concrete graph, seed
and color references; the mathematical schemas still need proofs. See [Current.md](Current.md).

[Structural interface proofs](StructuralLaws.md) supply 171 ordinary finitary
proofs and 8 derivations using admitted bulk-fold laws. The indexed backend
now has 184 interfaces, of which 5 remain admitted. The foundation conjunction
passes both checkers without experimental assumptions; the map suite also needs
no assumptions, as does the summary suite including concatenation. Bulk uses
two generic fold assumptions. The query suite now needs no experimental assumptions; all four general
guarded query laws and bit-list transitivity are proved. Both numeric-range
counting laws are proved for unsorted lists and duplicates as well.
Sorted-view count and both intersection transports are proved by finite reindexing. Numeric sorted-summary characterization, all irreflexivity,
natural/edge ordering, name composition and model assembly are proved. The remaining mathematical work
and the coloring inventory above are still open.

A [ten-configuration smaller-diagram batch](SmallOptimizations.md) also passes
both checkers: 1.59M exported steps / 22.43 MB in total after the small-case
optimizations. The driver chooses individual exclusions on rings of size <=12
and broad families on larger rings, with explicit overrides available.

**Current status:** the finite plane-graph challenge and its definitions exist;
the theorem is not proved. No configurations or computation results are trusted
as axioms. The completed Jordan development is available for geometric lemmas.
An [untrusted computation pilot](Pilot.md) now checks four reference
configurations and exports independently checked **conditional** Boolean
obstructions, plus one terminal discharging inequality. Its map/coloring/cover
computations and graph-theoretic soundness are not yet kernel proofs.

An isolated [assumption-based experiment](Experiment.md) now checks exhaustive
partition coverage and concrete Kempe witnesses using direct Boolean equality
reasoning. Its listed generic interfaces are temporarily assumed, as requested,
to measure computational cost before proving them. It does not change the
standard axioms or establish reducibility. A newer [set-level sharing
investigation](Sharing.md) replaces the individual coverage arguments with
shared chromogram/tree recurrences and measures complete configurations.
The [symbolic SAT experiments](SymbolicSAT.md) use actual vertex-color variables,
lexicographic palette symmetry, projected coloring families and symbolic Kempe
coverage, with [short minimized conflicts](ConflictMinimization.md). The
[full-diagram experiment](FullDiagram.md) now combines partial-assignment
separation conflicts with multi-step repair reasoning at complete colorings.
The offline cf110 baseline now closes: bulk Kempe pruning supplies boundary
blocks; minimizing them reduces the full vertex-color SAT refutation from about
1.6 seconds to 3 milliseconds. The checked Boolean certificate shrinks from
8 million to about 80 thousand kernel steps with minimized blocks and one-hot
vertex colors.
Incremental discovery of those theory blocks remains the bottleneck. A
[bounded catalog survey](Catalog.md) measures all 633 configurations with
one-hot colors and lex-only palette symmetry. The [cf219 dependency analysis](ConflictDependencies.md)
identifies which generalized theory blocks its checked LRAT actually needs.
The [separator classification and SAT rerun](SeparatorClassification.md) replaces
some bulk obligations with explicit cut witnesses and measures the resulting
smaller Boolean certificate.
[Kempe certificate design](KempeCertificates.md) separates graph facts, color
premises, shared family elimination and the final SAT interface.
The current [exterior argument experiment](ExteriorArguments.md) records one
fixed swap argument per conflict, with a three-swap cf219 illustration and
independently verified shortest distances for its specified exterior.
[Costed cf219 closure](SwapCosts.md) measures all target colorings under the
revised convention of one whole permitted matching-family recoloring per step.
[Target-set SAT coverage](TargetSets.md) isolates the certificates that every
contracted-diagram coloring belongs to its target set, with no Kempe reasoning.
[Current.md](Current.md) records the next consumer obligation.
[Structural certificates](StructuralCertificates.md) and the
[vertex-encoding adapter](EncodingCertificates.md) certify the concrete map
and its correspondence with the coloring code, under fixed global schemas.
[Structural/coloring assembly](StructuralAssembly.md) checks both parts in one
recording over the actual coloring code and contracts.
[Unavoidability certificates](UnavoidabilityCertificates.md) records the next
branch: all terminal hubcap arithmetic in `present7.v` is checked, as are the
first hubcap's numerical premises. Presentation coverage remains open.
[Degree-box certificates](PartsCertificates.md) check interval arithmetic,
containment, intersections, complementary splits and rotations, with explicit
unbounded ranges and a defined map-observation adapter.
[Discharge-rule compilation](DischargeCertificates.md) checks the exact multiset,
mirror/converse transformations, arity specialization and classification.
[Local bound certificates](LocalBounds.md) check arithmetic/incompatibility
search DAGs for one or two positions. The guarded extension adds checked matches;
geometric transport remains a mathematical obligation.
[Quiz certificates](QuizCertificates.md) check catalog traversals and exact-arity
neighborhood matches, including the cf001 match needed by the first stronger
local bound. [Guarded bounds](GuardedBounds.md) integrate those matches and
checked complementary-range splits into conditional map theorems. All five
first-hubcap numerical premises are checked, retaining configuration exclusions.
[Hubcap assembly](HubcapAssembly.md) combines those five premises with the
weighted cover and obtains nonpositive actual map charge under the part and
exclusion assumptions. [Presentation subtrees](PresentationCertificates.md)
now combine the first three reference hubcaps through two checked splits.
[Scoped presentations](ScopedPresentations.md) now check labelled bases and
rotation/mirror reuse, including the first actual `Similar to *L6_1[4]`.
Typed fan refinement and full presentation import remain unfinished.
[Generated-lemma reuse and size](ReuseAndSize.md) distinguishes global finite-data
compilation from graph-specific proofs and estimates the current catalog cost.
[Shared batch interfaces](SharedInterfaces.md) describes cross-graph reuse and
the checked six-graph comparison (33.23 MB separately, 17.24 MB together).
[Single-diagram assembly](DiagramAssembly.md) specifies the semantic interfaces.
The [integrated cf219 experiment](DiagramCertificate.md) now derives seeds,
runs Kempe closure and replays SAT in one certificate, accepted by both checkers:
8.23 million exported steps / 117 MB. Generic mathematical interfaces remain
explicitly admitted; this is not yet ordinary-theory reducibility.

Start with the [statement and commands](../../definitions/four-color/README.md),
the [implementation plan](Plan.md), and the [reference review](Research.md).
The target is every **finite loopless simple planar graph**, including empty,
disconnected graphs and isolated vertices. Colors are the ordinal 4.

```sh
make -j2 check-four-color-definitions
make -j2 check-four-color-pilot
make -j2 check-four-color-experiment
make -j2 check-four-color-bulk
make -j2 check-four-color-symbolic  # requires the existing local CaDiCaL build
./definitions/four-color/build-challenge --list
```

The proposed route uses a finitary combinatorial-map core modeled after the
structure of Gonthier's formalization, with independently replayable Micromath
certificates for the finite computations. The plane-drawing bridge remains an
explicit obligation. We will not import Coq claims, trust a reducibility program,
or treat solver success as a kernel theorem.

The pilot's next kernel interfaces and measured costs are in [Pilot.md](Pilot.md).
Phase 0's semantic gate remains open; the existing Boolean certificates alone
do not establish reducibility. General library work **1.1–1.3 in Plan.md** covers
graph representation facts, finite relabeling, and coloring transport.

No bulk external data or prover installation is necessary. Selected data and
reference hashes are already included with [provenance](data/NOTICE.md).
Keep the existing 5 GB workspace limit;
do not retain a certificate or theory dump per configuration.

The [list-flip cost experiment](ListFlips.md) measures full cf219 predecessor replay
under explicitly admitted generic lemmas, including bounded suffix caching,
certificate sizes, independent checking, and reproduction commands.

[Constraint-family experiments](FamilyBlocks.md) investigate simultaneous Kempe
consequences on cf219, account for abstraction overhead, and identify a separate
cover-selection improvement checked through the existing kernel experiment.

[Further Kempe optimizations](KempeOptimizations.md) compare predecessor reuse,
cover simplification, terminal-state sharing and XOR edge-label encoding. The
previous cf219 experiment exports 4.35M kernel steps / 66.9 MB.
[Derived block recipes and retained dependencies](BlockRecipes.md) reduce this
further to **2.39M steps / 35.65 MB**, including recipe preparation. Generic
mathematical interfaces are still admitted. Both checkers pass; streaming and
pruned export costs are recorded separately.
