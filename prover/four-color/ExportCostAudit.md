# Why the server stream exceeded the size forecast

2026-11-25. This audit concerns the experimental proof under fixed mathematical
interfaces, not a completed ordinary-theory four-color proof. No full-catalog
job was run locally. Current workspace: about 2.8 GB; all audit certificates
were independently checked and deleted.

## Observed server cost

The failed server run emitted 49,898,493,008 bytes. Its last coloring report
already counted 2,793,340,123 exported steps, before reflection, uniform charge,
and the degree presentations. Thus the excess is already present in coloring
and its supporting structure/interfaces, not primarily in unavoidability.
The final byte count and that coloring step counter are different boundaries:
their quotient, approximately 17.9 bytes/step, is only indicative.

The earlier [27.39–28.55 GB forecast](ReuseAndSize.md) used independently
pruned, densely renumbered, standalone proofs (1.853–1.969 billion steps).
It also kept problem definitions in separate input dumps, forecast at another
4.3–4.5 GB. The earlier below-20-GB objective was not a measured completed
certificate. These figures do not describe the current streamed pipeline:

* Its bounded exporter retains current slot values at intermediate boundaries,
  even if the generator has finished with them. It does not identify equal
  facts in different slots. It mainly removes overwritten intermediate facts.
* It preserves symbol and slot IDs. Large combined IDs need more LEB128 bytes
  than the densely renumbered standalone ones. At 2^21 an operand grows from
  three bytes to four; a substitution has five theorem-slot operands.
* Later graphs' input definitions now enter the proof stream instead of a large
  upfront snapshot. That work must be included in any apples-to-apples estimate.
* New structural proofs are included. Cross-graph sharing offsets some work,
  but the old sample forecast cannot measure its actual effect.

Do not attribute the entire difference to any one item, or add the old dump
forecast to the observed stream: the streamed definitions are already in it.
The full total is still unmeasured. Full-run phase/graph reports are needed for
exact attribution; two matched samples are not a new catalog forecast.

## Matched exporter comparison

These are the same current inputs, binary, challenge hash, and generated calls
within each row group. Shared-batch mode with one graph includes structural
and occurrence proofs plus their first-use library preparation. All six proofs
passed both kernels. MB below is decimal and uncompressed.

| Configuration | Generated calls | Full pruning: steps / MB | Default 262144-step window: steps / MB | Raw: steps / MB |
|---|---:|---:|---:|---:|
| cf017 | 3,449,901 | 2,018,204 / 27.625 | 3,365,067 / 44.265 | 3,449,901 / 45.342 |
| cf023 | 5,624,772 | 3,355,472 / 46.978 | 5,505,556 / 73.802 | 5,624,772 / 75.319 |

The window costs 60.2% and 57.1% more bytes than full pruning. Recovering the
full-export result would save 37.6% and 36.3% of these windowed files. This does
not justify full in-memory export for 633 graphs, nor extrapolating that saving
as a guaranteed catalog-wide percentage.

## Where repeated facts arise

New `MICROMATH_EXPORT_PROFILE` scopes identify the high-level phases. They do
not change proof construction: instrumented cf023 has the exact same challenge
and certificate hashes as before the instrumentation.

| cf023 phase | Generated fact operations | Repeated exact facts | Unique facts retained |
|---|---:|---:|---:|
| Structure, candidate and occurrence preparation (11) | 2,392,092 | 786,086 | 1,397,420 |
| Count, flip and compatibility library (12) | 224,761 | 78,094 | 91,168 |
| Sufficient-flips templates and covers (13) | 2,002,217 | 767,659 | 1,189,541 |
| Concrete Kempe derivations (14) | 241,408 | 14,932 | 226,436 |
| Initial coloring witnesses (15) | 343,586 | 158,734 | 165,828 |
| Remaining conversion, SAT and assembly (0–10) | 420,708 | 123,106 | 285,050 |

Of the 2,269,329 fact operations removed by full export, 1,928,611 (85%) were
duplicates and 340,718 were unused unique facts. Of those duplicate operations,
1,115,888 were substitutions, 710,017 projections, and 102,706 reflexivities.
The exported proof also contains 29 opaque allocations, not fact operations.

The first two phases include lazy mathematical preparation. Do not multiply
their single-graph costs by 633. The original sufficient-flips profile reports
1,104,518 calls inside 1,866 model specializations for cf023; cf633 reports
1,228,436 inside 1,093. **These are not per-specialization application costs.**
The first invocation also compiles the graph/seed goodness interpretation.
The optimization below separates that preparation from its cheap applications.
Inclusive subphase figures must not be added to their enclosing phase again.

## Implemented bounded sharing

Matched against the baseline above, using the same cached inputs and default
262144-step export window. All full and windowed certificates passed both
checkers; their challenge hashes are unchanged. MB means decimal, uncompressed.

| Configuration | Generated calls, before → after | Windowed steps, before → after | Windowed MB, before → after | Byte saving |
|---|---:|---:|---:|---:|
| cf017 | 3,449,901 → 3,292,847 | 3,365,067 → 3,208,398 | 44.265 → 42.559 | 3.85% |
| cf023 | 5,624,772 → 5,098,673 | 5,505,556 → 4,980,213 | 73.802 → 67.860 | 8.05% |

Generated calls fell 4.55% and 9.35%. The full-pruned results are now
2,017,256 steps / 27,612,932 bytes and 3,352,754 steps / 46,944,542 bytes.
Thus most of this saving removes generation and streaming redundancy already
eliminated by full export; it is not a comparable shortening of the fully
optimized mathematical proof.

The changes are limited to the experimental generator:

* Memoize at most 32,768 applications for the fixed substitution `(X, model)`.
  These own retained kernel theorems, stop admitting entries when full, and
  release ownership when the graph's compiler is destroyed. They never evict
  a theorem an active template frame might still borrow.
* Share projections, constant applications, and existing recipe results within
  a single sufficient-rule construction. Its bounded scope holds at most
  262,144 facts and releases them at the end; surviving results are retained
  explicitly. A one-million-entry bound produced identical costs here.
* Share ordinary subapplications within each template invocation, including
  inside the graph/seed interpreter. These frames borrow scratch facts only
  within their own lifetime; recursive interpreter calls have separate frames.
* Compile the goodness interpretation once at `X,Y`; specialize that native
  application theorem for later traces instead of reconstructing its bridge.

The compiler report now separates `model_goodness_preparation_calls` from
`model_goodness_application_calls`; together they equal `model_goodness_calls`.
For cf017 these are **187,073 + 791**; for cf023 **655,442 + 2,266**.
These numbers are included in the surrounding sufficient-rule cost, not extra.
Preparation is once per graph and depends on its seed data. It is neither a
fixed global library cost nor a cost incurred at every model specialization.

Windowed producer RSS stayed about 132 MiB / 199 MiB (before and after).
In one matched audit, CPU time was 1.17 → 1.22 s and 2.24 → 2.13 s; short
timings vary on this loaded machine. Reported theorem-space usage was
unchanged at 666,660 for cf017 and fell 1,039,049 → 1,038,121 for cf023.
No certificate or dump from these measurements is retained.

Rejected experiments: a broad substitution-result cache increased certificate
size; allocator-aware window root pruning saved only 10 / 47 steps. Both were
removed. No exporter or theorem-allocator policy change remains from these
experiments.

Regression: `make check-four-color-template-sharing` checks disabled, default,
and one-entry saturated caches on repeated graph instances, full/windowed
export, exact challenge hashes, and both proof checkers. Controls for focused
comparisons are `UM4CT_MODEL_APPLICATION_CACHE=0` (or a cap up to 262144) and
`UM4CT_RULE_SHARING=0`; the normal signed server profile uses the defaults.
The six-graph eager/sequential/reload regression and corrupt-late-witness
rejection also pass.

Additional integration checks: raw and 4096/65536/262144-step windowed exports
on coloring plus reflection, input-cache reuse/corruption, and the actual final
consumer with nine graphs, the degree-5 root and uniform cap. Both kernels
accept that final-consumer test; degrees 6–11 remain explicit premises, so it
is not a full-catalog proof. Report:
`build/four-color/template-sharing-final-live.json`.

Reports: `build/four-color/template-sharing-final/results.json`,
`build/four-color/template-sharing-results.json`; cap comparison in
`build/four-color/rule-cap-1m/results.json`. The small repeated-graph regression
saves 0.86% in bytes relative to disabling the two bounded sharing scopes;
do not extrapolate the larger cf023 percentage to every graph.

## Closed-row compilation and structural sharing (second pass)

The extension interpreter now specializes **all fixed row inputs** before
processing colorings. For compatibility this fixes both the current boundary
group and its remaining list, leaving `(coloring, trace)`. Bit lookup,
neighbor-color, interior-check and collision recurrences become unary
templates with only the coloring as input. These are proved by ordinary
specialization of the existing global theorems; no mathematical interface or
admission changed. Each distinct closed row/operation is compiled once per
graph and released with its compiler.

Private edge/color predicates are now explicitly folded in recipe preparation
as well as in evaluation. Otherwise partial specialization unfolded the edge
predicate early, allowing Boolean simplification that changed the consumer's
required expression shape. The native endpoint check caught that candidate;
the retained implementation preserves the exact expression without a later
normalization or repair proof.

Structural/candidate/occurrence preparation also has a 262144-fact sharing
scope. It ends before coloring-rule compilation; its outgoing theorems retain
their own ownership. This removes repeated library applications, not any
structural checks. Full-pruned proofs have the same step counts and byte sizes
with this scope on or off, but different hashes. This scope adds some memory
and hashing work; it does not retain a
whole proof history.

Compared with the **first optimization pass** above:

| Configuration | Generated calls, before → after | Windowed steps, before → after | Windowed MB, before → after | Additional byte saving |
|---|---:|---:|---:|---:|
| cf017 | 3,292,847 → 2,857,759 | 3,208,398 → 2,769,839 | 42.559 → 37.499 | 11.89% |
| cf023 | 5,098,673 → 4,573,889 | 4,980,213 → 4,452,319 | 67.860 → 61.593 | 9.24% |

The full-pruned proofs fell to 1,985,728 steps / 27,200,179 bytes and
3,239,388 steps / 45,463,016 bytes: reductions of 1.49% and 3.16% in bytes.
Thus the row compilation saves necessary mathematical steps, while structural
sharing chiefly prevents redundant generation/windowed output.

Goodness preparation fell **187,073 → 152,915** and **655,442 → 532,650**
calls. The cf023 profile partitions the latter (apart from eight final setup
calls) as follows. Entries count cache misses; own calls exclude nested rows.

| Operation | Entries | Own kernel calls |
|---|---:|---:|
| Compatibility | 28,474 | 197,766 |
| Neighbor colors | 20,306 | 86,050 |
| Edge checks | 3,432 | 72,072 |
| Boolean evaluation | 22,903 | 50,515 |
| Color predicates | 9,152 | 38,896 |
| Interior checks | 6,578 | 30,289 |
| Bit lookup | 10,316 | 28,721 |
| Ordinary applications | 14,662 | 22,035 |
| Seed tree | 571 | 6,289 |
| Goodness root | 1 | 9 |

Compiling the closed templates costs 3,172 calls, included above. Trace
rebasing costs 28,784, also included. `UM4CT_PROFILE_GOODNESS=1` prints this
exclusive breakdown without changing proof steps. This replaces speculation
that one giant substitution or rebasing operation caused the whole cost.

**First-use versus recurring savings:** the checked sequential batch
`cf001, cf002, cf005, cf001, cf002, cf005` falls from 4,367,315 to 3,879,290
raw steps and 58,083,361 to 52,706,481 bytes. The first graph saves 399,667
calls (385,035 structural); later graphs save 14,429–21,165 calls each,
or 6.6–8.0%, with structural savings only 2,827–2,881 each. Do not multiply
the cold 400k structural saving by 633. These batch controls use the same
binary, with runtime shape interpretation and structural sharing disabled
for the baseline.

Windowed peak RSS on cf017/cf023 rose from 139,424/203,484 KiB to
173,560/221,368 KiB. Reported theorem-space usage rose from
666,660/1,038,121 to 927,622/1,051,964 slots. Measured producer CPU was
1.25 → 1.53 s and 2.13 → 2.54 s on the loaded machine: this is a proof-size
optimization, not a claimed generation-speed improvement.

Checked: full and windowed samples, default/disabled/saturated template
caches, runtime-shape comparison, repeated-graph eager/sequential/reload,
corrupt late witnesses, four export window sizes, cache reuse/corruption, and
the nine-graph final consumer with degree 5 plus uniform cap. Every positive
certificate passed both checkers. The final-consumer test still explicitly
assumes degrees 6–11. Temporary certificates and dumps were deleted; workspace
is 2.8 GB.

Reports: `build/four-color/compiled-shapes-final/results.json`,
`build/four-color/compiled-shapes-lazy-{before,after}.json`,
`build/four-color/compiled-shapes-final-live.json`.
Comparison controls: `UM4CT_STRUCTURE_SHARING=0`,
`UM4CT_RUNTIME_SHAPES=1`, `UM4CT_COMPAT_HEAD_ONLY=1`.
The normal signed profile uses the new defaults. Update archive for a later
server build: `build/four-color/compiled-shapes-update.tar.gz`; the running
server job need not be interrupted.

## Remaining optimization targets

1. Reduce graph/seed goodness compilation itself. The application interface is
   now cheap, and closed-row compilation reduced the interpretation by about
   18%, but compatibility, neighbor-color and edge checks still dominate it.
   Any replacement must prove the same semantic
   connection, not introduce graph-dependent admissions.
2. Audit repeated witness/structural applications separately from their global
   preparation. Reuse actual kernel theorems, preserving slot lifetimes.
3. Improve bounded export with explicit survivor contracts at algorithmic
   boundaries, then compact slot mapping if worthwhile. The exporter must know
   which facts survive rather than guessing from names or the final theorem.
   Merely increasing the window cannot reproduce whole-proof deduplication.

Recovering these savings alone does not establish a 20 GB final certificate.
That remains an optimization target, especially with larger operand IDs,
streamed input definitions, and the remaining unavoidability certificate.

Reports and bounded reproduction:

* `build/four-color/export-cost-audit-summary.json`
* `build/four-color/export-cost-audit-20261125/results.json`
* `build/four-color/export-phase-audit-20261125/results.json`
* `build/four-color/audit-export-cost.py` (existing cached inputs, 20 seconds /
  2 GiB / 6M calls per producer, temporary proof files removed after checking)

The generator sharing changes are now defaults. No kernel, axioms, mathematical
interfaces, or export algorithm changed in this optimization. These sample
savings do not establish a 20 GB total. The running server job need not be
interrupted; it continues with the binary it already started.
