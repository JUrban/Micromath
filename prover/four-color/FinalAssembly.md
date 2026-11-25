# Final computational assembly

Status (2026-11-23): the consumer and large-run driver are implemented.
Conditional assembly passes both checkers. Complete degrees 5, 6, 10, 11 and the
unbounded degree cap pass with live configuration proofs. Degrees 7–9 and a
complete final replay remain unverified; this is **not a checked 4CT proof**.
The difficult mathematical interfaces are still experimental assumptions.

For the optimized local-bound compiler, select `--signed-bounds` on
`full-replay.py`, `diagram-batch.py`, or `presentation-replay.py`, including
when separately preparing the prefix. It selects one consistent option set
and has no legacy fallback. [Coverage.md](Coverage.md) distinguishes the
bounded checked consumers from the still-open complete replay gates and
explains why the coloring estimate is not a full-proof estimate.

## Exact endpoints

`definitions/four-color/assembly.c` defines exclusion of a half-open interval
of natural degrees, exclusion outside that interval, exclusion of every degree,
absence of minimal map counterexamples, and colorability of every eligible map.
All endpoints are totalized with `toNat`.

Eligible maps are finite, Euler-planar, plain, bridgeless and precubic. Their
coloring is a **face coloring**. The geometric consumer is the existing
`four_color_challenge("four-color")` recipe, with its original finite simple
graph, complex-plane embedding and vertex-coloring definitions. No alternate
opaque planarity predicate replaces that challenge.

The recorded assembly in `prover/four-color/assembly.cpp`:

1. Starts with the empty excluded interval [5,5).
2. Extends it seven times using the actual checked exclusions of 5 through 11.
3. Combines [5,12) with the checked exclusion of all other natural degrees.
4. Uses positive charge in a minimal counterexample to rule out that map.
5. Applies minimal-counterexample reduction, then drawing/map/color transport.

The interfaces are native implication facts. Every supplied degree, guard and
conclusion is checked exactly. Missing facts fail. The range result and assembly
share the same `excludedDegreeOutside(5,12)` node. The presentation consumer
emits the canonical `excludedPositiveChargeArity(n)` node: one recorded
substitution through its tuple projection proves the final readback. The
proposed endpoint is never accepted just because a host callback returned it.

## Fixed mathematical assumptions

`experiment/assembly-laws.h` declares six input-independent interfaces:
empty interval, interval extension, inside/outside coverage, positive-hub
elimination, finite minimal-counterexample reduction, and geometric color
transport. The last includes dualization and reduction to eligible maps,
covering disconnected graphs, isolated vertices and bridges. These obligations
have not been proved by this experiment.

The full exporter additionally uses `minimalPositiveCharge`, with its explicit
defined charge formula. The intended proof is Euler's formula plus minimal-map
cubicity: each outgoing transfer appears once with a positive sign and once
with a negative sign across its edge. This cancellation works for **any**
transfer counts. It uses no configuration exclusion, rule match, bound 5,
degree cutoff, presentation or finite catalog computation. Thus this admission
postpones mathematics, not a computational check. The finite uniform bound
and degree cap still have to be proved by the actual source witnesses.

No degree exclusion or configuration exclusion is admitted. The conditional
test can even retain positive-charge existence as an explicit premise. Both
checkers reject that conditional proof when its dump instead names the
unconditional original 4CT challenge.

## Bounded checks and costs

```sh
make check-four-color-final-assembly check-four-color-final-input
make check-four-color-final-live
make check-four-color-prefix
make check-four-color-proposal-archive check-four-color-source-bound
```

Conditional geometric assembly: **2,927 generated calls, 2,184 exported steps,
20,493 bytes**, about 1 ms. This includes 1,869 calls extracting the fixture's
premises, 12 preparation calls and 887 calls for the seven interval extensions.
With Euler conservation in the fixed prefix, the remaining conditional proof
is 2,647 generated calls / 1,998 exported steps / 18,696 bytes. It still retains
all eight computational degree obligations. These figures exclude the proofs
of those components and are not an estimate of the full theorem.

The real batch entry point accepts a genuine degree-5 root and rejects using
it in the degree-6 position before starting the proof recording. Wrong degrees,
wrong guards, missing facts and dropping all hypotheses are covered separately.
The source-bound regression checks a 5,300-element input and numeral as well as
its ordinary malformed-witness cases. The reader's resource cap is now 65,536;
whole degree-7/8 presentations exceed the former 4,096 cap.

`check-four-color-final-live` also runs the actual final export path with live
coloring proofs for nine original configurations, one checked reflection,
the complete degree-5 presentation and the actual uniform cap. Degrees 6–11
remain explicit hypotheses of its challenge; neither checker treats them as
established. After bounded evaluator-cache scheduling, both checkers pass the
streamed certificate: **15,270,865 raw steps / 212,302,306 bytes**, 16.36
exporter CPU seconds in a concurrent development run, 509,488 KiB peak RSS,
3,174,238 theorem slots. The earlier unbounded-cache baseline was 15,213,410
steps / 211,653,205 bytes. Final assembly adds only **1,369 calls**. The prefix
has 441 fixed mathematical assumptions; the test removes its temporary dump
and retains `build/four-color/final-live-results.json`.

Canonical degree-5 output adds only 7 generated calls / 5 exported steps to the
earlier proof (2,082,984 steps / 28,567,472 bytes). Canonical live degree-cap
output has 13,928,111 raw steps / 192,640,017 bytes; 427 fixed assumptions,
10.52 exporter CPU seconds, 496,696 KiB peak RSS, and both checkers pass.
Reports are in `build/four-color/*-results.json` and
`build/four-color/uniform-cap-native/summary.json`.

## Retain proposals, replay evidence

The streaming driver overwrites `stream-progress.json` at most once every ten
seconds, then on termination. It records elapsed time, remaining deadline,
bytes read from the exporter and each child's state/RSS/high-water RSS when
available. Reading `/proc` inside the runner works even when later shell
sessions use a different PID namespace. The file is small and atomically
replaced; no progress-file history accumulates. Telemetry is best effort and
cannot interrupt replay. The final `stream-resources.json` and checked summary
remain authoritative.

A running report has `checked: false`: its byte count is a partial stream, not
an accepted certificate. `checked: true` is written only after the exporter and
both checkers exit successfully and both report acceptance of this run's
challenge. Consult the summary for whether that challenge is conditional or
the original theorem. A stale progress file alone is not evidence of a live
process. Startup failure, timeout, and accepted-stream report fields are tested
by `check-four-color-sharing` (`stream-progress-tests.log`).

### Private coloring recipe lifetimes (2026-11-23)

Per-diagram decomposition, truth-closing, block-flip and block-count recipe
caches previously used `theory_keep` without releasing their reservations at
the completed-diagram boundary. They now acquire explicit references and release
them after retaining the graph's conclusion. This matters for borrowed entries:
a one-letter recipe may use a shared scan/flip theorem, whose library reference
must survive. A block shape can also be a protected definition. Cache retirement
does not remove either owner and introduces no proof instructions or assumptions.
The graph's `.retention.json`, copied into the batch report, records private
references and reserved-slot counts immediately before/after their release.

Same actual final-path fixture (nine original configurations, one reflection,
uniform cap, complete degree 5; degrees 6–11 remain explicit):

| Measure | Before | After |
|---|---:|---:|
| Generated calls / raw steps | 14,764,414 | 14,763,362 |
| Certificate bytes | 203,218,020 | 202,635,762 |
| Peak theorem slots | 2,712,759 | 2,563,694 |
| Exporter peak RSS, KiB | 498,936 | 469,816 |
| Exporter CPU seconds | 9.767 | 12.064 |

These concurrent timing measurements do not establish a speed improvement. The
benefit is reclaiming 135,247 slots from 143,130 private references, plus smaller
slot encodings. The small call saving occurs in the last coloring proof;
reflection, uniform-bound, presentation and final-assembly calls are unchanged.
The challenge SHA256 is unchanged. Both checkers and actual prefix reload pass.
Reports: `private-recipes-{before,after}.json`. Shared-library tests cover
single/mirrored configurations and raw/pruned/streamed exports. Standalone flip
and flip-schema tests also pass, including cache collisions, corrupt witnesses
and fourteen-port masks (`private-recipes-{sharing,final,flips}.log`).

### Saved presentation proposals

Long host searches now save the actual constructor witness, compressed with
gzip, alongside its degree, sources, size and SHA-256. An archive is inert
untrusted input, never a theorem. Loading enforces a decompression limit and
checks its actual root degree and bytes; the kernel subsequently checks all
semantic claims. Old statistics-only `plan.json` files cannot be replayed.

```sh
python3 prover/four-color/experiment/degree-replay.py --degree 7 --plan-only \
  --search-seconds 3600 --output build/four-color/degree7-archive-NEW
python3 prover/four-color/experiment/degree-replay.py --degree 7 \
  --from-plan build/four-color/degree7-archive-NEW --pipe \
  --seconds 3600 --memory-mib 1536 --output build/four-color/degree7-check-NEW
```

The archive regression reproduces the same degree-5 proof size as fresh search
and checks truncation/size, checksum, wrong-degree and pre-existing output
protection. Saving does not impose the replay backend's numeric limit, so a
completed search is retained even if its replay needs further size support.

Large presentation folds are scheduled in blocks using the same kernel
recurrence proofs. Completed fold results and generic accessors survive, while
row-local applications are discarded. Concrete table/view equations are kept
once per table. Element lookup and box-comparison memo tables are retained while
small, then cleared at safe block boundaries above 65,536 entries; none of those
entries is a missing mathematical premise. This prevents large root replays
from retaining millions of single-use facts. `MM4CT_TRACE_COMPONENTS=1` reports
phase progress and retained-operation counts without adding proof steps. It also
separates each fold block's generated calls and CPU time in evaluation, scratch
cleanup and cache trimming. The trace-enabled degree-5 run is byte-identical to
its trace-disabled control (`phase-timing-comparison.json`).

For a bounded diagnostic of the standalone presentation exporter, set
`MM4CT_KERNEL_CALL_BUDGET` to a positive decimal count. Exhaustion exits with a
budget diagnostic; the resulting stream is incomplete and must not be treated
as a certificate. The limit starts at recording, excluding input preparation.
Tests check byte identity below the limit, rejection of the interrupted stream,
and invalid limits. This also allows CPU profilers that flush on normal process
exit to inspect a fixed-size prefix without waiting for the entire presentation.

The complete degree-11 run now passes both checkers: **348,787,248 generated/raw
steps / 6,127,838,296 bytes**, streamed without retaining the certificate.
Generator: 577.37 CPU seconds, 1,065,940 KiB peak RSS, 6,432,741 theorem slots;
checker CPU: 63.27 / 50.42 seconds. This includes all 22 original coloring
proofs, nine reflections, and the complete presentation, under 430 fixed
mathematical assumptions. The presentation contributes 327,719,395 calls,
reflection 154,738, coloring/preparation/catalog the remaining 20,913,115.
Source-exclusion closure is 37,799 calls, already included in presentation.
This is one degree's raw certificate, **not a full 4CT size estimate**.
Report: `build/four-color/degree11-bounded-caches/summary.json`.

The earlier unbounded evaluator exhausted even a 3 GiB limit. Block scheduling
and bounded query caches allow the complete run under 1.5 GiB. The proof still
has substantial computational cost; memory improvements are not claimed as
step-count reductions. Tiny degree-5 pruned output remains byte-count/step-count
identical (generated calls rose from 3,761,078 to 3,818,533).

## Large-run entry point (full run pending)

Build the ordinary batch tools, independent checker and the local CaDiCaL first:

```sh
make four-color-replay-tools
python3 prover/four-color/experiment/full-replay.py \
  --plans PLAN5 PLAN6 PLAN7 PLAN8 PLAN9 PLAN10 PLAN11 \
  --plan-only --input-budget-mib 1152 \
  --output build/four-color/full-input-inventory-NEW
```

After all seven current archives exist, remove `--plan-only` to request actual
replay. Set `--memory-mib` and `--seconds` to suitable limits on the server.
`--input-budget-mib` bounds total expanded presentation bytes; disk preflight
retains the local 5 GB ceiling. The driver validates archives first, adds the
four uniform source cases, and selects the union of actual referenced original
and mirrored configurations. Unused catalog entries need no proof; every
reference used by a consumer must resolve to a proved exact source.

The complete seven-archive inventory has now run: **1,165,366,198 expanded
presentation bytes**, all **633 original configurations** and **538 reflected
configurations** after closing source dependencies. This is an input inventory,
not a proof. The temporary expanded files are removed after the run. Use the
explicit 1152 MiB input budget above; the conservative 512 MiB default is too
small for the full set. Report: `full-input-inventory/inputs.json`.

`diagram-batch.py --four-color P5 P6 P7 P8 P9 P10 P11 --uniform-bound INPUT`
is the underlying entry point. It builds a one-universe experimental snapshot,
declares the fixed mathematical interfaces, prepares all input definitions,
and names the **original** challenge before recording. All components and
their final assembly are proved in that one recording. No saved component is
imported as an additional axiom. Raw proof bytes stream to both checkers using
bounded backpressure; counters/hash and failure statuses are retained.

A successful full run retains `challenge.umd`, `inputs.json`, per-degree and
uniform-bound reports, fixed-interface inventories, and the measured certificate
size/hash. It does not retain the large proof stream. Streaming bounds disk, not RAM: all
component definitions are currently prepared before recording. Full resource
usage and higher-degree coverage remain to be measured rather than inferred
from the small tests.

Each batch now retains `run-inventory.json` (command, reference checksums,
source hashes including uncommitted files, and exact executable hashes),
`rebuild-commands.txt`, `prepared-inputs.json`, and `result-files.json`.
The rebuild commands describe the current Make configuration; they do not
attest the flags used to build an older binary. Reference checksum mismatches
fail before the expensive processing. These records are provenance, never
proof evidence. The archive-only full-run inventory verifies the same pins.

After preparing each graph, the driver deletes its search tables, original
and untrimmed witnesses, CNF, and other discarded intermediates. Only the
trimmed witness, diagram bundle, LRAT and structural witness remain until the
shared proof consumes them. Their sizes/hashes are recorded before cleanup,
including the discarded CNF's hash. This reduces accumulation but does not
bound the sum of the still-required inputs: a full server run must allow for
that sum and all prepared definitions. The input-budget option bounds expanded
presentation files only, not all coloring inputs or total process memory.

To inspect and freeze the experimental starting dump before replay, run the
same `full-replay.py` command with `--prefix-only` and a fresh output directory.
It saves `challenge.umd` and `fixed.assumptions` (slot and four-symbol body),
and explicitly reports `proven: false`. Then run with
`--load-prefix PREPARED/challenge.umd` and another fresh output directory.
The generator reconstructs its C-side preparation, checks the complete dump
byte-for-byte, restores the kernel from the supplied dump, and only then starts
recording. This strict interface requires the same inputs, options and build;
it is not a general theorem-state importer. No computational result enters the
prefix. A mismatch fails before opening the proof stream.

The two-configuration regression reloads a 1,031,428-byte prefix and obtains a
byte-identical fresh/loaded proof: 2,534,002 raw steps / 32,837,030 bytes, checked
by both kernels. Corrupt and wrong-input prefixes are rejected. The bounded
final-path test also uses a separately built one-universe prefix.

For bounded integration, `--four-color-prefix P5 [P6 ...]` accepts one through
six consecutive roots. It uses the same exporter and final consumer, but its
challenge explicitly implies 4CT from the missing degree exclusions. This is
the mode exercised by the live regression, not a way to bypass the missing
computations in an unconditional proof.

To test a complete presentation independently of the coloring cost, use:

```sh
MM4CT_PROOF_MEMORY_MIB=1536 MM4CT_PROOF_SECONDS=1800 \
python3 prover/four-color/experiment/presentation-replay.py \
  --degree 6 --from-plan build/four-color/degree6-archive --pipe \
  --output build/four-color/degree6-presentation-NEW
```

This loads and validates the saved proposal, proves every presentation check,
and streams the certificate to both checkers. The conclusion **retains the
configuration exclusions as hypotheses**; none are admitted. It is not the
closed degree theorem supplied to final assembly. The degree-5 regression
matches ordinary file replay exactly: 2,222,895 raw steps / 29,057,040 bytes,
including identical snapshot and certificate hashes. `--pipe` excludes the
memory-intensive optimizing export mode.

Higher-degree bounded coverage now includes one actual hubcap and one actual
Reducible terminal from each of degrees 7–10, preserving each reference base.
All eight pass both checkers: 45,257,526 raw steps / 625,111,106 bytes in total,
with no retained certificates. See `build/four-color/higher-degree-coverage.json`.
These are terminal samples, not complete degree roots. They complement the
scoped-label, mirror, typed-fan and malformed-input regressions.

The resulting profile exposed repeated normalized-index count applications.
The direct backend now retains a bounded set of completed count theorems at
row checkpoints, alongside the existing bounded table/box queries. This adds
no mathematical assumptions. On the first actual degree-10 hubcap, identical
input and prefix with the same binary (`MM4CT_DROP_INDEX_COUNTS=1` disables
the change) measured 21,405,829 → 18,657,507 generated calls and
302,681,387 → 264,898,068 raw bytes. Generation CPU time was 38.12 → 29.71 s,
RSS 423,860 → 427,972 KiB, slots 2,599,717 → 2,649,534. Both checks pass.
The degree-7 first hubcap shrank from 5,751,773 to 5,580,426 calls. Full-root
savings have not been measured; do not extrapolate these percentages.

Use `make build/four-color/presentation-candidate` and
`presentation-replay.py --binary build/four-color/presentation-candidate ...`
to compare changes without replacing an exporter used by an active run.
`MM4CT_PRESENTATION_BINARY=build/four-color/presentation-candidate` selects
that binary for `tests/test-four-color-presentation-scope.py` as well.

## Optional temporary-definition collection

`MM4CT_COLLECT_TEMPORARIES=1` enables collection at audited evaluator
checkpoints. Cached constancy/unary laws no longer keep otherwise unused
definitions alive. Actual retained facts, explicit C symbol roots and imported
definitions remain protected. Dead syntax indexes are pruned; later recreation
uses a fresh symbol and recorded kernel definitions. This introduces no axioms.

In combined replay, collection starts only after all coloring clients stop.
For a final/presentation consumer, their host indexes and proof caches are then
destroyed, while actual exclusion theorems and all future prepared vocabulary
remain protected. The generic conjunction-only mode still keeps its coloring
client's vocabulary for the final join. This does not remove the memory floor
of all prepared input. The environment switch is recorded in run provenance.
Collection remains opt-in.

Matched tests, same inputs/prefix/binary, both checkers:

| Consumer | Calls before / after | Slots before / after | Raw bytes before / after |
| --- | ---: | ---: | ---: |
| Degree-10 first hubcap | 18,657,507 / 18,672,056 | 2,649,534 / 2,390,874 | 264,898,068 / 263,362,533 |
| Complete conditional degree 6 | 41,051,702 / 41,090,204 | 1,528,761 / 1,210,261 | 575,948,050 / 576,441,406 |

Degree-6 peak RSS fell from 269,112 to 220,940 KiB; exporter CPU was
105.27 / 119.00 seconds. The smaller hubcap measured 427,524 / 404,612 KiB
and 33.86 / 24.99 seconds. Runs overlapped a larger replay, so these timings
are observations, not a general speedup claim. The purpose is bounded memory;
recreation added less than 0.1% calls in both comparisons. Smaller slot indices
can reduce encoded bytes even when calls increase.

The actual combined coloring/reflection/uniform-cap/degree-5/final-consumer
fixture also passes, including a separately prepared and loaded prefix:
15,280,037 calls / 211,951,878 bytes, 441 fixed assumptions. Missing degrees
remain explicit hypotheses. Core ownership tests and all malformed scoped and
warmed-cache cases pass. Reports: `collection-comparison.json`,
`collection-degree6-comparison.json`, `collection-final-live-results.json`.

## Full degree-10 presentation and preparation limits

The complete degree-10 conditional presentation now passes both checkers:
1,005,530,770 generated calls / 1,005,530,776 raw steps /
17,609,235,140 streamed bytes. Exporter CPU: 2,051.15 seconds; peak RSS:
2,484,568 KiB; theorem slots: 14,199,769. Kernel and independent checking
used 160.17 and 119.85 CPU seconds respectively. No certificate is retained.
This used bounded count caching but predates temporary-definition collection.
Report: `degree10-count-cache-stream/summary.json`.

All presentation branches are checked, but configuration exclusions remain
explicit hypotheses. This is neither the closed degree-10 theorem nor a full
4CT estimate. Its size warrants further investigation before multiplying the
cost over degrees 7–9.

Host preparation now bounds the SAT subprocess by the requested time/memory
limits and requires UNSAT (exit 20). A workspace watchdog stops the batch at
4 GiB, leaving 1 GiB of local headroom for writes between polls. It is a
watchdog, not a filesystem quota. Process groups are terminated on interruption
and run-owned temporary inputs are cleaned; sources are untouched. On a larger
server, `MM4CT_WORKSPACE_MIB` sets the budget explicitly and is recorded in
provenance. The archive preflight uses the same limit. `make
check-four-color-resources` tests preflight, growth during preparation, cleanup,
and unexpected SAT status. Sharing and final-assembly regressions also pass.

`--memory-mib` and `--seconds` now propagate consistently through coloring
preparation, witness extraction, family selection, SAT, proof generation and
both checkers. Earlier preparation commands silently retained a 1.5 GiB limit
even when a larger exporter limit was requested. These are per-process address
space and per-stage elapsed-time limits, not total machine RAM or a whole-run
deadline; streaming runs three processes concurrently. Degree and full replay
use the same configurable workspace budget. Tests check actual child resource
limits, reject nonpositive limits before creating output, and rerun sharing and
final integration (`limits-resource-check.log`, `limits-sharing-check.log`,
`limits-final-live-check.log`). The default final fixture retains the same
step and byte counts: 15,270,865 steps / 212,302,306 bytes.

The combined fixture also compares retaining/retiring completed coloring
clients, on the same binary and prepared prefix: 15,280,037 / 15,281,118 calls,
211,951,878 / 211,036,418 bytes, 3,174,238 / 2,907,202 slots, and
514,384 / 481,164 KiB RSS. Both checks and prefix reload pass. The small increase
comes from rebuilding some discarded terms; freeing slots reduces encoded
indices. `MM4CT_KEEP_COLOR_STATE=1` retains the old lifetime for comparisons.
Report: `color-retirement-comparison.json`. The closed degree-10 run
started before this change.

The optional `make check-four-color-final-multi` exercises two sequential degree
evaluators with collection enabled. Actual degrees 5 and 6, the uniform cap,
25 original configuration exclusions and their needed reflections are checked
in one recording, loading a separately prepared prefix. Both checkers pass:
71,481,882 generated/raw steps, 1,146,428,941 streamed bytes, 136.53 exporter CPU
seconds, 723,456 KiB peak RSS and 4,015,746 theorem slots. The fixed assumption
count remains 441. Degrees 7–11 are still explicit challenge hypotheses, so this
tests retention and sharing across evaluators, not the full theorem.
Report: `final-live-two-degrees-results.json`. No certificate remains on disk.

The closed degree-10 run also passes both checkers, including live coloring
proofs for all 41 originals and 27 reflections referenced by its presentation.
It uses 430 fixed mathematical assumptions, with no open configuration premise:
1,088,660,130 generated/raw steps, 19,989,936,673 streamed bytes, 2,025.78
exporter CPU seconds, 2,214,812 KiB peak RSS and 10,866,525 theorem slots.
Checker CPU times are 161.87 and 126.41 seconds. The presentation takes
1,012,382,521 calls, reflection 404,491, and the remaining 75,873,118 calls
belong to coloring, shared preparation and catalog handling. These are disjoint
phase totals, not a sum of overlapping per-theorem costs. Report:
`degree10-closed-collection/summary.json`. The binary includes temporary
definition collection but predates coloring-client retirement. This is not a
controlled comparison with the conditional presentation or later binaries.
All large artifacts were removed; only reports and the small prefix remain.

The integrated cf312 exclusion passes both checkers: 14,481,954 raw steps /
207,942,073 bytes, 8.31 exporter CPU seconds, 519,768 KiB peak RSS, 414 fixed
assumptions (`closed-cf312-fixed/summary.json`). Its initial failure exposed a
one-element batch publication bug: catalog bookkeeping emitted helper facts
after the cached exclusion, and the conjunction builder returned that exclusion
without emitting it again. The single-leaf branch now republishes the endpoint
with four kernel calls; multi-leaf/final-assembly paths are unchanged. Cf001
reproduced the original failure and now passes raw, pruned and streamed tests,
alongside the existing mirrored batch regressions (`single-source-regression.log`).

The native build target `four-color-replay-tools` includes `bulk`, which host
witness preparation invokes. Previously the documented handoff command omitted
it and worked only in an already populated build tree. The provenance inventory
now hashes it and records rebuild commands for all native pipeline tools.

Two alternative disjointness traversals were rejected. Reordering OR according
to a host-found right witness cost 19,366,667 calls against 18,657,692; choosing
only an already-proved right witness cost 18,661,008. Both passed the kernels;
the host-witness variant also passed malformed-input regressions. Neither
improved the consumer, so the code was removed. Reports: `disjoint-witness-comparison.json` and
`disjoint-cache-comparison.json`.

## Later diagnostics and direct intersection (2026-11-23)

The old complete conditional degree-7 replay reached its three-hour limit,
not a proof conclusion. Its last trace was 1,681,402,935 calls; it streamed
30,335,299,584 bytes before all three processes were stopped. Exporter CPU was
10,764.16 seconds and peak RSS 1,905,432 KiB. This is an **incomplete stream**,
not a size estimate for the completed root. The temporary input and snapshot
were removed. `degree7-complete-collection/stream-resources.json` records failure.

A bounded CPU profile located about 70% of sampled time in repeated literal-data
classification. Compiled expressions now reuse their previous classification.
The same 40M-call diagnostic prefix and snapshot have identical hashes before
and after; CPU fell from 262.315 to 97.848 seconds. Complete matched degree-5
proofs retain the same bytes. This saves host work, not kernel steps.

[NativeConsumers.md](NativeConsumers.md#native-box-intersection-and-cost-attribution-2026-11-23)
records the separate certificate optimization: direct cons/empty box
intersection, with three fixed input-independent mathematical equations.
The representative complete bound saves 133,132 calls and 2,337,017 bytes;
both checkers pass. Empty and unequal-length cases are additionally compared
against the original indexed definition. This does not replace any concrete
intersection check with an assumption.

The bounded final assembly also passes with the new interface: **15,197,944
generated/raw steps / 210,985,526 bytes**, 444 fixed assumptions. This is down
from 15,270,865 / 212,302,306 with the older interface, but is still conditional
on degrees 6–11. Prefix reload, scoped and typed presentations, corrupt inputs
and guarded consumers pass (`native-meet-integration.log`, `native-meet-tests.log`).
The new `consumers.tsv` report gives disjoint costs at logical row/root level;
lookup tests check that its sum equals the operation profile's exclusive sum.

The subsequent complete conditional degree-6 comparison passes with identical
input and snapshot hashes: indexed/native intersection **41,089,934 / 38,509,673
raw steps**, **576,437,452 / 540,132,495 bytes**, **94.00 / 79.88 CPU seconds**.
Both include the same 1,450,627-call global schema preparation. Source exclusions
remain explicit; this is not the closed coloring consumer. Meet-cache retention
is capped between checkpoints. See `native-meet-degree6-{before,after}/summary.json`.

## Normalized membership consumers (2026-11-23)

The next retained optimization is the exact count/map interface described in
[NativeConsumers.md](NativeConsumers.md#normalized-index-queries-2026-11-23).
One fixed mathematical equation relates totalized index counting to ordinary
counting after mapping `toNat`; finite normalization and membership facts are
proved. Constructor laws are derived from the existing map library. The compiler
transports the equation through `count = 0` once, so rows ask for absence rather
than computing a multiplicity. Query/range caches are bounded and retained
across row checkpoints. Eagerly preparing the entire sorted/permutation theory
was measured, regressed, and is not the default.

Complete conditional degree 6 passes both checkers: **37,592,351 raw steps /
526,704,293 bytes**, compared with 38,509,673 / 540,132,495 before this change.
The new run takes 103.59 CPU seconds; the historical run took 79.88. Same new
binary/input prefix control takes 37,997,999 steps / 532,384,276 bytes /
108.77 CPU seconds. Account for changed preparation when comparing them.

The bounded actual final-path fixture passes with **14,764,414 calls/raw steps /
203,222,544 bytes**, 8.43 CPU seconds, 500,620 KiB RSS and **445 fixed
assumptions**. It still retains degrees 6–11 explicitly. Both checkers, actual
prefix reload, malformed-prefix rejection, guarded bounds and the typed/scoped
presentation regressions pass. Reports: `normalized-index-integration.log`,
`normalized-index-tests.log`, `final-live-results.json` and
`normalized-index-slim-degree6-{v3,control}/summary.json`.

Full degree-7 coverage is now being retried with the checked implementation,
streaming rather than retaining the certificate. Consult Current.md for its
live handle and outcome; starting that run is not proof evidence.

The subsequent incremental cache-retention optimization changes host processing
only. Complete conditional degree 6 has unchanged calls/steps/slots and passes
both checkers, with exporter CPU reduced 116.33 → 63.04 seconds in a matched
comparison. Complete degree 5 also passes exhaustive retention-policy checking.
The actual prefix reload and final-path regression pass
(`incremental-trim-integration.log`). See NativeConsumers.md for full measurements
and fallback conditions. The ongoing degree-7 run uses the earlier binary; its
outcome must not be attributed to this later optimization.
