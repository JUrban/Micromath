# End-to-end computational four-color proof

2026-11-26: the user reports the full computational run and extracted certificate
checked against the experimental prefix. The active next phase is
[mathematical completion](MathematicalPlan.md); [MathematicalDebt.md](MathematicalDebt.md)
records the scope and 613 fixed equations. Pending-run statements below are
historical. The prefix's mathematical assumptions still need proofs.

Status: implementation in progress, 2026-11-23. This is the execution plan after
[structural closure](Current.md). It supersedes the older documents' ordering,
not their definitions or checked results. Checked milestones are recorded below.

Latest assembly milestone: [FinalAssembly.md](FinalAssembly.md). E7/E8 have a
checked conditional consumer for the unchanged final statement, and the E9
large-run driver is wired. Separately prepared experimental prefixes now load
with exact validation and byte-identical replay in bounded tests. Full roots
7–9 and complete final replay/resource measurement remain open. Degree 10 now
has a complete **closed** live-coloring proof (1.089B raw steps / 19.99 GB),
with both checkers passing and no source-exclusion hypotheses remaining. The full
degree-11 root now passes both checkers (348.79M raw steps / 6.13 GB streamed);
see FinalAssembly.md for scope and resource measurements.
These replace the historical "not yet implemented" driver notes below, not
the full verification gates.

The optimized compiler's current constructor/integration coverage and bounded
reproduction commands are in [Coverage.md](Coverage.md). No full-size estimate
or whole-degree verification is inferred from those tests.

## Target and trust boundary

Produce a checked proof of the existing `four-color` challenge, relative to an
explicit, fixed library of admitted mathematical statements. Also produce the
finitary combinatorial core separately. This phase postpones difficult mathematics;
it does not postpone any finite, input-dependent verification.

The final experimental dump may contain universal map, Kempe, contraction,
discharging, certificate-induction and geometric-transport laws. Each law must
have a defined meaning, exact hypotheses and a plausible independent proof.
Its formula must not depend on a graph number, source line, actual search DAG,
coloring, presentation or concrete catalog. Parameterizing a theorem by a catalog
is allowed only if checked catalog premises remain explicit. Neither catalog
reducibility nor unavoidability of the actual catalog is an admissible shortcut.
Existing fixed computational recurrence schemas can remain in this phase; their
instances and finite traversals must be derived, never assumed.

Do not change ordinary axioms or the kernel. Keep assumptions in the isolated
experimental prefix, with a versioned inventory and dependency audit. Define new
mathematical objects in `definitions/four-color/`. Ultimately replacing the
fixed assumptions with proofs must leave the computational consumers unchanged.

Completion means the exact existing challenge, not a conjunction of successful
checkers, an open conditional exclusion, or a new opaque notion of planarity.
The result must be labelled **4CT relative to the listed mathematical assumptions**.

## Current coverage

- All 633 structure/encoding instances checked. The latest survey and fixed
  interface inventory are in SourceCostRedesign.md; these are not coloring proofs.
- Integrated structure/encoding/coloring replay exists, including cf219 and
  smaller fixtures. This is not yet a full checked coloring-catalog run.
- All 480 explicit Reducible and 1,989 Hubcap terminals of `present7.v` have
  been checked under retained exclusions/root hypotheses. These are not a
  closed presentation proof.
- Scoped labels, typed fan splits, rotation/mirror and Similar composition
  have checked implementations. Complete roots 7–9 remain to be replayed.
- Degrees 5, 6, 10 and 11 have closed live-coloring presentation proofs. The universal
  source bound and exclusion of degrees outside 5–11 are also checked. Full
  bounded roots 7–9 and final combinatorial/geometric assembly remain open.

The locally cached reference now includes all seven degree presentations and
the final unavoidability, reducibility and combinatorial assembly modules, pinned
to revision `c1d6b1cd5288bea4b067aac13cdde3c18dffe018`. The reference's actual
[unavoidability assembly](https://github.com/rocq-community/fourcolor/blob/master/theories/proof/unavoidability.v)
uses **present5 through present11**, plus a uniform one-position charge bound
to exclude all larger degrees. Thus importing only presentations 7–11 would
miss two obligations. The added reference files are pinned in `data/reference.sha256`;
do not mix the RSST data route with a different reference's map conventions.

## Integration spine

Use these schematic contracts to design exact Micromath statements in E1.
They are explanatory notation, not newly introduced axioms.

```
shape/encoding(i) + coloringCertificate(i)
    + generic occurrence/contraction/color transport
        -> Excluded(configuration[i])

all checked Excluded(configuration[i])
    + checked discharge tables
    + checked complete presentations for degrees 5..11
    + checked finite premises of the uniform charge bound
    + generic charge/degree mathematics
        -> no combinatorial minimal counterexample

no combinatorial minimal counterexample
    + generic minimal-counterexample reduction
        -> finite combinatorial four-color theorem

finite combinatorial theorem + generic drawing/map/color transport
        -> existing four-color challenge
```

A single integration builder should follow this spine from the outset. Until
its dependencies are supplied it must fail with the missing obligation, never
admit the result. Intermediate builders must preserve source exclusions, label
scope and forced-root hypotheses until the actual evidence discharges them.

## E1 — Freeze exact consumer contracts and reference inventory

Implementation audit: [AssemblyContracts.md](AssemblyContracts.md) identifies
the actual existing endpoints and the color-witness quantification gap. The
degree-generic importer and pinned census now cover all seven presentations.
The integration builder and fixed slot/body inventory are implemented; see
FinalAssembly.md. The remaining whole-run dependency audit is part of E9.

Inspect the reference top-level combinatorial, reducibility and unavoidability
proofs; pin source revision/hashes, catalog order, discharge tables and degree
presentations. Audit constructors/commands in all presentations, not just 7.
Record command counts, labels, reflections and non-presentation degree proofs.
A new command is an explicit coverage task, not ignored syntax.

Define or reuse exact predicates for catalog exclusion, positive-charge hub
exclusion and combinatorial colorability. Audit the existing minimality, graph,
ring, contraction, palette and orientation definitions against these consumers.
Specify each missing fixed mathematical interface separately; do not admit a
single theorem that already packages the concrete 633-case calculation.

Create the integration builder and a machine-readable schema manifest, including
which interfaces are ordinary and which admitted. Audit the proof dependency
closure, not just the number of calls to an admission function. Nontrivial
mathematical proofs are deferred; cheap adapters are ordinary proofs.

**Gate:** exact endpoints and closed dependency graph; all required reference
commands accounted for. Tiny integration fixtures can exercise the plumbing,
but cannot substitute their catalogs for the actual 4CT catalog.

## E2 — Derive the actual per-configuration exclusion

Implemented substep: the default coloring certificate now proves
`!exists(compiledCandidate)`, using actual bits defined from a choice witness.
The finite predicate evaluation is a recorded kernel equality; no new
admissions. Cold context preparation is shared across graphs. See
[AssemblyContracts.md](AssemblyContracts.md#diagram-to-exclusion--selected-input-refutation-implemented).
This closes the former opaque-input quantification gap, **not E2 as a whole**.
The packed-assignment compiler is now checked: `let(pack(bits),P)` equals the
actual program on `round(bits)`. Shared projection descent and native pointwise
templates also reduce the live cf219 selected-input evaluation from 136,771 to
25,396 calls. No new admission; both checkers pass. The graph/contract/order
premises are now translated to the exact clauses by the semantic compiler below.

The semantic predicates graphContractColoring, paletteNormal and
diagramColorCandidate are now defined; their edge/prefix/candidate elimination
rules are proved without admissions. The color-bit codec and native
edge/contraction clause templates are also proved; all 81 finitary challenges
pass both checkers. Direct row instantiation is tested against the actual
DiagramInput program on 4/7/32/100 vertices, with arbitrary color data.
These establish the fixed conversion from color equality/inequality to clauses.
The actual edge/contraction consumer is now tested on cf001/cf004/cf219:
native structural queries prove adjacency, contraction status and vertex-name
readbacks. One fixed relabelling/color transport schema retains the structural
check and encoding conclusion as hypotheses; all finite queries are proved.
The result has only the actual decoded graph's contracted-coloring premise.
The current optional consumer uses the non-indexed structural checker.
The complete base-CNF compiler is now checked on cf001/cf004/cf219, including
all one-hot and palette clauses in exact SAT order. Its public entry point is
`compile_semantic_input` in `prover/four-color/semantic-input.cpp`. The result
retains the actual graphContractColoring and paletteNormal hypotheses. Two
additional fixed interval interfaces supply palette expansion; all concrete
interval traversals, bounds and table reads are proved. Both checkers pass,
including arbitrary color data depending on X and Y; deleting a needed prefix
literal is rejected. The isolated five-assumption inventory is graph independent.
Color/descriptor correspondence is now checked by `BitPathCompiler` and
`BoundaryInputCompiler`. The former compiles each path once and consumes shared
native projection facts; the latter proves every boundary row. Three fixed
boundary-agreement interfaces remain mathematical admissions. Together with
the base-CNF compiler and packed evaluator, `compile_candidate_input` proves
`diagramColorCandidate(...) -> exists(P)` with an actual bit-tuple witness.
It is independently checked on cf001/cf004/cf219 and arbitrary X/Y color data.
The optional live semantic mode consumes the existing Kempe/LRAT `!exists(P)`
result and concludes `!diagramColorCandidate(...)`; cf001/cf004 pass both
checkers under 413 fixed mathematical assumptions, with no computational
instance admitted. cf219 also passes both checkers with raw streaming:
11,896,588 steps / 163,783,741 bytes, 434,832 KiB peak exporter RSS. Compact
export exceeded the unchanged 1.5 GiB address-space cap; its size is not claimed.
Final assembly takes 42 calls. See Current.md for costs and reproduction.
The occurrence transport is now connected by `diagram-batch.py --exclude`:
actual checked structural/encoding facts specialize one fixed mathematical
interface, supplying an existential semantic coloring from a hypothetical
minimal occurrence. Ordinary quantifier/Boolean proofs refute it using the
live candidate result and conclude the unchanged `GB_EXCLUDED(D)`.
Both checkers pass cf001/cf004/cf219 under 414 fixed assumptions. No computational
instance is admitted. See AssemblyContracts.md for the exact deferred argument.
E2 still needs reflected-source transport, sharing across graph instances and
the indexed structural adapter; catalog-wide execution belongs to E6.

The historical combined certificate ended with disconnected structure/encoding
facts and a Boolean obstruction. The new exclusion mode connects it to
`Excluded(configuration[i])` using the following generic mathematical argument:
minimality supplies a coloring of the strictly smaller contracted map;
encoding and palette normalization supply the SAT premises; checked interior
extensions/Kempe closure and LRAT yield contradiction.

Check that the lex-normalization premise is discharged by a universal palette
transport theorem. It must not restrict the final theorem to lex-minimal input
colorings. Reflected/oriented source exclusions must come from proved generic
transport, with the concrete orientation checked.

**Gate:** actual exclusion results for cf219, a small fixture and a
contraction-dependent configuration; both checkers, plus corrupted graph,
contract, ring and palette witnesses rejected. No extra per-instance admission.

## E3 — Close the complete degree-7 presentation

Use the existing typed importer and native consumers. Preserve the two-part
invariant `(base, concrete part)` and scoped label environment. Compile all
2,649 splits, including 306 fan splits and 293 base fallbacks; connect all
181 Similar leaves to actual earlier proofs. The existing 1,989 hubcaps and
480 Reducible leaves supply terminals, with their hypotheses still explicit.
These counts are the current pinned degree-7 census, not counts for other files.

First finish one enclosing subtree whose Similar dependency crosses the earlier
fixture boundary. Then compile the whole root. Prove complementary children,
checked typed updates, exact scope transitions and valid rotation/mirror
transport through prepared generic rules. Root labels must be empty; discharge
forcedness from the actual initial part and the minimal-counterexample laws.

**Gate:** a root theorem excluding a positive-charge degree-7 hub, with only
catalog exclusion premises and fixed mathematical assumptions. Every command
has a checked role; omitted siblings, escaped labels, cycles, wrong bases and
unjustified root forcing fail. A whole-source parse is not this gate.

## E4 — Cover all remaining bounded degrees

Degrees 5 and 6 now pass as **closed** consumers. Degree 5 uses live cf001/cf002/cf005 exclusion
proofs in one shared recording: 2,082,979 exported steps / 28,567,402 bytes.
Its 49 reference commands and source-exclusion discharge are checked by both
checkers. Degree 6 combines 20 live original exclusions, 14 checked reflections
and its complete reference presentation: 55,573,711 raw steps / 886,259,371
bytes, streamed to both checkers without saving the certificate. Its 430 fixed
assumptions contain no generated instances. See Current.md for reproduction.
Degree 11 subsequently passed as a closed consumer (see FinalAssembly.md).
Degree 10 has a complete conditional presentation proof, with source exclusions
retained. Closed degrees 8–10 remain open (degree 7 is E3).

Parameterize the currently hard-coded seven-sector importer and consumers by
hub degree. Port reference proofs for 5 and 6, then 8 through 11. Follow their
actual proof structure: do not force a mathematical small-degree argument into
a fictitious presentation tree. Nontrivial generic small-degree mathematics can
be admitted; every concrete rule match, split and finite enumeration is checked.

Reuse prepared rule selection, typed part, quiz and native-bound interfaces.
If a new command appears, implement its universal rule and its witness checks,
then test it on the first real consumer before full replay.

**Gate:** separately checked positive-charge exclusions for every degree 5–11,
with complete per-file coverage manifests and compatible catalog/rule nodes.

## E5 — Close unbounded degree coverage

**Checked (2026-11-23), relative to fixed mathematics.** `uniform-replay.py`
checks the four source-rule bounds, actual rule-arity support and unrestricted
initial parts, closes their source premises using live coloring/reflection
proofs, and applies the conditional mathematical charge-cap law. Both checkers
accept the exclusion of every degree below 5 or at least 12: 13,928,146 raw
steps / 192,640,538 streamed bytes under 427 fixed assumptions. See
AssemblyContracts.md for exact hypotheses and negative tests.

Follow the reference's uniform one-position score bound and charge cap, rather
than enumerating increasingly large hubs. Generate certificates for the finite
rule-specialization/bound cases required by that bound. Check the finite source
rule arity support once; use a generic law outside that support.

The reference uses the bound 5 with the charge expression `60 - 10*d` to
restrict positive charge to degrees below 12; minimal-counterexample structure
supplies degree at least 5. Keep the generic charge estimate and geometric
transport admitted, but verify its concrete rule-table premises. Do not admit
an unconditional degree cutoff justified only by an untrusted program.

**Gate:** all natural hub degrees partition into the checked cases 5–11 and
symbolically excluded lower/upper ranges, with no finite sampling argument.

## E6 — Replay and summarize the full reducibility catalog

Run the integrated E2 exclusion builder for all 633 configurations. Reuse shared
mathematics, size/shape recipes, palette maps and finite matching-cover theorems.
Generate each graph's coloring/Kempe/SAT evidence; structural success alone does
not close an entry. An unsupported or resource-failing entry remains open.

Build a balanced catalog theorem whose leaves are the actual exclusion results.
Check exact catalog length, entry identity and range partition; no missing,
duplicated-as-replacement or mismatched entry may pass. Consumers should obtain
an exclusion by a short shared projection path, not scan the catalog each time.

**Gate:** all 633 exclusions checked and one checked catalog summary. Full cost
is measured from shared preparation, not extrapolated from cf219 or obtained by
adding overlapping cold-run totals. This is the expensive execution gate and
may require streaming or a server, not relaxed checking.

## E7 — Discharge exclusions and assemble combinatorial 4CT

First consumer checked: the live cf001 exclusion closes a real guarded bound,
with 34 calls for source-premise closure. A cf004 substitution is rejected.
The proved catalog summary round-trips actual original/reflected source facts
(including duplicate-branch import). Reflection transport is checked on
cf001/cf004/cf219 using one additional fixed mathematical lemma and proved finite
table relations. Full catalog population and presentation consumers remain
open beyond degrees 5, 6, 10 and 11. The complete degree-5 consumer now closes using actual
cf001/cf002/cf005 exclusions in a shared semantic recording. All its algorithmic
source premises are discharged; fixed mathematical interfaces remain.
See [AssemblyContracts.md](AssemblyContracts.md).

The final producer now also passes a two-degree integration: actual coloring
exclusions for 25 configurations, reflections, uniform cap, then complete roots
5 and 6, with temporary collection between consumers and a separately loaded
prefix. Both checkers accept the conditional geometric result; degrees 7–11
remain explicit hypotheses. It uses the same 441 fixed mathematical assumptions
as the one-degree fixture. `make check-four-color-final-multi` reproduces it;
see `final-live-two-degrees-results.json` and FinalAssembly.md for costs.

Feed the E6 summary to presentation/quiz consumers and discharge every retained
source exclusion with the exact graph and orientation. Combine E3–E5 with the
fixed Euler/charge-conservation and positive-charge-existence laws. Derive no
minimal counterexample, then use the generic finite minimality reduction to
obtain the finite combinatorial theorem, including empty/disconnected cases.

**Gate:** one checked finitary conclusion relative only to the global manifest.
No root forcing, score bound, occurrence, coloring, catalog or branch hypothesis
remains open. Do not replace these obligations by new assembly assumptions.

## E8 — Reach the existing geometric challenge

State the generic continuous-drawing-to-map, dual/color-transport and finite
reduction interfaces precisely. Their difficult proofs remain admitted in this
phase. Handle arbitrary finite vertex labels, isolated vertices, bridges and
disconnected graphs; keep map face-coloring distinct from graph vertex-coloring.
Instantiate and compose these interfaces with E7 to prove the unchanged
`four-color` challenge (and supplied-embedding variant where useful).

**Gate:** both checkers accept the original challenge from the experimental
prefix. The combinatorial certificate remains finitary; only the geometric
adapter needs the universe strength of the existing challenge.

## E9 — Whole-proof audit and reproducible run

Provide one driver for E1–E8 with explicit resume points and a final audit.
Run independently from the experimental prefix, not a theory dump that silently
trusts earlier computational results. Test continued/reused generation too.
A resumed state is a speed optimization: the final certificate or replay chain
must include proofs of the results loaded from it. Metadata and report hashes
are not evidence to the kernel.

Audit the fixed admission dependency closure, all 633 entries, every bounded
degree root and the unbounded-degree premises. Fail on an unlisted admission,
missing component, incompatible source identity or unsatisfied final hypothesis.
Run both checkers and record the exact final theorem and prefix hashes.

**Gate:** end-to-end experimental 4CT, with all finite processing certified and
only the enumerated global mathematical obligations deferred. This is the point
at which “only mathematical proofs remain” becomes accurate.

## Proof cost and resource design

- Prepare global recipes once; no binder proofs or general induction per graph,
  search node or presentation branch. Use native application equations in the
  exact consumer shape, with no hidden runtime unfolding.
- Use one canonical data representation and shared balanced tables. Cache proved
  subtree views and only requested accesses; branch updates share unchanged
  subtrees. Avoid repeated whole-box/list equality and normalization scans.
- Prove each local DAG node once for its exact hypotheses. Deduplication keys
  include base, concrete part, label scope, excluded-rule state and bound.
  Similarity of host data alone is not a transport proof.
- Retain component summaries and still-needed labels; release local derivations
  after their last consumer. Offline reference counts schedule scratch release.
- Measure preparation, rule/shape specialization, terminal work, presentation
  composition, catalog projection and final assembly separately. Report calls,
  exported steps, bytes, time, peak slots/RSS and complete input coverage.
- First measure one real cross-label subtree and one complete degree root.
  Fix repeated scans/conversions before multiplying them over all presentations.
  Do not substitute a cheaper SAT task for the actual consumer.
- Keep workspace below 5 GB. Stream or compress certificates and check/delete
  completed artifacts; retain compact reports and necessary continuation state.
  If a single live run cannot fit, explicitly use a server or design a replay
  stream. Do not treat independently checked chunk summaries as trusted axioms.

## Local development versus the full export

Resource staging, updated 2026-11-22: finish all implementation and bounded
integration work locally **before** running the full, potentially tens-of-GB
certificate. Defer nontrivial mathematical proofs as well. The workspace is
currently about 2.2 GB; the 5 GB ceiling remains in force. Cumulative bytes
processed are not retained disk usage.

| Work | Local validation | Deferred expensive validation |
|---|---|---|
| E1 contracts, definitions, source census, fixed assumption dump | Complete | None apart from final inventory audit |
| E2 actual configuration exclusion | Small cases, cf219, contraction and symmetry cases, sequentially | All 633 coloring/reducibility certificates |
| E3–E5 all presentation commands, degree cases, symbolic cap premises | Full source census; bounded checked subtrees covering every operation and dependency shape; full roots when resource limits permit | Any complete root requiring excessive live resources |
| E6 catalog summarization and shared replay | Actual small ranges, uneven ranges and cross-batch reuse; missing/duplicate entry rejection | Full catalog instantiation |
| E7–E8 final combinatorial/geometric assembly | Checked generic assembly with explicit component hypotheses; genuine miniature fixtures | Discharging every component with the complete actual catalog and presentation proofs |
| E9 driver, streaming, counters, resource/error handling | End-to-end bounded runs, including broken/truncated streams | Full original 4CT challenge replay and measured total size |

Implement the complete degree importers locally, not just the part exercised
by degree 7. Small witness coverage must include cross-subtree Similar labels,
base fallback, fan introduction, reflections, contraction, all terminal kinds,
and the finite cases of the high-degree argument. Obtain a complete host-side
coverage census without emitting a full kernel certificate. This establishes
implementation coverage only, not that all instances have passed replay.

Develop E6–E9 consumer code before the full E6 run. A generic assembly theorem
may retain its actual catalog/presentation hypotheses, with no new instance
axioms. Never test the unchanged 4CT challenge by adding catalog reducibility,
completed presentation roots or 4CT itself to the trusted prefix. Such a test
would bypass precisely the computation being implemented. Small fixture
conclusions and conditional assembly tests must be labelled accordingly.

### Deliverable before a large run

The command sequence in FinalAssembly.md now implements:

1. An experimental `.umd` containing the chosen ordinary axioms, definitions,
   the fixed admitted mathematical library and the **original 4CT challenge**.
2. A generator capable of loading that exact dump and emitting one `.ump`
   proving the challenge, including every computed component and their assembly.
3. Pinned reference/input manifests, source and binary hashes, commands,
   current rebuild configuration, assumption inventory and result/dump hashes.
   Historical binary compiler flags are not inferred from the current Makefile.
   Bounded regression results remain separate from the full-run report.

Both generator and checker must use that same prefix. Challenge symbol layout
and all preparation must be finalized before recording; no late admissions or
unproved continuation facts may silently enter the prefix. Generic mathematical
schemas can have parameters, but are independent of the concrete catalog.

The handoff status is **pipeline implemented and bounded-tested; full replay
pending**, until the complete run succeeds. This deliberately leaves the E6–E9
full verification gates open while finishing their implementation.

### Stream and size measurement

The main checker already accepts proof input `-`; the independent C checker
reads the proof on stdin. The recorder accepts `FILE *`. The current experiment
drivers create prefix-named files, with `--pipe` using a FIFO and bounded relay
to both checkers. This path is tested with ordinary and conditional final
consumers; the full theorem replay is still pending. Keep diagnostics
and reports separate from the binary proof stream.

Use a bounded-buffer counting/hash relay between generator and checker. Report
actual emitted `.ump` bytes, emitted step count, generated calls, checker result,
and producer/consumer exit status; do not substitute generated calls for export
size. If compressed, count both uncompressed proof bytes and compressed wire
bytes. Test backpressure, early checker failure, truncation, broken pipes and
final flush errors. Preserve all subprocess failures; the success of a final
`wc` or hashing process is not proof acceptance.

Two checkers can consume a tee with bounded buffers when their combined memory
fits, or replay reproducibly on a second run and compare proof hashes. Do not
write an unbounded spool to permit a slower consumer. The existing optimized
recorder may retain dependency information even when its output is a pipe;
raw streaming avoids that optimization storage but can enlarge the proof.
Compare modes on real bounded cases and implement bounded proof/slot lifetimes
where necessary. A pipe saves disk, not generator/checker RAM, CPU or certificate
bytes. Measure all of them before choosing local execution versus a server.

For local development, keep only the active prefix/continuation, one bounded
certificate when inspection is necessary, and compact reports. Generate/check/
delete source witnesses, CNF, LRAT and component dumps sequentially as well;
streaming the final `.ump` alone does not bound these intermediates. Use the
remaining disk headroom as a hard run limit, not a target to fill. No large full
catalog export is part of this local phase.

The full run should share prepared mathematical and combinatorial recipes once.
Report non-coloring and coloring work separately; verify that presentation
composition and catalog access do not introduce repeated scans. Color dominance
is a design target to measure, not an assumption or a reason to omit costs.

## Execution order and next action

The [machine-readable obligation DAG](end-to-end-plan.json) records the same
contracts and dependencies for `tools/proof-plan.py`. Its nodes have no ordinary
theorem registration: the current builders belong to the isolated experimental
pipeline, with fixed mathematical assumptions. Current checked coverage is
reported above and in Current.md, not inferred from DAG registration.

Logical dependencies remain E1 → E2 → E3 → E4 → E5 → E6 → E7 → E8 → E9.
Implementation proceeds through **all nine** using bounded fixtures first;
full E6 catalog export and full E7–E9 replay are deferred to the large run.
E6 consumes E2; E3–E5 can initially retain catalog exclusions to avoid rerunning
expensive coloring while developing presentation coverage. E7 discharges them.

The next tasks are bounded higher-degree coverage and the large-run resource
audit. All integration consumers are implemented. Full roots 7–9 and the
combined final replay remain unverified. No further general structural-library
campaign is required; hard global mathematics stays deferred.
