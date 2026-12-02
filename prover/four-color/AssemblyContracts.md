# Computational assembly contracts

Status: interface audit, 2026-11-22. These are the consumer contracts for
[EndToEndPlan.md](EndToEndPlan.md), not new assumptions or a completed 4CT.
The established mathematical definitions remain authoritative.

## Existing endpoints to reuse

| Consumer | Existing defined operation | Meaning / retained premise |
|---|---|---|
| Configuration exclusion | `GB_EXCLUDED`, `configurationExcluded(D)` | For every pair (minimal map, anchor), the source map and ring decoded from D do not occur there |
| Scoped presentation | `PS_CONCLUSION(P)` | Actual source exclusions imply forced(rootBase,rootBox) implies successful(rootBase,hub) |
| Valid positive-charge hub | `PS_VALID(n,(M,h))` | M is minimal, h is a dart, face cardinality is toNat(n), and actual discharge charge is positive |
| Closed degree root | `PR_CONCLUSION(P)` | The same actual source exclusions imply `excludedPositiveChargeArity(hub)` |
| Degree exclusion | `PR_EXCLUDED_ARITY(n)` | All map/anchor pairs fail PS_VALID(n,...) |
| Combinatorial core | `mapEligible`, `mapColorable`, `minimalMapCounterexample` | Existing finitary map conventions, not a new notion of planar drawing |
| Geometric challenge | `challenge.fourcolor.four-color.v2` | Finite simple plane graphs have chromatic number at most four |

Configuration consumers receive the actual structural data. Reflected maps
keep separate data and use the proved reflection transport with checked concrete
correspondence. A source name must never supply an exclusion theorem.

## Supplying actual configuration exclusions — first consumer checked

The M6 native path proves `configurationExcluded(D)` from the finitary
foundation for the checked cf001 and cf004 fixtures, including the reflected
cf004 entry. Structural, encoding, boundary, palette and occurrence providers
all use ordinary theorem getters. The actual kernel closure uses the computed
candidate clauses and the SAT/Kempe refutation. Both checker runs have empty
fixed-assumption inventories. See [M6.9](M6-Sol.md#m69--providers-direct-compilation-and-regressions)
for the fixture and cost records. The following discharging examples retain
their own consumer interfaces.

`prover/four-color/exclusion-catalog.{h,cpp}` owns proved native
`true = configurationExcluded(D,D)` facts indexed by the **complete source
term**, not its catalog name. It can pack a balanced conjunction and reload
proved conjunctions; imports split each distinct subtree once. Duplicate entries
require no new proof steps. A missing source, including an unproved reflection,
is an error. No theorem is imported as an additional assumption.

`GroundCheckFamily.exclusion` enables closure of the existing conditional
consumer. The native evaluator proves its complete exclusion premise, calling
the catalog only at actual source leaves. The assembler then discharges the
premise by kernel reasoning. It never treats a structurally checked source as
an excluded source. Currently the live integration exercises `GB_MAP_CONCLUSION`;
full presentation safe-hub folds and complete degree-root closure remain next.

The cf001 live coloring/structural proof now closes the real first discharging
bound (site 2, net inflow at most 5 in the documented degree-7 part). Its previous
configuration-exclusion premise is gone; the usual minimal-map/hub/part
hypotheses inside the mathematical statement remain. Both checkers pass.
Supplying cf004's live exclusion to that same bound is rejected by exact source
lookup. Duplicate conjunction import and a forced definition collection between
the coloring and consumer phases are also tested.

Run the default measured path with:

```sh
python3 prover/four-color/experiment/guarded-bound-input.py build/four-color/bound.input
python3 prover/four-color/experiment/diagram-batch.py --bound build/four-color/bound.input \
  --configurations cf001 --memory-mib 1536 --output build/four-color/NEW-RUN
```

Measured: 3,101,517 generated / 1,798,630 exported steps / 24,617,460 bytes,
2.07 s exporter wall time, 421,188 KiB peak RSS. The bound phase adds 830,182
calls including its structural checks and new reusable recipes. Supplying the
one actual exclusion and discharging its premise costs **34 calls**. Prefix:
417 fixed assumptions: the earlier 414 plus the bound's existing three generic
interfaces (local induction, map transport, source-quiz soundness), not new
per-instance assumptions. Report: `build/four-color/catalog-bound-live/summary.json`.

Prepared structural evaluators now root their pending recipe endpoints and
gate plans while another component runs. SAT's definition collection previously
removed these unproved-yet-needed definitions. Roots end with the evaluator;
the change does not disable collection or keep all earlier temporary theorems.

## Reflected exclusions — checked finite transport

`definitions/four-color/reflection.{h,c}` defines a finite correspondence check
on `(D,D')`. It inspects exactly the edge, node, face and ring fields used by
`configurationExcluded`; auxiliary structural witnesses are not part of this
relation. Writing E,N,F for the original permutations, its rows establish

```
E' = E, E(E(i)) = i,
F'(F(i)) = i,
N'(E(N(i))) = E(i),
ring'[j] = E(ring[length(ring)-1-j]).
```

All permutation table lengths agree, ring lengths agree, and every read used
as a dart index is checked in range. On a finite domain the left-inverse
conditions establish the required inverse permutations. There are two linear
folds: one over darts, one over the ring. The recorded proof checks every row;
the host's reflected graph is just a witness proposal.

One additional **fixed mathematical** schema remains admitted:
`reflectionCheck(D,D') -> (configurationExcluded(D) -> configurationExcluded(D'))`.
Its deferred argument reflects any alleged ambient minimal-counterexample map
and its preembedding. Reflection preserves planarity, colorability, size and
minimality; it reverses the source and ambient face permutations together and
transports the ring/kernel. Reflecting twice recovers the original occurrence,
contradicting its exclusion. No concrete table relation is admitted.

`diagram-batch.py --reflect` proves the original exclusion from its live
coloring certificate and applies this transport after checking the tables.
The final challenge is the reflected exclusion. The catalog imports both
actual source facts through a balanced conjunction. A folded projection
endpoint is opened by one explicit kernel substitution, without unfolding
the exclusion or graph. An export regression ensures the final recorded fact
is the challenge, not the last catalog-import helper.

Both checkers pass cf001/cf004 and cf219. The small normal runs cost:

| Configuration | Generated | Exported | Bytes | Reflection phase calls |
|---|---:|---:|---:|---:|
| cf001 | 2,294,821 | 1,090,772 | 14,526,315 | 24,784 |
| cf004 | 2,365,202 | 1,139,019 | 15,273,778 | 28,370 |
| cf219 (raw) | 11,947,587 | 11,947,593 | 164,499,147 | 45,046 |

The reflection phase includes 7,045 reusable recipe-preparation calls and
1,499 Boolean-preparation calls. Actual source-exclusion closure costs 26
calls. cf219 adds 46,052 raw steps / 652,211 bytes to its original-exclusion
endpoint. The isolated prefix has 415 fixed mathematical assumptions.
Reports: `build/four-color/reflection-final/summary.json` and
`build/four-color/reflection-cf219/summary.json`. Reproduce:

```sh
python3 prover/four-color/experiment/diagram-batch.py --reflect --raw \
  --configurations cf219 --memory-mib 1536 --output build/four-color/NEW-RUN
```

Regression checks mutate each of the four relevant tables, truncate a table,
and reverse the relation while leaving its required source exclusion unproved.
All must fail. The fixed-schema fingerprint compares definition DAGs rather
than allocation-dependent node numbers; it is diagnostic, never proof evidence.
Degree 5 uses cf001, cf002 and cf005, so its assembly needs the shared semantic
catalog described below; a single-source integration cannot close it.

## Complete degree 5 — live catalog consumer

`flip-certificate --batch-exclusions MANIFEST PREFIX [PRESENTATION]` records all
semantic configuration exclusions in one kernel session. Manifest rows contain
`witness bundle lrat structural-input`. The prefix declares each fixed global
schema once; repeated components reuse actual kernel facts. The optional
presentation is prepared before recording and closes against the resulting
`ExclusionCatalog`. Missing sources fail even when all supplied coloring and
presentation witnesses are otherwise valid.

`degree-replay.py --degree 5 --output DIR` compiles the whole reference source,
finds cf001/cf002/cf005, builds their live coloring inputs and checks the combined
proof with both checkers. Its final statement is the existing
`excludedPositiveChargeArity(5)`: no minimal-counterexample map/anchor pair has
positive charge at degree 5. The configuration-exclusion premise is discharged;
this is not just another conditional presentation proof. The existing 49-command
presentation is unchanged. In particular its 10 Similar leaves, 10 hubcaps and
five direct Reducible terminals still require their original checked witnesses.

The isolated prefix has 429 fixed mathematical assumptions: 414 used by semantic
coloring exclusions and 15 existing presentation interfaces. The two newly
evaluated safe-hub folds have ordinary proved recurrence equations, not new
assumptions. Catalog lookup is by actual source node. Names extracted by the
driver only propose the input set; omitting cf005 is rejected by the proof.

| Recording | Generated calls | Exported steps | Bytes |
|---|---:|---:|---:|
| Three exclusions, separate cold runs | 7,031,620 | 3,377,412 | 45,164,300 |
| Same three exclusions, one shared recording | 2,869,388 | 1,444,435 | 19,465,991 |
| Shared exclusions plus complete degree-5 consumer | 3,761,071 | 2,082,979 | 28,567,402 |

The complete run takes 2.47 s exporter wall time, 426,400 KiB peak RSS and
741,477 theorem slots. The presentation phase costs 894,320 generated calls:
184,555 reusable recipe preparation, 32,920 Boolean preparation, 4,060 constant
preparation and 672,774 evaluation/assembly (component costs overlap that last
number). Exactly three actual exclusion queries close the final premise in
660 calls. Summing per-graph cold preparation would greatly overstate the cost.
Reports: `build/four-color/degree5-catalog-checked/summary.json` and
`build/four-color/degree5-live-checked/summary.json`.

Two integration fixes matter for continued catalog development. Batch encoding
metadata is indexed per source rather than reusing a single code identifier.
Shared prefix schemas have an explicit owner: a temporary compiler may return a
schema unchanged, but releasing that temporary must not free the schema before
the next graph. Graph-local scratch remains reclaimable. Projection wrappers
and safe folds are handled through their prepared native interfaces; there is
no fallback to unfolding the quantified exclusion definition.

The runner deletes large artifacts after checking and retains compact reports.
`--shared-exclusions` on `diagram-batch.py` compares separate/shared catalog
costs; `--presentation FILE` additionally closes a supplied complete root.
Reflection transport is integrated into the shared multi-graph degree runner.
Alternative quiz roots retain the same source, with their traversals checked.
Nested range-split matches contribute all their source names to the proposed
manifest; exact kernel facts are still required at every catalog lookup.
The `s VALUE` input constructor marks embedded source tables so interval-box
consumers do not choose a different list layout for contraction-edge pairs.
It changes only term construction, introduces no assumptions, and avoids an
otherwise unnecessary equality adapter. Both source records must remain the
same actual kernel node.

The shared runner supports `--shared-only` (no duplicate cold comparison) and
`--pipe` (raw export directly to both checkers). Streaming uses a bounded
256 KiB buffer; receipt of proof bytes signals that the snapshot has finished,
and a single deadline covers startup, generation and checker backpressure.
Raw file and pipe proofs have identical hashes on the mirrored-source test.
Degree 6 is now also closed: 20 original exclusions plus 14 checked mirrors,
430 fixed assumptions, 55,573,711 raw steps / 886,259,371 bytes. Both checkers
accept the streamed proof; exporter peak RSS is 1,066,120 KiB. Presentation
cost is 34,275,078 calls (184,448 schema preparation, 176,254 constants,
32,913 Boolean preparation, 33,881,452 evaluation/assembly, 11 other calls).
Its 32 source queries close the final premise in 31,883 calls, included above.
Reflection takes 229,898 calls; the remaining 21,068,735 calls cover original
coloring/exclusion and shared setup. These are generated/raw costs, not a
dependency-pruned certificate estimate. Report:
`build/four-color/degree6-canonical-pipe/summary.json`.
The complete presentations for degrees 7–11 remain open. The uniform
degree/charge assembly is now checked below. These milestones do not establish full 4CT.

## Closed root transport — implemented

`presentation-root.c` checks a valid typed initial part: n>=5, exactly n plain
sectors with every range [5,infinity), and rootBase equal to its decoded box.
It consumes the **derived** PS_CONCLUSION, not an unproved branch acceptance.
A single input-independent mathematical implication transports these facts to
PR_CONCLUSION. It says that every valid minimal-counterexample hub fits this
initial part and that equal root/base fit makes forcing reflexive. The general
map/degree argument is deferred. The concrete part and all presentation nodes
are checked in the recorded proof.

The additional mathematical schema is declared before reading instances.
The old scoped induction schema is reused as a component. The two new scan
recurrences are ordinary shared fold proofs. No root-specific axiom is added.
`--root-test` verifies only initial-part recognition; it cannot supply a degree
exclusion. `--closed-root` requires the actual complete scoped certificate.

Checked complete degree 5: all 49 source commands, including 10 Similar leaves,
10 hubcaps/30 bounds and 5 direct Reducible terminals. Both checkers accept the
conditional degree exclusion. The original scoped proof cost 2,162,880 calls /
2,162,886 raw steps / 28,237,376 bytes. Root closure costs 2,164,258 calls /
2,164,264 raw steps / 28,258,040 bytes: +1,378 calls, of which +626 are schema
preparation, +204 Boolean preparation and +548 evaluation/assembly. These are
raw recordings of the same input; no coloring work is part of this measurement.
Reports: `build/four-color/degree5-whole-trial/summary.json` and
`build/four-color/degree5-root-aligned/summary.json`.

## Diagram-to-exclusion — selected-input refutation implemented

**Actual configuration exclusion is connected (2026-11-23).**
`diagram-batch.py --exclude` finishes at the existing `GB_EXCLUDED(D)` on the
actual source data. Its new fixed mathematical transport has the exact form

```
structureCheck(p0(E)) && structureConclusion(p0(E)) && encodingConclusion(E)
  -> (!configurationExcluded(p0(E)) -> encodingColorCandidates(E,order))
```

Here `encodingColorCandidates` existentially quantifies the arbitrary color
function in `diagramColorCandidate` for the code and contractions stored in E.
It contains no compiled SAT formula, catalog identifier or computed certificate.
The three premises are supplied by the recorded structural and encoding proofs.
The actual live Kempe/LRAT refutation then eliminates this existential using
ordinary choice/context/Boolean proofs, concluding configurationExcluded.
The existential's context calculation is a named reusable theorem, instantiated
after preparation; it does not unfold a concrete graph at each application.

The deferred mathematical argument is: a minimal map occurrence and valid
contraction supply a coloring of the smaller map; pull it back through the
checked embedding/relabelling; its boundary is not semantically good, since
goodness would extend to a coloring of the counterexample; rename colors in
first-appearance order. This is one fixed occurrence/contraction/palette
interface, whose proof must eventually use the generic Kempe/extension theory.
It neither establishes a particular diagram's goodness nor hides a finite
structural, coloring, or matching check. Its validity for arbitrary totalized
orders and the stated contraction conventions remains a mathematical proof
obligation, not an independently proved result of this experiment.

There are 414 fixed assumptions in this mode, versus 413 in semantic-only
mode. Both checkers accept cf001/cf004/cf219. The shared exclusion definition
now lives in `definitions/four-color/exclusion.c`; its formula and metadata key
are unchanged, and guarded-bound consumers use that same definition.
Reports: `build/four-color/occurrence-checked/summary.json` (compact small cases)
and `build/four-color/occurrence-cf219-raw/summary.json` (streamed cf219).
Reflected-source transport, catalog-wide replay/sharing and presentation
assembly still remain; this is not the full 4CT conclusion.

**Semantic integration (2026-11-23).** The optional live semantic mode now
ends with `!diagramColorCandidate((K,(contracts,order)),Y)`. It supplies the
chosen bit witness explicitly, proves the exact base CNF and the boundary
descriptor correspondence, and then applies the actual Kempe/LRAT `!exists(P)`
certificate. This is checked on cf001/cf004; the standalone witness compiler
also covers cf219 and data depending on both X and Y. Neither part admits a
concrete graph-coloring implication.

Three additional fixed interfaces express boundary agreement: its empty and
cons equations and transport from pointwise bit agreement to equality of
diagramCodeBad and semanticBoundaryBad. The three bit-path equations are
reused from the existing coloring prefix. The live mode has 413 fixed
assumptions in total. These are provisional mathematical interfaces, not
ordinary axioms; the finite descriptor traversal and each row are proved.

Run bounded separate recordings with:

```sh
python3 prover/four-color/experiment/diagram-batch.py --semantic \
  --configurations cf001 cf004 --memory-mib 1536 --output build/four-color/NEW-RUN
```

The driver checks with both checkers and deletes dumps/proofs. `--raw` streams
all generated steps without dependency pruning and implies separate recordings;
report its size separately from compact export. Cross-graph semantic
recording is not implemented yet. Add `--exclude` to consume the fixed
occurrence transport described above and conclude `GB_EXCLUDED(D)`.

The former diagram conclusion was a Boolean obstruction
`not(diagramCodeBad(K,boundaryBits) && Q)` for an actual code K and a concrete
Boolean expression Q for contracted coloring and lex constraints. Structural
assembly proves the correspondence with D and its contraction. These endpoints
alone do not yet give GB_EXCLUDED(D).

There was a quantification issue to fix explicitly: the original SAT color bits were
fresh opaque operations applied to (true,false), hence substitution-constant.
An equality proved about those nodes cannot be generalized to all bit
assignments by renaming symbols. Do not admit that generalization.

The default now uses a **selected counterexample witness**. The definitions-only
`diagram-input.cpp` constructs the actual candidate predicate P under one binder:
rounded projections of a balanced tuple supply the vertex bits; the boundary
tuple and the exact coloring/contraction/lex clauses are built from those bits.
The graph code is lifted under the binder. The actual SAT input is then defined
from `choice(P)`, using the same projection and Boolean-expression construction.
No color symbol is opaque, and P is defined before its witness.

The recorded proof in `prover/four-color/diagram-input.cpp` proves the exact
kernel equation `let(choice(P),P) = bad` and combines the SAT result `bad = false`
with choice correctness. The default diagram target is now **`!exists(P)`**,
not merely a contradiction at fresh opaque constants. Roundedness is explicit
in the definitions; the witness can be an arbitrary object. This does not
assume pair eta or attempt to generalize by renaming constants.

The context law for diagramCodeBad is an ordinary derived, cached theorem.
The independent checkers accept the result with the **same 405 fixed
admissions**, including the same dependency fingerprint. Native observation and SAT input costs are unchanged; SAT replay differs by
only 246 calls on cf219 and is unchanged on the small fixtures. No graph-specific bridge is admitted.
`MICROMATH_DIAGRAM_SELECTED=0` retains the old, weaker endpoint for controlled
cost comparisons only; end-to-end assembly must consume the selected endpoint.

On cf001 / cf004, selection respectively costs 35,392 / 47,049 evaluation
calls, plus 26,426 cold context-preparation calls and 74 closing calls. In the
combined recording the second preparation costs 29 calls. Both separate and
combined certificates pass both checkers. See
`build/four-color/selected-batch/summary.json` and the opaque comparison beside it.
The matched cf219 comparison adds 164,171 generated calls / 120,981 exported
steps / 1,637,264 bytes (1.56%) to the old endpoint. SAT replay costs
1,574,641 calls, 246 fewer than the opaque comparison. Selected total: 9,806,435 calls / 7,353,816 steps /
106,733,289 bytes; both checkers pass. These use the current selected Kempe
witnesses, not older cf219 structural-only or alternative-witness baselines.
Report: `build/four-color/selected-cf219-final/comparison.json`.

**Remaining gap:** the minimal-map occurrence transport to the now-checked
semantic candidate is not yet connected to `GB_EXCLUDED(D)`. P remains an
explicit compiled Boolean program; `candidate-input.cpp` now provides the
checked implication from the semantic predicate. AD_CONCLUSION alone proves
injectivity of names, not independent assignability of their paths. The latter
is supplied by the actual balanced bit witness and recorded selector readback,
not by the host's construction of distinct paths.

**Packed program evaluation — implemented.** `DiagramInputCompiler::pack`
accepts arbitrary bit functions (including unrounded objects and functions
using both kernel variables) and proves the exact equation
`let(pack(bits),P) = badProgram(round(bits))`. `DiagramInput::from_bits` constructs
that actual consumer from the same stored literal clauses and ring as P. There
is no host-only equality identification. The class owns one retained template;
assignment applications and prefix readbacks are scratch, released after the
returned equation. The input/code and definition state outlive the compiler.

`bit_tuple_readback` proves each child from its parent's actual application
fact and the pairing laws. All branches are processed once. Its native mode
returns `round(bit[i]) = selector[i](tuple,Y)`, used directly as substitution
facts; its equation mode returns the exact raw definitions' equality. Empty,
singleton, uneven and duplicate-leaf cases do not assume pair eta. The input
and boundary constructors share `definitions/four-color/bit-tuple.cpp`.

Eight ordinary proved pointwise templates propagate composition through the
Boolean program, with known child evaluations supplied to each instantiation.
Only bvar0 and the one lifted graph value need context evaluation at leaves.
The graph and diagramCodeBad stay folded. These global templates replace the
first, expensive generic evaluator; there is no new admission or alternate
production backend. The live selected-input refutation uses the same evaluator.

Both checkers accept 4/5/7/32/100-vertex fixtures with two arbitrary assignments
per program; malformed input lengths and changed result leaves are rejected.
The 100-vertex fixture has 599 clauses including long first-occurrence clauses:
57,062 context-preparation calls, 105,056 body-preparation calls, 3,392 readback
calls and 31,878 substitution calls for two assignments. Total 197,427 generated,
165,081 exported, 2,159,600 bytes. The generic evaluator's corresponding totals
were 905,761 / 597,041 / 7,844,662. These are compiler tests, not coloring proofs.

In the actual cf219 coloring proof, evaluation falls 136,771 -> 25,396 calls,
with +162 preparation calls and unchanged SAT/native-observation work. Total
7,271,407 exported steps / 105,610,099 bytes; 82,409 steps / 1,123,190 bytes less
than the previous selected-input proof. See Current.md for reports and commands.

**Implemented semantic compiler contract:** for a clamped color function c on the
actual decoded vertices, derive its rounded low/high bits and the needed
edge/contraction/palette clauses. Prove diagramBitAt descriptor readback with
the fixed interpreter laws, reusing the native tuple applications. The already
checked packed-program equation then supplies a witness to P. It is sufficient
to prove semantic candidate -> compiled program: the reverse implication is
not needed. The remaining generic occurrence theorem must supply a suitable clamped,
palette-normalized contracted coloring and bad boundary, retaining the actual
structural/encoding premises. No enumeration of color assignments is required.

Required pieces, in dependency order:

1. **Defined and tested:** graphContractColoring, paletteSeenBefore,
   palettePrefix, paletteNormal and diagramColorCandidate in
   `definitions/four-color/color-constraints.c`. The candidate's first input is
   `(code,(contract edge SET,vertex order LIST))`; its second is color data.
   Actual graph edges require equal clamped colors iff they are in the
   contraction set. At every order index, color k>0 requires an earlier k-1.
   Code validity, valid boundary trace and failure of semantic goodness remain
   explicit. The ordinary graph-contract-edge, palette-normal-prefix and
   diagram-candidate-contract lemmas are independently checked; their
   quantified elimination is reusable library work, not generated per graph.
   Conversion to the rounded bit representation is now proved in
   `prover/four-color/color-bits.c`: for each color k, the exact signed low/high
   conjunction used by DiagramInput equals `eq(toColor(value),k)`. Low/high
   themselves are defined by color equality disjunctions, so no roundedness
   assumption about input values is needed. Four fixed ordinal membership
   calculations establish exhaustiveness and distinctness once.
   `four_color_clauses_prepare` extracts native edge/contraction rows once;
   `four_color_clauses_instance` specializes only the requested row. These
   retain color inequality/equality as their explicit premise. Actual graph
   edges and contraction membership now supply those premises through
   `structure_color_edge`: native finite queries prove bounds, adjacency,
   unordered contraction membership, and name readback. The resulting theorem
   is guarded only by graphContractColoring on the actual decoded graph.

   The isolated mathematical interface `encodingColorEdgeRule` takes
   `X=(encodingData,(u,v)), Y=colorData`. It states that a structural check,
   the encoding conclusion and a successful encodingEdgeQuery imply, under
   contracted coloring, that equality of the two clamped colors equals the
   encodingContractQuery result. It is declared once before reading a graph.
   Its proof outline uses finite-list range/count laws, the source graph's
   adjacency definition, graphRelabel's images, injectivity of the name map,
   and the ordinary graph-contract-edge theorem. The structural check is
   essential for typing **all** contraction endpoints: encoding equality
   alone cannot rule out an out-of-domain function value colliding with a
   genuine vertex name. No finite query is omitted or admitted.
2. A checked per-graph compiler implication from that semantic predicate to the
   **actual** balanced Q used by SAT. Verify each vertex, edge, contraction,
   prefix-color clause and variable path. Use shared row/fold lemmas; do not
   perform a Boolean truth-table check or admit a graph-specific equality.
   **Base CNF implemented:** `compile_semantic_input(s,structure,colors,body)`
   concludes the actual contracted-coloring and palette-order guard implies
   `body.proper`, checking every clause node and the balanced conjunction.
   `body` comes from `DiagramInput::from_bits` on colorLow/colorHigh observations
   of the actual decoded vertex names. The semantic compiler is reusable;
   tests construct the expected clauses separately and reject a missing literal.
   DiagramBitAt/boundary correspondence is now supplied by the separate checked
   boundary compiler described above.

   One-hot rows are ordinary two-bit Boolean tautologies, prepared once: no
   set-theoretic exhaustiveness proof is needed for these seven clauses.
   `PaletteCompiler` compiles each prefix length/color with free order X and
   coloring Y, using the two existing interval interfaces below. Only complete
   prefixes are retained across graphs; intermediate interval proofs are
   scratch. At most three prefixes per supported vertex count are retained
   (the input builder limits graphs to 100 vertices). These are checked native
   equations, indexed by their exact operator and input symbols.
   For each graph, all prefixes are instantiated together using the checked
   vertex reads. The existing batch-instantiation API shares their color
   observations. Right-associated clauses are produced directly: no clause
   reassociation or new assumptions are needed. The expanded clauses still
   have quadratically many literals; the repeated arithmetic/interval proofs
   are shared preparation rather than repeated for each graph. Set
   `UM4CT_PALETTE_COMPILE=0` for the previous direct-interval control.
   `candidate.json`'s `palette_compilation` reports preparation, applications,
   built prefixes, shared hits and instances. Its call counts are subcounts of
   `palette`, not extra work to add to that total.

   The optional isolated prefix adds two graph-independent laws with defined
   semantics (not opaque computational predicates):
   - `paletteInterval = paletteIntervalStep`. X=(order,(lo,hi)), Y=(F,c).
     The interval is `exists j. j in toNat(hi) && !(j in toNat(lo)) &&
     toColor(F(structureAt(order,j))) = toColor(c)`; the RHS splits off lo
     when lo<hi, recursing at natSucc(lo), and otherwise returns false.
     This follows from the successor decomposition of a natural interval.
   - `true = paletteIntervalRule`. An in-range index and paletteNormal imply
     the three exact color-k -> earlier-color-(k-1) implications, expressed
     using structureAt and intervals starting at zero. This follows from
     palette-normal-prefix and the equality of bounded structural/list reads.
     The finite interval, successor, clamp and table facts used in its
     applications are checked; no index- or color-specific assumption is added.

   The isolated compiler therefore has five fixed assumptions: the two
   existing structural/encoding soundness laws, color transport and these two
   interval interfaces. The ordinary axioms and the live coloring export's
   405-assumption prefix are unchanged; connecting this compiler there remains
   part of the open E2 integration. Fresh compiler tests pass both checkers on
   cf001/cf004/cf219, including data depending on both X and Y.
3. A generic occurrence/contraction/Kempe theorem: the structural/encoding
   hypotheses and an occurrence in a minimal map imply existence of a bit
   assignment satisfying the bad-boundary/contracted-coloring predicate.
   This is deferred mathematical work, independent of graph instances.
4. Consume the now-proved `!exists(P)` to contradict that existence, yielding
   the exact GB_EXCLUDED(D) required by presentation consumers. The choice and
   actual-witness evaluation part is implemented and independently checked.

The generic palette theorem must justify the lex restriction; the compiler
checks its exact ordering and clauses. Selection cannot omit the lex premise
or assume that a contraction preserves every edge. The generic occurrence
law must retain all structural, ring, contraction and encoding conditions.

Build the template before selecting the tuple: there must be no circular
symbol definition. The definition builder needs no prover code. Measure the
compiler/selection/closing overhead separately from unchanged coloring replay.
If the existing constant interface cannot consume the selected data cleanly,
compare an explicit input-parameter version; do not maintain both backends
without a measured reason. This is an implementation choice, not a license to
omit the quantified semantic bridge.

## Global unavoidability and final transport

### Uniform source bound and degree cap

Implemented in `definitions/four-color/source-bound.{h,c}` and
`uniform-bound.{h,c}`, using the native structural evaluator and
`experiment/uniform-bound-proof.h`. Replay through `uniform-replay.py`;
`--score-only` omits the final mathematical charge-cap adapter.

Source-bound data is `(local,matches)`, with local tuple
`(degree,part,unusedSites,bound,unusedNeg,nodes)`. The upper table is **only**
the actual symmetrized source rules of this degree at the unrotated anchor;
there is no lower/negative table. This differs from a two-sided hubcap bound.
Each postorder node records a box and indices of rules known not to fit.
Leaves certify at most `bound` possible rules, incompatibility, or a checked
forbidden match. Internal nodes check both branches of a rule-fit or interval
split, including child indices, boxes and excluded-index lists. All of these
finite operations are kernel replayed.

Two fixed mathematical interfaces remain: induction on the checked DAG gives
the vector bound under forbidden-box hypotheses; map transport obtains those
hypotheses from actual source-exclusion premises. The four cases have
9/75/79/13 nodes and tables of 6/14/40/11 rules. Sources are cf001, cf003,
cf006, cf006/mirror, cf009, cf025, cf139 and cf182. No host match or catalog
name is evidence for an exclusion.

Uniform data is `(lo,hi,bound,cases)`, for a half-open arity interval. The
checker proves **every** rule in the actual symmetrized table has arity in
this interval, that there are exactly `hi-lo` cases, and that case i has degree
`lo+i`, the common bound, a valid source-bound DAG and an unrestricted initial
part. Initial-part comparison reuses the presentation-root definition. The
fixed coverage theorem combines these checks with the individual map bounds:
inside the range the corresponding case applies; outside it no source rule
can fit. This bounds `mapDischargeOutgoing(M,h)` for every dart of every
minimal counterexample, retaining the actual source exclusions.

A separate fixed charge-cap law consumes this result **and checks bound=5**.
Minimality gives degree at least 5; nonnegative outgoing counts bounded by 5
give charge at most `60 - 5*degree`, so positive charge requires degree below
12. The defined conclusion is
`all n. (toNat(n)<5 || 12<=toNat(n)) -> excludedPositiveChargeArity(n)`.
No unconditional cutoff is admitted. This general mathematics remains
deferred; all actual table support, case coverage, bound DAGs, quiz checks,
color/Kempe/SAT proofs and reflections are checked.

| Recording | Generated/raw steps | Bytes | Fixed assumptions |
|---|---:|---:|---:|
| Live exclusions + uniform outgoing bound | 13,926,101 | 192,612,119 | 426 |
| Same plus unbounded degree exclusion | 13,928,146 | 192,640,538 | 427 |

Both checkers accept both recordings. The latter's uniform phase costs
2,217,149 calls; eight source queries close in 122 calls. Exporter CPU 8.99 s,
peak RSS 506,804 KiB. Reports: `build/four-color/uniform-live/summary.json`
and `build/four-color/uniform-cap-live/summary.json`. Proof bytes were streamed.

`check-four-color-source-bound` tests all three interfaces and rejects invalid
DAGs, omitted arities, reordered cases, wrong bounds and a valid restricted-part
bound. Bound 6 is accepted by the score checker but rejected by the cutoff-12
adapter. Existing guarded/hubcap tests retain their original semantics.

### Remaining global assembly

The reference `unavoidability.v` combines positive-charge existence, degree
exclusions 5..11 and a uniform score bound. It specializes source arities in
Pr58 and handles others by source-rule support. The finite rule-table support
and concrete bound checks belong in the certificate; the generic charge-cap
and Euler/conservation mathematics may stay admitted.

The reference `reducibility.v` partitions all 633 entries into ten ranges:
0–214, 214–234, 234–282, 282–302, 302–322, 322–485, 485–506,
506–541, 541–588 and 588–633 (half-open zero-based indices). Micromath may
choose a more efficient balanced partition; its exact coverage must be checked.
None of these reference results is imported as an axiom.

Generic finite-minimality and drawing-to-map/color transport complete the
assembly. Define their exact Micromath statements and register fixed schemas
before the full dump is emitted. They must not contain the concrete catalog or
completed presentation results. The final proof still has to discharge every
catalog and degree premise with recorded computations.
