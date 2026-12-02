# Four-color theorem project

Generate the one-universe `challenge.umd` and `four-color.ump` from a public
`four-color` clone and check the proof with both C checkers.
[Fresh server walkthrough](ServerRun.md#fresh-clone-through-checked-proof)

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

## Earlier computational milestones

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
