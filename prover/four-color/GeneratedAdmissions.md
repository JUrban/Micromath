# Implementation sequence: remove generated admissions first

**Follow-up:** generated admissions remain eliminated. The current indexed
structural/encoding interface has 184 equations: 171 ordinary proofs, 8
derivations using generic admitted laws, and 5 assumptions. The generic bulk
fold, adjacent-summary and guarded query interfaces replace their specialized constructor admissions.
List-map and adjacent-summary fold laws, including concatenation and all their
adapters, now use ordinary proofs. Numeric-range concatenation is also proved,
using its normalized-extrema invariant and the shared seeded-fold engine.
Numeric sorted-summary characterization is now proved by the shared endpoint
observations and a bounded-universal prefix invariant. The numeric range of a
successful sorted summary is also proved by a coupled-prefix induction.
Both generic count-zero and count-one queries now have ordinary prefix proofs.
Their numeric and edge-order adapters, plus indexed numeric uniqueness, no
longer depend on admissions. The separated-summary intersection-zero law and
its numeric/edge adapters now also have ordinary proofs. Right-concatenation
intersection is also proved, through count uniqueness and a reusable generic
disjointness interface; all four general query laws are now ordinary.
All model certificates and name ordering are now ordinary proofs: bit-list
transitivity is proved by finite length induction and list decomposition.
Both numeric-range count laws now follow from one ordinary prefix invariant:
valid endpoints are ordered, exterior queries count zero, and equal extrema
force every counted item to equal the query. No sortedness premise is used.
Sorted-view occurrence and both intersection transports now have ordinary
finite-permutation proofs. Only the three bulk-tree computational assumptions
and the two global soundness assumptions remain in this indexed interface.
The nine remaining conditional interfaces are the eight bulk specializations
and sorted-view intersection on the right.
All irreflexivity, empty bit comparisons, head
lookup, singleton summaries, ten scalar successor/base rules, subtraction from
zero/successors, tail/general concatenation lookup, concatenation length, cons equality, and
empty-right/self/singleton/cons/concatenation intersection, cons counting, and head membership are proved.
Projected group and unordered-edge counts now reuse proved map/index and counter laws.
Aligned concatenation equality specializes the ordinary list-library theorem.
General list equality is proved by bounded conjunction induction and function extensionality.
Right-intersection reindexing is derived from count preservation; that underlying
permutation interface remains admitted. Indexed sorted-count uniqueness now follows
from ordinary presence and the existing summary characterization/uniqueness laws.
See [StructuralLaws.md](StructuralLaws.md). Counts in the historical migration
ledger below describe earlier interfaces. The coloring inventory remains 405.

2026-11-20. This is the execution order for
[AdmissionPlan.md](AdmissionPlan.md), following the first checked
[definitions and laws](Foundations.md). It prioritizes the large generated
interfaces and their certificate costs. Nontrivial planar-map mathematics comes
last. All work remains under finitary axioms.

The stages below have two distinct endpoints:

1. **Admission-free diagram computation:** every contracted coloring has a good
   boundary, with goodness given by the existing finite Kempe-coclosure
   definition.
2. **Configuration exclusion:** a combinatorial minimal counterexample cannot
   contain that diagram. This additionally needs exterior closure, occurrence
   and contraction soundness. It does not add another coloring enumeration.

## Current priority (user correction)

Replace generated assumptions in the **exporter** with applications of a fixed
uniform interface first. The hard global interface may remain admitted once
in the isolated experiment; do not wait for its ordinary mathematical proof.
In particular, interval/Catalan mathematics is deferred, not the next task.
Proving more ordinary matching lemmas without changing an exporter admission
family does not close this phase.

The first resumed migration removes the per-interior-family seed admissions:
[SeedInterfaces.md](SeedInterfaces.md). It uses shared **proved Boolean**
inclusion laws and an explicit seed disjunction in experimental goodness;
no replacement admission is needed. The 21,516 sufficient-flips family is now
also replaced: [uniform compilation](SufficientFlips.md) specializes 152 fixed
global schemas and proves each concrete cover/counter/program connection.
Those global schemas and the graph interpretation remain mathematical debt.

## Working discipline for all stages

Keep the current experimental replay as a comparison baseline. Introduce proved
interface providers with the same equation endpoints and orientations. Migrate
one family at a time; reject attempts to admit a family already migrated.
The unreplaced experimental interfaces stay listed explicitly. Do not introduce
new per-coloring or per-cover assumptions, and do not expose a conditional
experiment as an ordinary-theory theorem.

Prepare generic laws through named theorem getters, then specialize/cache their
instances. Cache keys include the mathematical parameters and representation
version; theorem endpoints are checked on retrieval. Reuse the current block
recipes and native filters. Do not insert an object-equality or implication
conversion at each label.

For each stage compare the same witness, selected seeds, LRAT input and options:

* first a small complete diagram exercising the replaced interface;
* then cf219, including all dependencies actually used by its final proof;
* report global preparation, per-graph preparation, per-finite-object preparation,
  and concrete replay separately, plus generated calls, exported steps/bytes,
  peak theorem slots, memory and time;
* check fresh construction, continuation, saved-result reuse, and both checkers;
* retain the ordinary bounded reports/checkpoints, not each large intermediate
  certificate. Do not run the whole catalog at every stage.

Fresh proofs include the new library cost. A warm application measurement alone
does not establish that a replacement is economical. Admission counts are a
debt inventory, not a prediction of replacement kernel steps.

Current progress: [CountScans.md](CountScans.md), [FlipScans.md](FlipScans.md),
[CompatibilityScans.md](CompatibilityScans.md) and [NativeScans.md](NativeScans.md).
Count recurrences are proved. Generated flip recurrences are now derived from
defined finite programs and two explicitly admitted generic induction laws;
the empty law and cons-normalization are ordinary proofs. Whole-trace
characterizations remain pending. Following the user's instruction, harder
interfaces stay explicit. Stage 4's compatibility equations now have ordinary
proofs with no new assumptions; stage 5's native filters are now proved too.
Stage 6's finite computational gate now passes: [MatchingCovers.md](MatchingCovers.md).
Its generic set-level semantic bridge remains explicit before stage 7.

## 1. Fix the computational representation and its small shared laws

**Consumer:** arbitrary-tail empty/cons equations and the existing block recipes.

Define the experimental constructors with the existing list library. Packed
labels 0,1,2 mean semantic edge values 1,2,3; packed label 3 means invalid edge
value 0. Prove the encoding correspondence rather than identifying differently
encoded words by their metadata names.

Scan inputs use `toList`: non-lists have the state's empty-list behavior. Define
and prove normalization invariance for every state family. Do not normalize a
partial suffix through `toTrace`, since it need not have XOR sum zero. Distinguish
actual lists containing invalid labels from non-list inputs.

Prove only the elementary facts required by the scans: cons/tail/empty laws,
the four-color XOR table, direction and palette normalization, and finite-mask
head/tail operations. Reuse existing list, function and numeral lemmas. For
identity flip tails, derive the simplification under cons or on normalized
inputs; do not assert unrestricted `toList(X)=X`.

**Gate:** the scan template APIs are expressed entirely using definitions;
normalization and encoding laws check from finitary axioms. No graph, orbit,
planarity or occurrence library is needed here.

## 2. Replace count-state admissions

**Replaces:** 1,074 empty and 4,296 cons equations in the cf219 baseline.

Define a normalized list scan whose state records direction, remaining length,
remaining active-port count, accumulated XOR and failure. Its empty result
checks exactly the residual conditions used by the experiment. Each label
updates length, active count and XOR; invalid labels/overflow enter the rejecting
state. Non-list tails still use the empty result, not automatic rejection.

Prove one general empty law and one general transition law. Specialize them
using the finite color table and shared state-parameter calculations. Retain
states by their parameter tuple; derive multi-label count recipes from these
laws as the experiment already does.

Also prove the entry-point characterization: acceptance means the requested
length and active count, nonzero labels, and cyclic XOR closure. This will
connect the counter to `traceSpace` in stage 7; first develop the necessary
finite XOR/reconstruction lemma, without map theory.

**Gate:** all count facts in the complete replay are proved, including rejecting
states. Changed expected length, parity, direction and terminal XOR fail their
corresponding regression cases.

## 3. Replace flip-state admissions

**Generated family migrated; ordinary-theory gate still open.** All 13,455
per-state equations are derived, with two generic induction interfaces still
admitted. See [FlipScans.md](FlipScans.md) for exact contracts, tests and costs.

**Replaces:** 2,691 empty and 10,764 cons equations.

Define the transducer on partial words: direction, remaining selection mask and
palette action. Prove its empty/cons recurrences and its correspondence with the
semantic `traceFlip`/`tracePalette` entry points on accepted whole words.
Selection bits advance only at active ports, not at every word position.

Derive the finite palette action tables once. Share the six distinct actions on
edge differences while preserving the 24 vertex palettes where observers need
the starting color. Prove identity-tail and block-composition laws, then keep the
existing shared block layout and evaluation cache.

**Gate:** every requested flip evaluation has an ordinary proof. Test a flip
across inactive positions, a nontrivial palette, exhausted masks, invalid labels
and nonclosed suffixes. Comparison with the host result is a regression aid;
the checked equality is the evidence.

## 4. Replace compatibility-state admissions

**Generated equations and normalization complete.** All 23,730 cf219
compatibility assumptions are removed without replacements. Shared, lazy
compilation costs 67,937 calls. The later boundary/extension semantic bridge
is still explicit. See [CompatibilityScans.md](CompatibilityScans.md).

**Replaces:** 4,746 empty and 18,984 cons equations—the largest scan family.

Define the scan by the remaining allowed-color masks and current reconstructed
vertex color. Prove its empty/cons laws and its characterization as boundary
compatibility, including ring length and return to the starting color.

Cache shared mask suffixes and finite membership tests. Reuse the same generic
recurrences across diagrams; only the mask values belong to a graph/interior
assignment instance. Prove and reuse the once-per-family specialization that
removes an already checked interior predicate, preserving the current cheap
seed applications.

**Gate:** all concrete compatibility facts are proved. The implication from
compatibility to extension may still use its explicitly listed experimental
interface at this stage; do not count that interface as discharged yet.

## 5. Replace native observer-state admissions

**Replaces:** 1,344 empty, 3,744 transition and 1,632 invalid-transition equations.

Define the observer as a scan of the word with a Boolean accumulator, position,
current color and palette. Empty returns the accumulator precisely at the
closed endpoint; each valid transition intersects it with the guarded color
atom; invalid transitions return false.

Prove and specialize these equations directly in the current native filter
form. Retain block observers and the requested LRAT literal prefix. No ordinary
clause should be built merely to convert it back to a filter.

**Status:** implemented and independently checked; see [NativeScans.md](NativeScans.md).

**Gate:** all 49,275 scan equations have been replaced by proved instances.
The 24 semantic goodness-to-exclusion laws remain explicit until stage 8.
Retire the legacy mismatch backend from the production migration; if retained
for comparison, label it experimental until its own interfaces are derived.

## 6. Generate checked matching-cover certificates

**Consumer:** the finite premise of the sufficient-flips rule, shared across
graphs and colorings. This stage alone does not discharge that rule.

Implement proof production for the current host `validate_cover` test. Prove
the Catalan decomposition of a noncrossing matching: pair the first port with
an odd-indexed partner, then split into independent inside/outside matchings.
Prove selection compatibility and mask restriction/reindexing through that
split. These are finite-order/list arguments, not planar-map arguments.

For each used cover, prove that every branch admits one of its selected masks.
Start with a transparent exhaustive decomposition certificate; share identical
subproblems and already covered subtrees. Cache the result by port count and
mask collection. Width, direction, output palette and graph identity should not
cause the same coverage proof to be repeated. Transport any ordering used for
canonical cache keys back to the consumer's actual list of premises.

**Status:** all finite Boolean cover certificates are implemented and checked;
see [MatchingCovers.md](MatchingCovers.md). The generic theorem relating the
set-function definition to this Catalan representation remains deferred, as
a prerequisite of stage 7. Intervals in the finite compiler keep global port
indices, avoiding repeated mask reindexing.

**Gate:** all covers needed by the cf219 dependency DAG have independently
checked certificates. Reject a cover with a necessary mask removed. Report the
number of distinct covers/subproblems and their total proof cost: this is an
important scaling measurement previously absent from the experiment.

## 7. Replace the generated sufficient-flips laws

**Admission-removal gate closed; cost gate remains open:** [uniform compilation](SufficientFlips.md) replaces
all 21,516 generated admissions with fixed global interfaces. It includes
checked binary-mask validity, finite coverage, counter compilation and program
construction. The global interfaces remain admitted; proving their mathematical
interpretation is deferred.

**Ordinary-theory status:** the logical consumer is proved:
`kempe-cover-hit` and `diagram-cover-good`; see [Closure.md](Closure.md).
The latter uses the raw `diagramGoodAtTrace` predicate for actual flipped
members, preserving the public normalization convention. Catalan/set-matching
interpretation and trace/palette transport are still missing. These gaps now
belong to the fixed global interfaces, not a generated admission family.

The set-level bridge now has proved [chord-interior invariance and complement
transport](MatchingSemantics.md), using the reusable selection-from-closure
lemma. [Closed restrictions](MatchingRestrictions.md) and their chord-interior
application are now proved too. [Finite involution evenness](MatchingEvenness.md)
is also proved. The [first-port split](MatchingSplit.md) now proves an odd partner
and two exact restricted matchings. Recursive interval handling and the Catalan
semantic recurrence remain open; the finite Boolean compiler is not their proof.

**Replaces:** 21,516 admitted equations.

Prove the abstract logical rule for the **defined** `diagramGood`. Given a
closed trace family containing the source, its closure supplies a compatible
matching. The checked cover supplies a permitted move. Its output is still in
the family; predecessor goodness then supplies an extending member.

Prepare palette invariance of goodness, trace reconstruction and the entry-point
scan correspondences needed by this argument. These are prerequisites even
though exterior Kempe closure is deliberately postponed. Do not assume that an
arbitrary real exterior is closed in order to prove this abstract rule.

Compile the result into the existing consumer shape

```
P = good && P
P = countAccepted && balancedAnd(good(flip_1), ..., good(flip_r)).
```

Specialize and cache by the real shared rule data. Reuse core cover certificates
from stage 6 rather than re-enumerating matchings for each width/direction/palette.
Include the cost of premise ordering and parameter packing in measurements.

**Gate:** no generated cover-rule admission remains. The difficult statement
that exterior trace families are Kempe closed is still a later obligation;
it is not needed for this finite-coclosure computation.

## 8. Replace the goodness-to-SAT observation admissions

**Compiler gate completed:** [uniform observation compilation](ObservationInterfaces.md)
derives all concrete observer equations from fixed schemas. It also makes the
model parameter explicit in sufficient-flips schemas. The mathematical gate
below remains open. Residual goodness now has a finitary definition through
the decoded diagram; occurrence/contraction and the global soundness proofs
remain open. See [DefinedInterpreters.md](DefinedInterpreters.md).

**Replaces:** 24 palette-indexed semantic observer equations and the opaque
counterexample marker's role in the computational statement.

Use actual clamped vertex-color data. Define the computational bad condition as
contracted properness, the current lex restriction, and
`!diagramGood(D,actualBoundary)`. Prove that the native observer's successful
match identifies the supplied boundary with that actual boundary, including
palette and orientation. Goodness therefore annihilates that filter.

Derive the universal equation in the accumulator and boundary, then specialize
per palette. Preserve direct single-use-clause handling and native UP recipes;
do not repeat boundary equality reasoning at each LRAT use.

**Gate:** SAT input semantics refer to definitions and proved observer laws.
There is no opaque assertion that a minimal counterexample exists, and no
premature appeal to contraction soundness. Only the extension interfaces below
remain admitted in the integrated experiment.

## 9. Replace the per-graph extension admissions

**Compiler-side update:** per-interior-family inclusion admissions are removed;
see [SeedInterfaces.md](SeedInterfaces.md). The fixed-graph arbitrary-interior
exclusion schema is now derived by [uniform extension compilation](ExtensionInterfaces.md)
from fixed global schemas (now 22, including an exact singleton equation).
Stage 8 also has its uniform specialization compiler. These are exporter
migrations, not proofs of graph-extension or observation semantics.


**Replaces:** 170 interior-family interfaces and one arbitrary-interior schema.

This needs finite graph reasoning, but not planar-map separation or minimality.
Prove once that compatible proper colorings on the boundary and interior
combine to a proper coloring when their edge partition is certified.

Per diagram, certify the vertex/ring and edge partitions, exact adjacency and
absence of unaccounted boundary chords. Per used interior witness, retain the
existing concrete inequality checks and prove its compatibility-mask
characterization. Use the already proved `diagram-extension-good` theorem.

Derive both the individual-seed and broad-family collision interfaces from the
same extension result. Retain the existing per-family reduction, rather than
introducing a quantified specialization at every seed. These adjacency facts
must refer to the exact graph used by the SAT clauses.

**Gate:** zero extra admissions in the integrated computational certificate.
Check cf219 and the existing smaller-diagram batch from ordinary finitary
axioms. This proves the lex-restricted coverage theorem, not configuration
exclusion from a minimal counterexample.

## 10. Close the universal computational theorem

Prove palette normalization and the first-occurrence lex clauses, then remove
the lex restriction using invariance of contracted properness and goodness.
Keep the global vertex order distinct from canonical boundary normalization.
Package the checked result as a named theorem about the given diagram and
contract, universally quantified over color data:

```
ProperContracted(D,K,c) => diagramGood(D,diagramTrace(D,c)).
```

**Gate:** the expensive coloring analysis is an ordinary-theory theorem with
no extra hypotheses. Its graph is still a finite combinatorial object; no
embedding in a larger map is presumed. The theorem can be saved and reused
while the remaining general graph theory is developed.

## 11. Certify configuration shape and contraction

Contract, embeddable-patch and preembedding predicates and their interface
lemmas are implemented; see [Contracts.md](Contracts.md) and [Embedding.md](Embedding.md).
The [structural generator](StructuralCertificates.md) now checks concrete output
tables, ring/contract witnesses and numbered graph correspondence in the kernel,
under 56 fixed global evaluation/soundness schemas. Six fixtures and cf219 pass
both checkers. It does not import the host scan's Boolean result.

The output-checking route avoids making H/Y/R constructor proofs a prerequisite.
The [numbered-vertex to Boolean-path adapter](EncodingCertificates.md) is now
checked as well: it preserves the actual decoded graph, ordered ring and
contracted edges, under 30 additional fixed schemas. The
[combined recording](StructuralAssembly.md) now assembles this with the coloring
certificate without further admissions. Shared input files or matching host labels do not establish
a kernel equation.

These are once-per-shape certificates. They add **no per-coloring check** to
the expensive computation. Cache repeated construction subterms across the
catalog. Do not import a graph's host validation as evidence.

## 12. Prove the nontrivial map mathematics and assemble exclusion

Now prove the shared finite-map results: the required separation/cut/glue
theorems, Kempe closure of admissible exterior remainders, structural properties
of minimal counterexamples, occurrence extension, and valid contraction
producing a smaller eligible map. Use the reference's exact consumer interfaces
and prove only the support theory these arguments need.

Combine those theorems with the saved coverage theorem and shape certificate:

```
MinimalMapCounterexample(M) => !Occurs(D,M,h).
```

**Gate:** the full per-configuration exclusion theorem has no experimental
assumptions. All planar reasoning is combinatorial and finitary. Catalog
unavoidability/discharging and the later geometric adapter remain separate
branches of the full four-color theorem.

## Admission-removal ledger

Counts below use the fixed cf219 baseline, not a promise that refactoring will
preserve the number of distinct cached instances. Only successful replacement
of a complete family earns the listed reduction.

| Completed stage | Baseline equations replaced at that stage | Baseline equations still admitted |
|---|---:|---:|
| Start / stage 1 | 0 | 70,986 |
| 2: counts | 5,370 | 65,616 |
| 3: flips | 13,455 | 52,161 |
| 4: compatibility | 23,730 | 28,431 |
| 5: native scans | 6,720 | 21,711 |
| 6: cover certificates only | 0 | 21,711 |
| 7: sufficient-flips | 21,516 | 195 |
| 8: observation semantics | 24 | 171 |
| 9: extension | 171 | 0 |

Zero in this table means the generated computational prefix has been eliminated.
It does not mean stages 10–12 are automatic, or that unavoidability is proved.
The count-recurrence reduction in stage 2 is realized. Stage 3 has removed the
13,455 generated equations but introduced two explicit generic induction
interfaces. Stages 4 and 5 removed another 23,730 compatibility and 6,720
native-state assumptions with no new ones. At that earlier milestone the count
was **21,713**, not 21,711 because of the two generic flip induction interfaces.
Stage 6's finite computational gate is checked with no additional admissions.
Stage 7's abstract closure consumer is proved; its generic matching/Catalan
semantic bridge remains open, along with whole-trace and extension semantics.

The current default compiler migration has **405 fixed global admissions**:
152 sufficient-flips schemas, 22 extension schemas, 229 observation/seed
interpretation schemas and two flip-induction interfaces. It has **zero
generated admissions**. The ledger above describes eventual semantic
replacement, not these intermediate totals. Mathematical interpretations and
proofs of the fixed schemas remain; the compiler audit rejects graph/seed/color
dependencies. See [ObservationInterfaces.md](ObservationInterfaces.md).

The subsequent [encoding adapter](EncodingCertificates.md) adds 30 fixed global
schemas to the standalone structural experiment (86 total), without generated
admissions. It certifies the actual coloring code's vertex renaming, graph,
ordered ring and contracts. Structural/coloring proof assembly is now checked;
unavoidability/discharging certificates remain algorithmic work; the global
schemas are separately tracked mathematical debt.
