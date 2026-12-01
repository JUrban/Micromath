# Plan: finite four-color theorem in Micromath

Current execution plan (2026-11-26): [mathematical completion](MathematicalPlan.md).
The full computational replay has been reported checked relative to 613 fixed
equations; see [the audit](MathematicalDebt.md). The dated roadmap below is
historical and does not reinstate its completed computational obligations.

Status, 2026-11-19: **challenge definitions checked; no four-color theorem proved**.
This plan follows the researched recommendation in [Research.md](Research.md).
The user explicitly selected finite graphs. There is no target date or credible
kernel-step estimate yet; the computation pilot is intended to obtain one.

The current plan for turning the integrated diagram experiment into ordinary
finitary proofs is [AdmissionPlan.md](AdmissionPlan.md). It gives the exact
admission inventory, proposed combinatorial minimality/goodness definitions,
cache boundaries and gates through per-configuration exclusion. Use it for
that work; historical experimental alternatives below are not extra obligations.

The combined computational milestone joins structural, encoding and coloring
certificates in one independently checked recording. M1–M3 are complete.
The semantic-interface redesign's 153 core assumptions now have ordinary
finitary proofs; the small sparse catalog prefix retains 10 mathematical
assumptions. Its combined full prefix has not been regenerated locally.
No generated
admissions are introduced. The structural subset now
has ordinary proofs for every computational interface, leaving only its two
global soundness assumptions; see [Current.md](Current.md) and
[StructuralCompletion.md](StructuralCompletion.md) for the closure audit. See [StructuralAssembly.md](StructuralAssembly.md)
for the exact, still experimental conclusion. The next algorithmic branch is
phase 6 below; this does not close the mathematical reducibility gate in phase 5.

The next execution sequence is [EndToEndPlan.md](EndToEndPlan.md). It targets
end-to-end checked 4CT relative to fixed mathematical assumptions, including
all finite coverage obligations; the historical milestones below are context.

## Fixed target and dependency spine

The unchanged public target throughout development is:

```
finitePlanarGraphC(G) => exists c. fourColoring(G,c)
```

G=(V,E), with unordered two-element edges, arbitrary finite vertex labels,
and a genuine noncrossing continuous drawing in C. The exact hypotheses and
binder scopes are documented in [definitions](../../definitions/four-color/README.md).
The supplied-embedding variant is a convenient consumer interface, not an extra
hypothesis of the final theorem.

The intended proof dependencies are:

```
finite graph/coloring transport ────────────────┐
finite plane drawing -> planar map -> dual ────┤
finite dart maps, Euler, surgery, Kempe theory ─┤
minimal counterexample -> occurrence lemma ────┤
reducibility soundness + checked catalog ───────┤
discharging soundness + checked coverage ──────┘
                  finite combinatorial four-color theorem
                              -> coloring of G
                              -> original challenge
```

The direction in the picture is schematic: the map coloring core does not
need the plane drawing library, while the final adapter does. In particular,
prove the finite core under finitary axioms; use one universe only for the
geometric adapter and final target. Do not make planarity mean colorability
or assume a configuration catalog is complete.

## 0. Computational feasibility pilot

Implemented pilot and measurements: [Pilot.md](Pilot.md). Four reference maps
pass the host checker, including cf328 where contraction is needed by this
criterion. Conditional Boolean closure proofs and one terminal charge inequality
pass independent kernel replay. The generic semantic lemmas, kernel-checked
table coverage and discharge-rule bounds are still pending: **phase 0's gate
is not closed**. Do not count these certificates as reducibility theorems.

The [isolated assumption-based experiment](Experiment.md) additionally checks
exhaustive partition coverage and concrete witnesses, including all 15 cf001
eliminations. Direct absorption reduces exported steps from 498,472 to 78,925
on that batch. The subsequent compact-mask implementation costs 50,498 generated /
39,997 exported; complete-catalog census shows that bulk shared-tree proofs are
needed before full scaling. Generic operation interfaces remain assumed; initial-coloring
coverage and the semantic reducibility connection remain open.

A [set-level prototype](Sharing.md) now computes whole Kempe pruning rounds on
shared trace/chromogram trees. It completes 23 sampled contraction obstructions
and constructs initial/contraction tables for all 633 configurations. Independent
host oracles check the bounded cases; there is no kernel certificate for this
new architecture yet. Mathematical work is organized around generic tree and
matching recurrences, rather than individual coloring/partition checks.

This should happen early, before committing to a large proof-data format.

0.1. Pin a reference data version; read the definitions of configuration,
ring, contract, occurrence and reducibility together. Write the exact semantic
contract of one reducibility certificate. Choose a small configuration, one
requiring nontrivial contraction/Kempe reasoning, and a larger ring instance.
Do not use a plain four-colorability SAT instance as a proxy for this contract.

0.2. Prepare a small common theorem interface for finite tables and Boolean
state sets using lists and function evaluation. Compare direct local proof
traces with a proved decision procedure; try SAT/LRAT only for precisely stated
propositional subgoals. Colors can be encoded by two rounded Boolean bits
internally, with a proved bijection to the ordinal fourColors. This is a proposed
optimization, not an alternate interpretation of the public palette.

0.3. Replay one nontrivial discharge decision branch too: bounds, symmetry
identification, a degree split, and a terminal charge or occurrence conclusion.
Measure kernel calls, exported steps/bytes, live slots, RAM and time separately
for library preparation and the instance. Include negative tests for a changed
contract, missing branch, wrong degree bound, reversed ring and wrong graph.

**Gate:** choose one certificate approach based on checked semantic adequacy and
measured costs. If the sample is too expensive, improve common Boolean/table
lemmas or certificate structure before expanding the dataset. Do not spend most
of the project on graph theory while leaving the computational feasibility unknown.
This phase is a real risk, not an assumption that all computations fit in memory.

## 1. General finite graph and coloring library

These are the first mathematical work items; each closes a small reusable interface.

1.1. Prove graph edge membership implies two distinct vertices in V. Prove
E is finite when V is finite. Cover the empty graph, isolated vertices, deletion
of vertices/edges, and induced subgraphs. Use the existing finite-subset/image,
function and pair lemmas. Keep this in a general graph library, not geometry.

1.2. Prove finite enumeration/relabeling: every finite simple graph has an
isomorphic graph on a natural-number vertex domain. Construct its edges using
the image of unordered endpoint pairs. Prove the inverse coloring transport.
Reuse equipotence and natural cardinality; do not rebuild finite counting.

1.3. Prove coloring restriction, transport by isomorphism, permutation of colors,
and union over disconnected components. Supply the empty coloring and extension
over an isolated vertex. These must preserve exact function domain, which
prevents an empty partial function from masquerading as a coloring.

**Gate:** a finite indexed problem can be colored and its coloring transported
back to arbitrary vertex labels. No topology or universes are involved.

## 2. Finitary combinatorial maps

2.1. Establish finite permutations, powers, orbit equivalence, cycles and orbit
counts over a finite dart set, using the list/function interfaces. Store maps
as finite functions with exact domains; validate range, inverses and identities
once. Avoid recounting orbits by repeated enumeration in each application.

2.2. Fix a dart convention compatible with the reference before translating
configuration constructors. One possible plain-map presentation is a fixed-point
free edge involution alpha and a vertex rotation sigma, with face cycles from
sigma composed with alpha. Prove any change of reference convention explicitly.
Faces are finite cycles here, not arbitrary subsets of C.

2.3. Define connected components by dart reachability and combinatorial genus /
Euler planarity. Prove edge deletion/contraction and splitting/gluing laws,
including loops and bridges that may appear in intermediate maps even though
the public graph is simple. Prove the combinatorial separation facts actually
used by Kempe/occurrence arguments.

**Gate:** use one coherent map representation for configuration constructions,
contractions and discharging. Isolated graph vertices have no darts and must be
handled separately; disconnected maps' face cycles must not be naively identified
with the single shared outer region in the plane. For a connected spherical map,
Euler is v-e+f=2; any disconnected formulation needs its own proved convention.

## 3. Bridge the geometric statement to the finite core

3.1. From a finite `planeGraphEmbeddingC` witness, construct a finite combinatorial
map representing the same abstract incidence graph, after separating isolated
vertices and components. Arbitrary edge curves have no tangent or polygonality
hypothesis. Use compact separation and the existing finite arc/grid infrastructure
to obtain controlled polygonal representatives or a directly justified rotation
system. Preserve all original incidences simultaneously.

3.2. Prove the resulting map is planar in the combinatorial sense. JCT can
justify separation and the relevant Euler induction, but JCT alone is not an
algorithm producing the finite map. General arbitrary-degree vertex neighborhoods
are a genuine additional obligation; the existing K3,3 three-arm construction
cannot simply be called with a larger degree.

3.3. Prove the duality and coloring transport needed by the reference's
**face-coloring** theorem. Deal explicitly with bridges, cut vertices, components,
and the correspondence between primal loops and dual bridges. Keep the exact
reference bridgelessness condition visible rather than assuming it for every
map. Reassemble isolated vertices and disconnected components at the end.

**Gate:** a checked implication from the finite combinatorial core theorem to
our `four-color-embedded` statement, with no extra geometric hypotheses.

**Important trap:** subdividing into grid edges and coloring that grid graph is
not enough. A subdivision can destroy an original adjacency requirement between
its endpoints. Preserve a contraction/rotation-map representation of the
original edges and prove the coloring transport through the chosen representation.

## 4. Minimal counterexamples and local color changes

4.1. Establish a finite induction/minimal-counterexample principle using dart or
vertex count, as appropriate to the fixed reference theorem. Handle degenerate
maps separately and prove that each reduction strictly decreases the measure.
No universe of all finite maps is required.

4.2. Prove Kempe component recoloring and its boundary consequences once. If
using edge colors of the dual cubic map, prove their relation to four face
colors, including the color group operations and normalization conventions.

4.3. Prove the exact connectivity/short-cycle exclusions required by configuration
occurrence and reduction. Follow the chosen reference interface; do not assert
that a minimal counterexample is a triangulation or sufficiently connected
without the augmentation, restriction and coloring-extension arguments.

**Gate:** the hypotheses under which a reducible configuration excludes a
minimal counterexample are available as proved theorems. A five-color theorem
may be a useful test if it exercises these same interfaces, but is not a
mandatory detour or evidence that the four-color computational part is solved.

## 5. Configurations, occurrence and reducibility

The [integrated cf219 experiment](DiagramCertificate.md) now connects checked
interior witnesses, Kempe closure, semantic SAT exclusions and LRAT in a single
recording. [Direct counterexample filters](InputCosts.md) reduce the complete
certificate to 3,419,294 exported steps / 51,526,285 bytes; both checkers pass. The experiment admits
generic semantic interfaces; it does not prove their geometric soundness or
remove the explicit lex-normalization condition. The [assembly contracts](DiagramAssembly.md)
remain the mathematical obligations. Definition-only native import removes 1.21M generated calls; the next
computational candidate is shared block observation. LRAT-ordered native
observations now expose requested output literals directly (see InputCosts.md
for the generation/export tradeoff). Eager target-DAG root packing
was tested and exceeded the resource caps; do not count an unproved root
exclusion as an input when estimating the complete computational cost.

5.1. Define a configuration's construction program, boundary ring, degree data,
and allowed contract. Relate the executable finite representation to the abstract
map. Prove geometric/rotation side conditions and well-formedness; adjacency
lists alone are not the complete occurrence contract.

5.2. Prove soundness of the chosen reducibility checker or trace format. Its
conclusion must allow extension/recoloring against an arbitrary permitted
exterior, not merely exhibit a coloring of the configuration itself. Build the
uniform C-reducibility route first, following the selected formal reference;
avoid maintaining a second D-only pipeline without a measured benefit.

5.3. Prove the occurrence theorem connecting a checked reducible configuration
inside a minimal counterexample to a strictly smaller admissible map and a
coloring extension. Preserve the ring correspondence and contraction conditions.

5.4. Import the matched finite catalog as ordinary definitions; replay every
entry, and prove the catalog-wide reducibility statement by a shared induction /
range-concatenation lemma. Release local instances after retaining their checked
summary. No host Boolean result is admissible as a kernel fact.

**Gate:** every catalog entry is reducible in the precise occurrence sense.

## 6. Unavoidability through discharging

Current implementation update: [AssemblyContracts.md](AssemblyContracts.md)
records a checked complete degree-5 root and the degree-generic importer.
All source presentations have been parsed; remaining full roots and the
configuration-exclusion bridge are open. Historical substage notes follow.

The implementation sequence and exact interfaces are in
[UnavoidabilityCertificates.md](UnavoidabilityCertificates.md). Its first
milestone checks all 1,989 terminal hubcap aggregations in `present7.v`, under
34 fixed global schemas. Local bounds remain explicit premises; neither
presentation coverage nor arity exclusion follows from this milestone.
[U2 degree-box certificates](PartsCertificates.md) now check containment,
intersection, exhaustive splits and vector rotations (689 cases, 36 fixed
schemas, 1,417,794 exported steps). Exact map-fit definitions are present;
geometric transport remains a global obligation.
[U3 discharge compilation](DischargeCertificates.md) now checks the exact
38-entry base, 71-entry symmetrization, constructor-aware mirror/converse,
source/target selection and classification. Its 121-case batch exports
2,389,524 steps under 67 fixed evaluation laws; no computation-soundness axiom
is used. [U4 local bounds](LocalBounds.md) now check full arithmetic/incompatibility
search DAGs, including two actual first-hubcap count premises. Checked reducible
occurrences and their minimal-counterexample guard are the remaining U4 work.
No complete hubcap, presentation coverage or unavoidability theorem is claimed.

6.1. Prove the finite degree sum / Euler charge identity and conservation under
redistribution. Use integer arithmetic and reusable finite sum/reindexing laws;
do not unfold arithmetic for each degree case. Choose the reference's scaling
so local charges remain integral.

6.2. Define and prove soundness of the bounded neighborhood search certificates:
degree intervals (including unbounded upper intervals), symmetry branches,
configuration matches and charge bounds. Every branch must cover its full input
case. Host-side memoization may share a result only under the same premises.

6.3. Replay the full matched discharge data. Prove symbolic high-degree cases
mathematically, so enumerating bounded examples does not silently omit arbitrarily
large degrees. Derive an occurrence from positive total charge under the
minimal-counterexample hypotheses.

**Gate:** catalog occurrence is unavoidable. Its data version, map conventions
and occurrence predicate must agree exactly with phase 5.

## 7. Final assembly and independent verification

7.1. Combine minimality, unavoidability and reducibility into the finite
combinatorial coloring theorem, under finitary axioms. Keep the main proof
builder wired through named dependencies; an unfinished obligation must fail
construction, never become an assumption.

7.2. Apply phase 3 to produce a coloring of the supplied plane graph, then remove
the existential embedding witness to prove the original `four-color` challenge.
No change to its statement or to the kernel is authorized by this plan.

7.3. Verify fresh one-universe construction, continuation from saved libraries,
saved reuse, and full independent replay. Retain a standalone `.umd/.ump` pair
and a compact cost report, with every external dataset identified by hash.
A proof checked only against a developed theory is not the final fresh test.

## Implementation and measurement discipline

- General finite graph definitions already live in `definitions/graphs.*`.
  Add reusable graph theory in `prover/graphs/` when proofs start. Keep project
  definitions under `definitions/four-color/` and specific orchestration,
  configuration and discharging code under `prover/four-color/`.
- Existing resources: finite cardinality and enumeration, list operations,
  integer/numeral arithmetic, functions and restriction, sets, topology/JCT,
  SAT/LRAT replay and small Boolean proof templates. None is a pre-existing
  general planar graph or configuration library.
- Add a proof-runner family and obligation DAG when the first real proof
  callbacks exist. The current two challenge builders declare no proved result.
- Cache structural/context laws and general local lemmas. Normalize concrete
  tables once and retain their access/shape theorems; avoid full unfolding at
  each occurrence. Bound scratch caches by one configuration/search branch.
- Save shared library checkpoints, not a state per configuration. Prefer a
  streamed certificate with dense reusable theorem slots; use existing proof
  compression after checking compatibility. Prune intermediate certificates
  and logs. Workspace stays below 5 GB.
- Reports must separate library preparation, geometric adapter, abstract
  combinatorics, reducibility instances, discharge instances, final assembly,
  and independent checking. Show generated/exported steps, bytes and time, and
  measure peak live theorem slots/RAM for computational batches.

The phase boundaries are consumer contracts, not claims that each phase fits
one turn. Once a phase's exact reference interfaces are audited, split its
implementation into concrete single-stretch proof goals. In particular, phases
0, 3, 5 and 6 must not be described as routine final assembly.
