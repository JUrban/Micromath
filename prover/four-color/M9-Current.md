# M9 continuation and checked topology

**Steps 1–3 are checked.** The [drawn ear
insertion](M9-Sol.md#3-insert-one-ear-and-recover-the-full-induction-hypothesis)
returns the full invariant required for a second ear on the same drawing.
The local geometric constructions below record the checked M9.6–7 milestones.
Their references to future redrawing describe the earlier side-mark approach.

## Active map assembly

Step 4 is checked. The retired polygonal-access source, its square-sector
proofs, and 47 exclusive challenge registrations were removed. The shared
square-boundary geometry still serves continuous K₃,₃. Straight traversal,
half-plane interpolation, reversal, and endpoint vanishing still serve the
transverse Jordan theorem. The theta dart-orientation example remains in
the ordinary Jordan check.

Both C checkers replayed the six M9.7 results and the four exit results for
steps 1–3, in fresh construction, continuation, and saved-result reuse on
the ordinary one-universe base. The fresh insertion generated 20,459,744
calls and exported 10,195,131 steps in 119,962,014 bytes. The exact
statements, per-mode times, and checker verdicts are in the [insertion
report](../../build/proof-dev/m9-step4-drawn-ear-insertion/report.json),
[crosscut report](../../build/proof-dev/m9-step4-jordan-crosscut/report.json),
and [transverse report](../../build/proof-dev/m9-step4-jordan-transverse-separation/report.json).
The definition-only registry, module isolation, and theorem-source-index
tests and both orientation regressions also passed.

Step 5 is checked. Its exit is `finite-drawn-graph-euler-map`, a
canonical primal map with full node fibers, distinct endpoint orbits,
and the Euler equality on every component. `graph-external-ear-word`
supplies the simple vertex word from the component path and first-contact
lemmas. `drawn-ear-exists` converts that word to the insertion theorem's
input. `drawn-two-connected-cycle-ear` supplies an initial cycle as one
retained edge and an ear closing it. Both C checkers accepted these results
in fresh construction, continuation, and saved-result reuse. [Finitary ear report](../../build/proof-dev/m9-external-ear-word-verified/report.json)
[Drawn ear and cycle report](../../build/proof-dev/m9-drawn-ear-existence-verified/report.json)
[Map assembly contracts](M9-Map.md)

The cycle base and the two-connected block induction now check. The cycle
uses the one-edge map and the same face and node splice as ear insertion.
The two distinct directed orbits have an identical trace, and the two
Jordan regions give distinct labels. `drawn-ear-supergraph` transfers an
ear from an active edge block to the original graph and certifies its edge
support. `drawn-two-connected-face-state` minimizes the number of unretained
edges among states with the Euler equality. Insertion gives a smaller
remainder whenever the chosen state omits an edge. Both C checkers
accepted each result in fresh construction, continuation, and saved-result
reuse on the ordinary one-universe base. [Cycle report](../../build/proof-dev/m9-cycle-base-verified/report.json)
[Block report](../../build/proof-dev/m9-ear-block-replay/report.json)
[Independent block replay](../../build/proof-dev/m9-ear-block-replay/independent-c-replay.txt)

| Theorem, fresh | Generated calls | Exported steps | Certificate bytes | Generation |
|---|---:|---:|---:|---:|
| Cycle dart map | 2,126,731 | 1,224,766 | 12,379,669 | 1.017 s |
| Cycle face state | 18,098,188 | 9,151,397 | 106,576,731 | 9.239 s |
| Ear in the original graph | 295,749 | 16,966 | 158,493 | 0.164 s |
| Two-connected face state | 15,648,924 | 8,488,718 | 98,020,297 | 8.388 s |

Fresh block verification exposed a preparation-order difference between
the two representations of the open ear in the closure step. Aligning the
two subset theorems to the same explicit open trace before transitivity
resolved it.

The primal incidence and component interfaces now check from the finitary
base in both C checkers. `drawn-primal-map-from-incidence` supplies the two
dart orientations of each edge, representatives for all active vertices,
and distinct node orbits across each edge. `drawn-primal-map-component`
identifies each map component as the preimage of a graph vertex component
under the tail projection. `drawn-primal-map-connected` gives the singleton
component family for a nonempty connected active graph.
[Incidence report](../../build/proof-dev/m9-primal-incidence-finitary/report.json)
[Component report](../../build/proof-dev/m9-primal-components-verified/report.json)
[Connected report](../../build/proof-dev/m9-primal-connected-verified/report.json)

`drawn-primal-map-orbit-counts` counts the node and edge orbit families by
bijections with active vertices and original edges. The general assembly
minimizes the size of an edge subset without a primal map. It invokes the
two-connected block proof, the bridge or empty-map construction, or a join
of proper edge subsets. The cut-vertex join exchanges two face successors,
merging one node orbit and one face orbit. The disjoint join adds the
componentwise counts.

Both C checkers accepted `finite-drawn-graph-euler-map` from the 52 ordinary
one-universe axioms, including fresh construction, continuation and saved-result
reuse. The result gives `mapPlanar` on every component restriction. The
coordinate regressions cover two cycles joined at a cut vertex, a bridge,
disconnected edges, isolated vertices and the empty graph.
[Exact statement](../../build/proof-dev/m9-finite-drawn-euler-map-verified/kernel-statements.txt)
[Costs](../../build/proof-dev/m9-finite-drawn-euler-map-verified/report.json)
[Independent C replay](../../build/proof-dev/m9-finite-drawn-euler-map-verified/independent-c-replay.txt)

| Mode | Generated calls | Exported steps | Certificate bytes |
|---|---:|---:|---:|
| Fresh | 20,666,492 | 10,583,404 | 126,433,566 |
| Continuation | 1,697,799 | 1,017,426 | 13,396,095 |
| Reuse | 6 | 4 | 40 |

Fresh generation took 10.495 s and used 20,626,220 calls in named preparation,
40,262 in the target and 10 outside.

Step 6 is checked. The dual constructor, orbit descriptions, Euler identity
and transfer to the original graph vertices all check from the finitary base.
[Coning contract](M9-Map.md#occurrence-coning-and-transport)

`occurrence-cone-dual-fields` constructs the dual directly with the stated
edge, node and face steps. `occurrence-cone-dual-node` identifies the orbit
of `(d,0)` as `{d} × 3`. Both C checkers accepted both theorems from the
43 finitary axioms in fresh construction, continuation and saved-result
reuse. [Dual field report](../../build/proof-dev/m9-occurrence-cone-fields7/report.json)
[Dual node report](../../build/proof-dev/m9-occurrence-cone-node2/report.json)
[Independent field replay](../../build/proof-dev/m9-occurrence-cone-fields7/independent-c-replay.txt)
[Independent node replay](../../build/proof-dev/m9-occurrence-cone-node2/independent-c-replay.txt)

The exact face classes and local geometry also check from the finitary
base. `occurrence-cone-dual-faces` proves equality of the whole orbit
with the tagged version of the corresponding primal class. Its reverse
inclusion projects the orbit at tag 0 or 2 and applies leastness to the
inverse primal permutation. `occurrence-cone-dual-geometry` uses the
distinct primal node classes across original edges to obtain a plain,
bridgeless, precubic dual. [Dual face report](../../build/proof-dev/m9-occurrence-cone-faces2/report.json)
[Geometry report](../../build/proof-dev/m9-occurrence-cone-geometry5/report.json)
[Independent face replay](../../build/proof-dev/m9-occurrence-cone-faces2/independent-c-replay.txt)
[Independent geometry replay](../../build/proof-dev/m9-occurrence-cone-geometry5/independent-c-replay.txt)

`occurrence-cone-dual-component` gives `component(dual,(d,0)) =
component(primal,d) × 3`. The forward inclusion uses closure of the product
under the dual edge and node steps. For the reverse inclusion, project the
dual component's base sides to the old carrier, prove closure under the
old face and inverse node steps, and recover all three tags by dual node
closure. Both C checkers accepted the component theorem in all three modes.
[Component report](../../build/proof-dev/m9-occurrence-cone-component2/report.json)
[Independent component replay](../../build/proof-dev/m9-occurrence-cone-component2/independent-c-replay.txt)

| Theorem, fresh | Generated calls | Exported steps | Certificate bytes | Generation |
|---|---:|---:|---:|---:|
| Dual fields | 803,590 | 514,676 | 5,145,176 | 0.416 s |
| Dual node | 827,867 | 529,622 | 5,296,355 | 0.466 s |
| Dual faces | 884,544 | 563,046 | 5,637,066 | 0.466 s |
| Dual geometry | 997,248 | 620,978 | 6,228,162 | 0.516 s |
| Dual component | 923,231 | 583,552 | 5,845,805 | 0.466 s |

`occurrence-cone-dual-counts` takes images of the original carrier indexed
by its node, face and component classes. The tag-zero and tag-two face
images are disjoint, and the bijections give their exact sizes. Plain edge
counts give the remaining edge term by cancellation of the factor two.
`occurrence-cone-dual-eligible` uses the counts to transfer Euler planarity
and proves the exact `mapEligible` predicate. `drawn-primal-cone-coloring`
chooses from each nonempty outgoing fiber and reads its tag-zero face color.
The assignment has exactly the original vertex domain, uses zero for empty
fibers, and assigns different colors to the endpoints of every original edge.
Both C checkers accepted each theorem in all three modes. The coordinate
regression exercises the dual counts and color transfer on a cut vertex,
bridges, disconnected components, isolates and the empty graph.
[Count report](../../build/proof-dev/m9-occurrence-cone-counts/report.json)
[Eligibility report](../../build/proof-dev/m9-occurrence-cone-eligible3/report.json)
[Vertex-color report](../../build/proof-dev/m9-primal-cone-coloring4/report.json)

| Theorem, fresh | Generated calls | Exported steps | Certificate bytes | Generation |
|---|---:|---:|---:|---:|
| Dual counts | 1,119,733 | 696,328 | 6,991,580 | 0.566 s |
| Dual eligibility | 1,299,520 | 796,384 | 8,012,880 | 0.617 s |
| Vertex-color transfer | 930,172 | 589,261 | 5,903,984 | 0.466 s |

`graph-chromatic-bound` is checked in both C checkers from the finitary base.
It uses the coloring's palette as a witness to the ordinal-palette predicate.
Membership minimality rules out a larger ordinal, and the natural-number
and integer-order laws give the final bound. Fresh construction generated
303,786 calls and exported 200,648 steps in 1,956,799 bytes. Continuation
generated 303,528 calls and reused the same certificate size. Saved-result
reuse generated six calls and exported four steps in 40 bytes.
[Fresh generation took 0.166 s.](../../build/proof-dev/m9-graph-chromatic-bound-final/report.json)
[Report](../../build/proof-dev/m9-graph-chromatic-bound-final/report.json)
[Independent C replay](../../build/proof-dev/m9-graph-chromatic-bound-final/independent-c-replay.txt)

### Conditional four-color theorem

Step 7 is checked. `four-color-from-combinatorial` uses the map theorem on
the supplied drawing, obtains an eligible occurrence dual, applies the
closed combinatorial premise, and transports its colors to the graph.
The exact statement audit matches the separately built combinatorial and
public challenge bodies. Both C checkers accepted fresh construction,
continuation from the Step 5 map checkpoint, and saved-result reuse. The
fresh challenge has the 52 axioms of the ordinary one-universe base.
[Statement audit](../../build/proof-dev/m9-four-color-from-combinatorial-verified/statement-audit.txt)
[Run report](../../build/proof-dev/m9-four-color-from-combinatorial-verified/report.json)
[Independent C replay](../../build/proof-dev/m9-four-color-from-combinatorial-verified/independent-c-replay.txt)

| Mode | Generated calls | Named preparation | Target | Outside | Exported steps | Certificate bytes | Generation |
|---|---:|---:|---:|---:|---:|---:|---:|
| Fresh | 21,095,374 | 21,086,773 | 8,591 | 10 | 10,819,311 | 129,755,798 | 10.597 s |
| Step 5 continuation | 414,067 | 406,297 | 7,764 | 6 | 262,174 | 3,444,088 | 1.519 s |
| Reuse | 6 | 0 | 0 | 6 | 4 | 40 | 0.968 s |

Hash-matched fresh construction peaked at 1,749,833 live theorem slots and
1,566,872 KiB RSS. The checked theory retains the Step 5 map theorem and
the conditional implication. [Fresh resource measurement](../../build/proof-dev/m9-four-color-from-combinatorial-verified/fresh-slots.txt)
[Map milestone reuse](../../build/proof-dev/m9-four-color-from-combinatorial-verified/map-milestone-reuse.txt)

`proof-dev.py verify` caught preparation-order and representation differences
at the interfaces. Exact field equations connect the normalized dart selectors
to the raw incidence map. Aligning the Euler terms to named count expressions
before additive normalization kept the repeated counts identical.

```sh
python3 tools/proof-dev.py topology four-color-from-combinatorial \
  --fragment universes --universes 1 --mode verify --profile
```

### Topological server handoff

The [server runner](ServerRun.md#m98-topological-four-color-theorem) audits
the exact ordinary one-universe public challenge. The producer proves the
Step 7 bridge inside the recording and retains it in the named lemma store.
Stage 10 holds the proved combinatorial proposition for the final application.
The original challenge and both proof window settings identify the journal.

On the bounded `cf001` fixture, both C checkers rejected the stage 10 prefix
and accepted the resumed certificate with the conditional bridge as its
endpoint. It used 60,740,453 generated calls and exported 31,068,066 steps
in 468,275,354 bytes. Producer wall time across the three invocations was
52.6 seconds with checkpoint I/O. Peak producer RSS was 781,696 KiB. The
base audit also rejected a conditional base, a two-universe base, and an
added theorem slot. A clean source overlay reproduced the fixture with
the same certificate hash.
[Fixture report](../../build/four-color/m9-topological-fixture.json)

The checkpoint fixture exposed a preparation-order difference in the
finite sum proof. The preimage proof aligns its domain membership before
applying the equality rewrite. The local inventory verified 39 pinned
references and all seven input archives.
The fresh server path rebuilds all seven degree archives and the 633-entry
native input cache. Input manifests support reuse when their witnesses use
the current `UM` headers.
[Fresh server walkthrough](ServerRun.md#fresh-clone-through-checked-proof)

A clean public clone with the setup changes applied fetched the pinned
references and CaDiCaL, built the replay tools, and reproduced the audited
public challenge and the degree-5 proposal. It generated the `cf001`
witnesses and extracted the bounded fixture as a standalone `.ump`. Both C
checkers accepted that file and the resumed stream. The full catalog run
remains the server verification gate.
[Clean-clone test log](../../build/four-color/m9-server-readiness/fresh-clone-tests.log)

The presentation cleanup passed a clean `-Werror` build of `all` and the
topological replay tools. The separately built independent checker reports
two unused parameters. Both C checkers accepted the bounded topological
fixture again with the same certificate hash and counts. Serial and
two-worker wheel runs matched their shared certificate hashes. The
parallel preparation test also matched the order and hashes of reflected
inputs before and after cache reuse.
[Parallel test](../../tests/test-four-color-parallel.py)

Archive preparation now uses a compiled exact-arity quiz search. Python
reconstructs the selected witness, and the proof consumers still validate it.
On the same complete degree-6 input, Python preparation took 13.962 s and
the compiled path took 4.855 s, with identical witness bytes and search
statistics before the header rename. Peak RSS was 113,568 and 111,260 KiB.
The differential test compares 102 reference and endpoint boxes, including
inner roots, rotations and sparse witnesses.
[Timing report](../../build/four-color/quiz-search-benchmark.json)
[Search regression](../../tests/test-four-color-quiz-search.py)

Micromath settings and witness headers now use `UM` exclusively. Earlier
prepared inputs require regeneration. The [runbook](ServerRun.md) describes
the fresh build and preparation steps.
The rebuilt replay tools, server setup, clean challenge and proof extraction
regressions passed. Both C checkers accepted the fresh topological fixture
and its standalone certificate, preserving 60,740,453 generated calls,
31,068,066 exported steps and 468,275,354 certificate bytes. The 11 direct
quiz cases passed both checkers and rejected 15 mutations. A baseline
recompilation confirmed that the quiz test's expected schema count was stale:
both versions use 81 and produce identical challenges and proofs.

Compiled preparation now handles map/audit and structural witnesses,
interval classification, quiz navigation, and archive encoding. Python retains
orchestration and search decisions. Rule tables are reused within a degree.
The [runbook](ServerRun.md) includes the new Python development-header
requirement and Python comparison switches. On the same complete degree-6
input, preparation fell from 5.012 s to 2.138 s with identical bytes and
search statistics; peak RSS changed from 111,260 to 116,348 KiB.
[Measurements and validation](../../build/four-color/host-preparation-benchmark.json)
[Native preparation regression](../../tests/test-four-color-host-preparation.py)

Both C checkers accepted the degree-5 saved-archive presentation in file
and streaming modes with identical certificates. The experimental live-source
replay exposed two arithmetic representation mismatches. Sum cancellation
now folds the negated endpoint before guarded transitivity. Multiplication
by a negated argument now uses the proved integer closure of negation to
remove a redundant `toInt` from the unfolded branch. Both C checkers accepted
the repaired degree-5 experimental replay with its ten fixed assumptions.
The archive regression streams this replay to stay within its memory budget.

The signed server profile passed the ordinary degree-5 fixture with both
the original and repaired arithmetic. Both C checkers accepted the same
certificate with zero added assumptions, 55,846,311 generated calls,
25,685,812 exported steps and 363,443,422 bytes. This check covers the degree-5
consumer and its four live configurations. The full catalog is the next
server check. [Signed comparison](../../build/four-color/live-source-signed-comparison.json)

## Crosscut and ear insertion

The [obligation graph](m9-crosscut-ear-plan.json) tracks the geometric and
incidence dependencies of the insertion.

The open-region component criterion uses an open ambient set D, an open
connected region W contained in D, and the inclusion
`closureC(W) ∩ D ⊆ W`. For a point of D outside W the inclusion excludes
membership in the closure. A positive ball missing W gives relative
openness of D minus W, so the component cannot cross from W into its
complement. The relative closure law for a component of an open set follows
from `connected-closure-component` applied to the component itself.

For theta classification keep the complement O of all three traces fixed.
For each omitted arm, the other two traces form a Jordan curve. The omitted
arm's open trace is connected and lies on one side. The opposite side is
contained in O and has closure given by `jordan-common-boundary`. The
open-region criterion identifies it as a component of O.

For an arbitrary component W of O, step 1 supplies an omitted open arm. Its
closure meets the complement of the other two traces only in W. To see this,
a closure point in O belongs to W by the relative closure law. A closure
point outside O and outside the two retained traces would lie on the omitted
open arm. Apply the open-region criterion in the complement of the two
retained traces. W is a whole Jordan side and must be the side opposite the
omitted arm. The different boundary traces distinguish the three components.

The crosscut wrapper accepts either ordered supplied Jordan side in the
first slot. Cut the boundary at the two endpoints, reverse the second
boundary arc for the theta predicate, and apply theta classification. The
region opposite the crosscut is the second supplied side, since the open
crosscut is in the first. The other two regions partition the first side
with the crosscut deleted and retain their labelled boundaries.

Both C checkers accepted theta classification and the factored
`jordan-crosscut` in fresh, continuation and saved-result reuse. The fresh
inputs contain the 52 ordinary one-universe axioms. The original crosscut
statement is identical after factoring. [Theta report](../../build/proof-dev/m9-crosscut-verified/report.json)
[Exact crosscut statement](../../build/proof-dev/m9-crosscut-final-verified/kernel-statements.txt)
[Crosscut report](../../build/proof-dev/m9-crosscut-final-verified/report.json)
[Independent C replay](../../build/proof-dev/m9-crosscut-final-verified/independent-c-replay.txt)

| Theorem and mode | Generated calls | Exported steps | Certificate bytes | Generation |
|---|---:|---:|---:|---:|
| Theta classification, fresh | 18,104,297 | 8,963,518 | 104,012,519 | 9.835 s |
| Theta classification, continuation | 131,968 | 85,693 | 1,124,983 | 1.016 s |
| Factored Jordan crosscut, fresh | 18,131,108 | 8,986,180 | 104,362,146 | 15.753 s |
| Factored Jordan crosscut, continuation from theta | 45,096 | 31,779 | 409,425 | 2.068 s |

Each saved-result replay generated six calls and exported four steps in
40 bytes. Fresh `jordan-crosscut` used 18,087,029 calls in named preparation,
44,069 in the target and 10 outside. It peaked at 1,507,457 live theorem slots.

```sh
python3 tools/proof-dev.py topology theta-component-classification jordan-crosscut \
  --fragment universes --universes 1 --mode verify --profile
```

For ear insertion, use the fixed original embedding and its restriction
to the currently retained edges. The face selected by a point of the open
ear is a component of this restricted drawing. Its closure is the region
union the Jordan curve carried by its oriented face walk. The component
criterion identifies it as a side of that curve, so the crosscut wrapper can
be applied with this side first. The two boundary pieces are oriented paths
in the old face walk. The outgoing new dart at each old endpoint is inserted
into the node cycle at the corner used by that face walk. At an internal ear
vertex the two new outgoing darts form a two-cycle. Joining each boundary
piece with the oppositely oriented ear path covers all new darts once while
retaining all other oriented faces. The output must exhibit the same
face-walk/component predicate on the enlarged subdrawing.

Keep the fixed `planeGraphEmbeddingC` witness and a retained edge subset
K. A dart is an ordered pair (u,v) with {u,v} in K, and dart reversal E is
the swap of the pair. The state should carry face and node permutations on
these darts, with F carrying each arrival to an outgoing dart and
`F = inverse(N) ∘ E`. Require each face orbit to have distinct tails
and carry one complementary component, with closure equal to the component
union the face trace. The node orbit at any dart is the entire set of darts
with its tail. This contract makes the two orientations of a cycle separate
faces even when their traces coincide. Attach the ear at the two incoming
darts of the selected face, and keep the original position and arc graph.

The first graph-independent prerequisites are the ambient
`drawn-face-crosscut` and a finite oriented arc chain realization. The
former replaces one component of an arbitrary closed drawing trace and
keeps every other component. The latter builds the ear and facial subarcs
by repeated `arc-concat`, preserving the endpoints and exact trace. Its
consumer must derive ordered incidence from the original drawing and simple
dart paths.

`drawn-ear-cut-regions` gives the complete region update for the retained
original drawing. Its witness is `(oldFace,((A,B),(R_A,R_B)))`, where
`oldFace` is the oriented orbit selected by the open ear. It gives the
two cut arcs of that orbit's Jordan boundary, the child component roots
and closure identities, and the unchanged component at every point of
the old complement outside the cut face. Both C checkers accepted fresh,
continuation and saved-result reuse with the ordinary one-universe base.
Fresh generation took 9.339 s for 18,468,896 generated calls, 9,147,817
exported steps and 106,379,733 bytes. Continuation took 1.017 s for 24,664
calls, 16,851 steps and 216,826 bytes. The reuse proof used six calls,
four steps and 40 bytes. [Statement](../../build/proof-dev/m9-ear-regions-verified/kernel-statements.txt)
[Costs](../../build/proof-dev/m9-ear-regions-verified/report.json)
[Second checker](../../build/proof-dev/m9-ear-regions-verified/independent-c-replay.txt)

### Oriented ear splice

Select the old oriented face by the complementary component containing the
open ear P from a to b. Take the incoming old dart at each endpoint in that
face. The virtual swap of their successors gives two directed words A from
a to b and B from b to a. The words are disjoint and cover the old orbit.
Their arc realizations use the original embedding and agree exactly with
the traces of the word supports.

The ear contour visits both directions of the entire simple ear, turning at
its two endpoints. The physical splice exchanges successors at each pair
of old and ear arrivals. The same permutation results by first cutting
the old contour and the ear contour, then joining the crossed parts. This
gives exactly A followed by reverse P and B followed by P. At each endpoint
the two exchanged node successors have that endpoint as their common tail.
The old and ear dart blocks share no other tails. The splice therefore
keeps one node orbit for each full outgoing fiber.

The supplied-boundary crosscut takes the arcs realized by A and B. It reverses
B for the common theta orientation and returns regions whose boundaries
are the traces of A followed by reverse P and B followed by P respectively.
The new label graph assigns these regions to those two exact directed
orbits and retains the other old labels. A point of a retained region has
the same ambient path component after the cut. A point in the new
complement that belonged to the selected region lies in one of the two new
regions. The child orbits have distinct tails by the injectivity of the
old and ear walks and by the omitted endpoint in each directed piece.

`drawn-ear-insertion` takes the original finite plane drawing, its retained
edge set K and a `drawnFaceWalkStateC`, and an ear with k edges. It gives the
same state predicate on K union the original ear edges. Its witness
carries the selected old face and the ordered old dart supports. It
asserts membership of the two prescribed spliced orbits and preserves
every other face and its label. The active vertex, edge and face counts
increase by k−1, k and 1.

Both C checkers accepted the insertion in fresh, continuation and saved-result
reuse. The fresh input contains the same 52 named axioms as the ordinary
one-universe base. [Exact kernel statement](../../build/proof-dev/m9-ear-insertion-verified/kernel-statements.txt)
[Run report](../../build/proof-dev/m9-ear-insertion-verified/report.json)
[Independent C replay](../../build/proof-dev/m9-ear-insertion-verified/independent-c-replay.txt)

Both C checkers replayed the insertion after factoring the map-attachment
helper for the cycle base. The fresh challenge and certificate hashes match
the post-retirement replay. [Current run report](../../build/proof-dev/m9-step3-common-pieces-replay/report.json)
[Second checker](../../build/proof-dev/m9-step3-common-pieces-replay/independent-c-replay.txt)

Both C checkers accepted the insertion again after the map assembly changes.
The exact statement is identical to the shared-pieces replay. The fresh
certificate contains 10,195,131 exported steps in 119,962,165 bytes.
[Latest insertion report](../../build/proof-dev/m9-ear-shared-arcs-current/report.json)
[Independent C replay](../../build/proof-dev/m9-ear-shared-arcs-current/independent-c-replay.txt)

| Theorem and mode | Generated calls | Exported steps | Certificate bytes | Generation |
|---|---:|---:|---:|---:|
| Face labels from the common pieces, fresh | 19,166,254 | 9,517,743 | 111,097,710 | 11.136 s |
| Ear insertion, fresh | 20,459,744 | 10,195,131 | 119,962,014 | 13.291 s |
| Ear insertion, continuation | 508,480 | 305,501 | 4,022,699 | 1.467 s |
| Ear insertion, reuse | 6 | 4 | 40 | 0.866 s |

Fresh insertion used 20,132,272 calls in named preparation, 327,462 in the
target and 10 outside. The fresh construction peaked at 1,691,298 live
theorem slots. Peak child RSS across the verification run was 1,496,668 KiB.
The [resource measurement](../../build/proof-dev/m9-ear-insertion-verified/fresh-resources.txt)
used the same input and certificate hashes as the checked fresh proof. The [common pieces report](../../build/proof-dev/m9-common-face-labels-verified/report.json)
and [supplied-boundary report](../../build/proof-dev/m9-supplied-boundary-crosscut-verified/report.json)
include both checker verdicts for their respective interfaces via their
sibling independent replay logs.

```sh
python3 tools/proof-dev.py topology drawn-ear-insertion \
  --fragment universes --universes 1 --mode verify --profile
python3 tests/test-m9-ear-insertion.py
```

The exact-coordinate examples exercise opposite cycle orientations with the
same trace, a chord, a second ear with an internal vertex, and insertion in
the exterior. They compare the two prescribed orbit words and the physical
face and node exchanges to rotations recovered independently from the
coordinates. The fresh proof runner also caught representation differences
between a named graph operation and its opened form, and between an
existential record and its projections. Explicit definition conversions
and reuse of the original witnesses resolved them.

The saved insertion state is available through
`python3 tools/proof-dev.py latest topology`. Its continuation checkpoint
replayed the named insertion theorem in four exported steps.

## Theta closure exclusion

The challenge uses `X=(F0,(F1,F2))` and `Y=z`. The two endpoints are read
from F0. The premise asserts three arcs, distinct common endpoints, the three
exact pairwise contacts, and membership of z in the complement of the total
trace T. The conclusion is the disjunction of the three disjointness claims
between the endpoint-deleted traces and the closure of the path component of z.
The [obligation graph](m9-theta-plan.json) tracks this proof.

Assume all three disjointness claims fail. For arm i, call the union of the
other two traces S. A witness p belongs to the arm with its endpoints removed
and to the component closure. The theta incidence hypotheses put p in V,
the open complement of S. The component W of z in the complement of T is
connected and lies in V. Apply `connected-closure-component` to put z in
the component of p in V. Reverse that path joining and apply
`open-path-joined-arc`. The resulting arc is in V and runs from z to p.
Restrict it at first contact with T. The restricted arc starts at z and
intersects T exactly in its leaf. The leaf lies on arm i and off S.

The three restrictions avoid each other's leaves, so
`three-arcs-disjoint-star` gives a star with the same leaves. Its trace
containment and the resulting other-leaf exclusions bound each spoke's
contact with T by its own leaf. The star center is off T because it belongs
to a spoke and differs from that spoke's leaf.

Split each theta arm at its leaf and orient both halves towards the leaf.
The nine edges have rows indexed by the two original endpoints and the star
center, and columns indexed by the leaves. Two halves of one arm meet only
at their leaf. Halves of different arms can meet only at an original endpoint,
and each half omits the opposite endpoint. Two spokes can meet only at the
center. A spoke can meet a half only at the spoke's leaf, which is on its own
original arm alone. These bounds give the 36 contacts required by
`topology_k33_assemble`. Apply `continuous-k33-obstruction` to contradict
the three closure contacts.

Both `check-solution` and the C checker compiled from `implementations/check.c`
accepted continuation, fresh, and saved-result reuse. The fresh challenge has
the same 52 axioms as the ordinary one-universe base. The
[printed challenge](../../build/proof-dev/m9-theta-verified/kernel-statement.txt),
[runner report](../../build/proof-dev/m9-theta-verified/report.json), and
[second checker log](../../build/proof-dev/m9-theta-verified/independent-c-replay.txt)
record the formula, measurements, and replay hashes.
Times are generation wall time.

| Mode | Generated calls | Exported steps | Certificate bytes | Wall time |
|---|---:|---:|---:|---:|
| Fresh | 13,482,018 | 6,400,184 | 70,963,940 | 6.431 s |
| Continuation | 407,582 | 267,975 | 3,526,624 | 1.017 s |
| Reuse | 6 | 4 | 40 | 0.566 s |

Fresh generation used 12,957,607 calls for named preparation, 524,401
for the target, and 10 outside named builders. Continuation used 165,
407,411, and 6 respectively. A byte-identical fresh replay peaked at
974,284 KiB RSS. Its highest exported theorem slot was 24,986 (zero-based).
The [resource log](../../build/proof-dev/m9-theta-verified/fresh-resources.txt)
records that replay. The continuation state is available through
`python3 tools/proof-dev.py latest topology`.

```sh
python3 tools/proof-dev.py topology theta-component-misses-arm \
  --state build/proof-dev/m97-gate2-verified/jordan-transverse-separation-theory.umd \
  --fragment universes --universes 1 --mode verify --profile
```

`proof-search.py` located the split and contact interfaces. The first
continuation trial caught the opaque unordered-pair constructor incorrectly listed
in a fold scope. A debugger located the failing entry, and the proof uses the
existing unordered-pair membership lemmas with that entry removed.

## M9.7 common boundary and local transverse separation

Gate 2 is checked. `jordan-common-boundary` and `jordan-transverse-separation`
passed ordinary one-universe replay in both C checkers. The latter consumes the component-witness variant, so arguments with a supplied
pair keep that pair. The [obligation graph](m9-separation-plan.json) tracks the
implementation and replay of the mathematical contracts below.

### Arc outside a ball

`jordan-arc-outside-ball` uses `X=f`, `Y=(p,r)`. If `f` is simple closed,
`p∈J=curveImage(f)`, and `r` is real and positive, it produces a simple arc `A`
with `K=curveImage(A)⊆J` and `J⊆K∪ball(p,r)`. Choose the half-open parameter
`t` of `p`. At `0<t<1`, choose `a<t<b` strictly inside the unit interval so that
`[a,b]` is in the continuity window at `t`. Keep the wrapped subarc. At `t=0`,
use continuity at both 0 and 1, whose values agree. Choose `a` near 0 below the
midpoint and `b` near 1 above the midpoint. Keep the ordinary subarc, since both
pieces of the wrapped interval map into the ball. Use `closed-curve-two-arcs`
for the two arc proofs and the exact union of their traces.

### Common boundary

`jordan-common-boundary` uses `X=f`, `Y` the supplied component witness. Let
`U=p0(Y)`, `V=p1(Y)`, and `J=curveImage(f)`. The hypotheses are
`simpleClosedCurve(f)` and `twoComponentsC(cpxComplement(J),Y)`. It concludes
`closureC(U)=U∪J` and `closureC(V)=V∪J`.

For any positive ball `B` centered on `J`, use the arc above and apply arc
nonseparation to its complement. If `B` misses `U`, that connected complement
is contained in the disjoint open union `U∪(V∪B)` and meets both members because
`K⊆J`. The resulting separation is impossible. The same argument for `V`
shows `J` lies in both closures. Each open component lies in its own closure,
and a point in the opposite open component admits a ball disjoint from the
first. The supplied cover accounts for every point of each closure.

### Connected half balls

`plane-segment-in-ball` uses `X=(a,b)`, `Y=(p,r)`. Distinct points `a,b` in
`ball(p,r)` give `pathInC(planeSegmentCurveC(a,b),ball(p,r))`. Bound interpolated
sup distances from the center by the maximum of the two endpoint distances.
`plane-half-ball-connected` uses `X` the oriented line and `Y=(p,r)` and proves
connectedness of `ball(p,r)∩planeLeftSideC(X)`. Use the same straight traversal
in the ball and in the strict left plane. Equal endpoints have a constant
path. Reversing the line handles the negative side.

### Transverse separation

`jordan-transverse-separation-with-components` uses `X=(f,Ycomponents)`;
`jordan-transverse-separation` uses `X=f` and obtains a witness from `jordan-curve`.
Both use `Y=((p,(q,r)),(a,b))`. Here `p,q` are distinct complex points, `r` is
positive real, and inside `ball(p,r)`, membership in `curveImage(f)` is exactly
zero `planeSideValue((p,q),z)`. The arbitrary marks `a,b` are in the ball and
have strictly opposite signs, in either order. The conclusion is
`!pathJoinedC((a,b),cpxComplement(curveImage(f)))`, with the same mark record
read by projections.

The center has sign zero and lies in the ball, hence is on the trace. By
common boundary the ball meets each supplied component. Every complement
point in the ball belongs to one of the two open halves. Each half is
connected and contained in the complement, so it lies in the supplied
component it meets. The two component witnesses force opposite assignments
for the halves. A path between the given marks would have connected image in
the complement and meet both components, contradicting their separation.

### M9.7 replay and cost

`check-solution` and the separate C checker from `implementations/check.c`
accepted all six results in fresh, continuation, and saved-result reuse modes.
Each fresh input has the 52 named axioms of the ordinary one-universe base.
The [printed kernel statements](../../build/proof-dev/m97-gate2-verified/kernel-statements.txt)
show the exact three consumer formulas. The
[proof report](../../build/proof-dev/m97-gate2-verified/report.json) records
the challenge dump hashes, commands, and costs. The
[independent C replay record](../../build/proof-dev/m97-gate2-verified/independent-c-replay.txt)
records all 18 verdicts and the checked input and certificate hashes.

Fresh costs include prerequisite preparation. Times are generation wall time.

| Challenge | Generated calls | Exported steps | Certificate bytes | Wall time |
|---|---:|---:|---:|---:|
| `jordan-arc-outside-ball` | 1,289,535 | 726,060 | 7,314,198 | 0.718 s |
| `jordan-common-boundary` | 6,197,062 | 3,367,688 | 34,217,365 | 3.282 s |
| `plane-segment-in-ball` | 1,076,853 | 616,216 | 6,190,570 | 0.579 s |
| `plane-half-ball-connected` | 1,256,641 | 724,094 | 7,288,198 | 0.681 s |
| `jordan-transverse-separation-with-components` | 6,404,378 | 3,479,709 | 35,354,081 | 3.443 s |
| `jordan-transverse-separation` | 17,543,355 | 8,647,549 | 93,416,515 | 10.717 s |

Common-boundary generation used 6,153,738 calls in named preparation, 43,314
in the target, and 10 outside. Fresh transverse separation with supplied
components used 6,345,656, 58,712, and 10 calls respectively. Fresh transverse
separation with the Jordan witness builder used 17,542,591, 754, and 10 calls.
The reusable arc-complement argument and the Jordan witness proof account for
most generation. The continuation measurements use the preceding challenge's
saved state in the same run.

| Challenge | Generated calls | Exported steps | Certificate bytes | Wall time |
|---|---:|---:|---:|---:|
| `jordan-common-boundary` | 4,243,601 | 2,424,607 | 31,890,901 | 2.776 s |
| `jordan-transverse-separation-with-components` | 61,584 | 40,225 | 525,370 | 0.483 s |
| `jordan-transverse-separation` | 5,862,446 | 3,261,113 | 43,017,911 | 3.693 s |

Saved-result reuse took six generated calls and four exported steps for each
challenge, producing 40-byte certificates. The latest reusable state is located
with `python3 tools/proof-dev.py latest topology`.

```sh
python3 tools/proof-dev.py topology jordan-arc-outside-ball jordan-common-boundary \
  plane-segment-in-ball plane-half-ball-connected \
  jordan-transverse-separation-with-components jordan-transverse-separation \
  --fragment universes --universes 1 --mode verify --profile
```

The definition tests assert the two supplied projections, the pointwise diameter
condition, both sign orders, and the original marked-pair conclusion. The
module and source-index tests also passed. `proof-plan.py` tracked the exact
consumer dependencies and `print-dump --math` verified the theorem layouts.
The existing `jordan-curve` builder exposed two representation mismatches. The
continuous-map output proof now transports the named domain and image to the
projection images with checked equalities. The coordinate-span proof aligns the
arc endpoint alias before taking a contradiction. Both are exercised by the
fresh and continuation builds of the general transverse theorem. Simultaneous
redrawing and the graph-cycle deletion consumer remain in gates 3 and 4.

## Retired M9.6 experiment

This section records the pre-retirement proof and measured costs.

### Combined edge and turn

`plane-polygonal-edge-and-turn` takes `X=((n,v),(U,D))` and `Y=((p,r),(T,(α,β)))`. Write `B=squareBoundaryLoopC(p,r)` and `S=cpxComplement(D)`. The first feasibility gate is checked.

| Hypothesis | Later supplier |
|---|---|
| The exact [indexed polygonal side-pairing hypotheses](#indexed-polygonal-side-pairing) for `(n,v),(U,D)`, including `n>0`, consecutive and nonincident trace simplicity, open isolation and the two straight cut triples. | `arc-trimmed-middle` supplies the trimmed contacts. The later M9.6 polygonal-redrawing lemma supplies the simple polygonal middles in disjoint open neighborhoods, with the start and arrival stubs retained. |
| `p` is complex and `r` is real and strictly positive. | The vertex-star construction, followed by selecting the local square inside the radial neighborhood. |
| Every half-open parameter `t` with `B(t)∈D` belongs to `T`. | The exact retained radial slice on the square boundary and unique half-open parameters from `square-boundary-coordinates`. |
| `T` is finite, `T⊆[0,1)`, and `α,β∈T`. Either `α<β` and there is no `t∈T` with `α<t<β`, or `β≤α` and there is no `t∈T` with `α<t` or `t<β`. | The finite retained contacts and restricted cyclic rotation. `β` labels `E(d)`, and `α` labels its clockwise predecessor, `inverse(N)(E(d))`. The wrapped case permits `α=β` when only one arm survives. |
| `v[n+1]=B(β)` and `v[n+2]=p`. | The M9.6 vertex-star and edge-redrawing constructions match the arrival cut to the boundary contact and retain its straight radial continuation to the center. |

The conclusion gives one positive real tolerance `ε` and both universally quantified cut joins from `plane-polygonal-sides-joined`. Any two marks in the corresponding cut balls and on their prescribed left sides are joined in `S`. The same holds for two prescribed right marks. The right sides are the left sides of the reversed directions, and `plane-side-reversal` gives the negation of the determinant on reversal.

The same conclusion selects half-open parameters `a,b`. The mark `B(a)` is within `ε` of `B(α)` and strictly left of `p→B(α)`. The mark `B(b)` is within `ε` of `B(β)` and strictly left of `B(β)→p`. It proves `pathJoinedC((B(b),B(a)),S)`. For every departure left mark `z` in the radius-`ε` ball at `v[1]`, it proves both `pathJoinedC((z,B(b)),S)` and `pathJoinedC((z,B(a)),S)`. The terminal collinear side law transports the sign of the exact incoming mark across the arrival cut. [Kernel statement and definitions](../../build/proof-dev/m96-edge-and-turn-verified/combined-statement.txt)

## Polygonal side paths

Use a small vertex displacement on each side and join consecutive displaced vertices by straight segments. For noncollinear incoming and outgoing travel vectors `u,v`, the displacement `v-u` has determinant `det(u,v)` against both vectors. Choose its sign to make both determinants positive. For a collinear continuation the travel vectors have the same direction, so a positive quarter-turn of either works. A reversal would give overlapping adjacent segments. Negation gives right displacements. The displacements can be scaled arbitrarily small. The terminal points are the prescribed marks on their signed sides.

The two displaced endpoints of a segment lie on its same signed side. The determinant interpolates affinely along the straight join, so the join avoids that segment and any adjacent arm on its opposite closed side. If the preceding arm lies strictly on the chosen side of the segment, the segment's original head lies on that side of the preceding arm's oriented line. Choose the head displacement small enough to preserve this strict sign. The displaced tail already has that sign by construction, so the whole join also avoids the preceding arm. The symmetric argument uses the tail displacement if the next arm lies strictly on the chosen side. The zero-determinant case needs only avoidance of the segment's own supporting line. This proves clearance from both neighboring segments, including straight continuations.

Compact separation gives positive clearance from every nonincident segment and from the closed complement of the isolation set. A straight join moves by at most the maximum of its two endpoint displacements in the sup metric, so one sufficiently small bound enforces these conditions and the adjacent-arm sign inequalities for the whole finite list. Angle compatibility inside a bend follows from the sign of the single common displaced vertex. The finite path chain composes the joins in the obstacle complement. Reversing a supporting direction negates the determinant, so the existing witnesses exchange labels. The indexed theorem below proves the pairing for the whole finite list.

## Radial sector

Parameterize the positively oriented square boundary on `[0,1]`, using the unique half-open parameter for each contact. Follow the positive cyclic span from the outgoing left mark to the incoming left mark. The two marks lie strictly between the outgoing arm and the reversed incoming arm in that order. For distinct arms, clockwise predecessor means there is no retained contact in this open gap. For a single arm the gap is the boundary minus that contact, and the same mark order means the span avoids it. Thus the closed mark span can contain the seam and contains no retained contact. Its image lies in the obstacle complement by the exact boundary slice. Reverse this path to traverse the turn. The same argument applies to two rays at a bend.

`concat-closed-half-values` reads both closed halves of a concatenation. Endpoint agreement supplies the second read at the midpoint. `square-boundary-face-values` composes the half embeddings and evaluates each closed face using its scalar segment. `square-face-parameter-segments` identifies those embeddings with the scalar traversals of the four parameter quarters. `square-face-determinant` computes the determinant as the radius times the oriented coordinate increment. Together, `square-boundary-face-sides` and `square-boundary-ordered-face-pair` prove the outgoing left sign for the later point and the incoming left sign for the earlier point on a common closed quarter.

`square-boundary-next-left-mark` and `square-boundary-prev-left-mark` select the face extending in the required direction and choose a parameter inside the available angular and continuity bounds. Both choices work at interior corners. `square-retained-turn` uses an intermediate limit for an ordinary gap. For a wrapped gap with positive incoming parameter it chooses marks on opposite sides of the seam. For an incoming parameter of zero it uses the backward face ending at one, identifies the two seam values, and chooses both marks beyond the predecessor. It applies `closed-curve-retained-gap-joined` and reverses the result to traverse incoming to outgoing.

## Directed boundary span

For distinct `a,b` in `[0,1)`, the positive span from `a` to `b` is `[a,b]` when `a<b` and the existing wrapped span for `(b,a)` when `b<a`. When `b=0`, that wrapped span ends at `1`, whose image is the same seam point. A simple closed curve restricted to this span joins its prescribed endpoints inside the span's image. The proof uses `closed-interval-arc`, `subarc-endpoints`, `subarc-image` and `closed-wrapped-subarc`.

`closed-curve-directed-span-joined-in` takes `X=(f,S)`, `Y=(a,b)` and the same simple-curve and half-open parameter guard. If every parameter of the directed span maps into `S`, the two marks are joined in `S`. This is the path construction used after reading the strict angular gap of the retained star.

`closed-curve-sector-joined` takes `X=(f,S)`, `Y=((a,b),(lo,hi))`. The marks are half-open parameters of a simple closed curve. If `a<b`, the safe parameter interval `[lo,hi]` contains both. If `b<a`, `a` belongs to `[lo,1]` and `b` belongs to `[0,hi]`, and both intervals are safe. Here safety means each parameter in the indicated intervals maps into `S`. The conclusion is `pathJoinedC((f(a),f(b)),S)`. This lemma derives containment of the mark span in the free sector from the interval bounds.

`closed-curve-retained-gap-joined` takes `X=(f,(K,T))` and `Y=((α,β),(a,b))`. Here `T` is the retained contact parameter set, `K` the obstacle and `f` a simple closed curve. It assumes that if a half-open parameter maps into `K`, that parameter belongs to `T`. The ordinary gap excludes retained contacts with `α<t<β` and requires `a<b`, `α<a`, `b<β`. For a gap across the seam it excludes retained contacts satisfying `α<t` or `t<β`. The marks can be ordered in either piece alone, or split with `α<a` and `b<β` when `b<a`. No inequality between `α` and `β` is needed by the proof, so the latter case applies to the one-arm return. The theorem concludes that `f(a),f(b)` are path joined in `planeComplementC(K)`. It first converts contact exclusion into avoidance on the half-open gap and applies `closed-curve-ordered-gap-joined`, which derives the safe closed window. In the split case the seam value is read at parameter `0`.

## Straight line orientation

`planeSideValue((p,q),z)` is `det(q-p,z-p)`. A positive value means left. `plane-side-reversal` states that swapping `p,q` negates the value at the same `z`. `planeLineOffsetC((p,q),(t,w))` is `p+t(q-p)+w J(q-p)`, with `J` the counterclockwise quarter-turn and totalized real coefficients. `plane-offset-side-value` gives `w*((Re(q)-Re(p))²+(Im(q)-Im(p))²)`. In particular the side value is independent of the longitudinal parameter `t`. Both equations are unconditional under the existing coordinate totalizations.

`plane-unit-ray` takes distinct complex `p,z`. For `r=dist(z,p)` and `v=planeUnscale((p,r),z)` it gives `v ∈ complexes`, `dist(v,0)=1` and `planeSimilarity((p,r),v)=z`. The segment construction scales this constant unit vector by the real interval traversal from `0` to `r`.

## Signed affine segments

`plane-segment-curve` proves that `planeSegmentCurveC(a,b)` is continuous with endpoints `a,b` for distinct complex `a,b`. `plane-segment-value` gives `planeLineOffsetC((a,b),(t,0))` at every real parameter `t`. `plane-side-interpolation` gives the convex combination of the endpoint determinants at that affine point, against any other oriented line. `plane-segment-left` concludes `pathInC(planeSegmentCurveC(a,b),planeLeftSideC(e))` when `a,b` are distinct and in the strict left half-plane of `e`. The corresponding right half-plane uses the reversed line. `plane-bend-side-values` gives equal determinants `w·det(u,v)` at the common displaced vertex `p+w(v-u)` against the incoming and outgoing lines. Use `w=ε·det(u,v)` with positive `ε` for a noncollinear left displacement. The collinear case uses the perpendicular offset along one of the directions.

`plane-segment-image-reversal` gives equality of the two straight-segment traces for distinct complex endpoints. The two affine coordinates reuse the real segment reversal equation. Curve-image extensionality then identifies the trace with the trace of the reversed traversal.

## Segment clearance

`plane-affine-displacement-bound` takes `X=((a,b),(a',b'))`, `Y=(t,r)`. If both endpoint distances are at most `r` and `t∈[0,1]`, the affine points with parameter `t` have sup distance at most `r`. The scalar differences interpolate in `[-r,r]`. `plane-side-variation` bounds the difference of two side values by `max(1,|dx|+|dy|)` times the sup distance. `plane-left-side-open` uses this bound to put a ball inside the strict half-plane around any one of its members.

`plane-perturbed-segment-avoids` takes `X=(new,old)`, `Y=(K,r)`. The segments have distinct complex endpoints, both endpoint displacements are strictly less than `r`, and `r≤dist(z,p)` for each `p` on the old segment and `z∈K`. It concludes `pathInC(newCurve,cpxComplement(K))`. `plane-segment-clearance` takes the old segment and a disjoint closed obstacle `K`. It derives a positive radius so that the same conclusion holds for every new segment with sufficiently close endpoints.

`plane-positive-side-clearance` takes an oriented line and a complex point. It gives a positive real radius whose ball lies on the strict left whenever the center is strictly left. Center points with nonpositive side value satisfy the conditional for any positive radius.

`plane-middle-segment-clearance` takes `X=(a,b)` and `Y=((u,v),K)`. All four vertices are complex, consecutive vertices of `u,a,b,v` are distinct, and the trace of `a→b` misses the closed set `K`. It gives a positive real `r`. For any distinct `p,q` in the radius-`r` balls at `a,b`, respectively, suppose both are strictly left of `a→b`, `p` is strictly left of `u→a` and `q` is strictly left of `b→v`. Then `p,q` are path joined in the plane complement of `K ∪ (trace(u,a) ∪ (trace(a,b) ∪ trace(b,v)))`. The joint path uses one affine segment. Each neighbor's other strict sign is needed only for a positive turn and follows from the radius choice.

`plane-finite-family-obstacle` takes `X=(M,U)` and `Y=(F,(D,L))`. The open set `U` contains `M`. The finite family `F` contains compact sets disjoint from `M`. The drawing obstacle `D` is a plane subset, and `D∩U ⊆ bigunion(F)∪L`. The theorem gives a closed `K` disjoint from `M` with `D⊆K∪L`. The witness is the plane complement of `U∩cpxComplement(bigunion(F))`. Also, `plane-disjoint-equal-radius-balls` gives a positive real radius with disjoint balls about any two distinct complex centers. This ensures distinct perturbed endpoints without a separate lower-bound computation on distances.

## Bend witnesses and neighboring segments

`plane-common-left-approach` takes two oriented lines and a common point `b` of side value zero, with one supplied point strictly left of both. It produces a point on both strict left sides in every positive ball about `b` by following the affine segment out of `b`. `plane-noncollinear-bend-left-near` produces the common point from the nonzero turn determinant. `plane-forward-bend-left-near` handles `c=A((a,b),t)` with `t>1`, where `A(e,t)=planeLineOffsetC(e,(t,0))`. The algebraic theorem `plane-forward-extension-side` scales side values by `t−1`.

`plane-collinear-parameter` takes distinct complex `a,b` and complex `c` with `planeSideValue((a,b),c)=0`. It gives a real `t` with `c=A((a,b),t)`. The unconditional `plane-affine-rebase` gives `A((b,A((a,b),t)),s)=A((a,b),1+toReal(s)(toReal(t)−1))`. The consumer `plane-simple-collinear-forward` also assumes `b≠c` and the intersection of the traces of `a→b` and `b→c` is contained in `{b}`. It proves that the parameter can be chosen strictly greater than one. A parameter in `[0,1]` would put `c` on both traces. If the parameter is negative, the scalar segment from `1` to that parameter reaches zero, putting `a` on both traces.

`plane-simple-collinear-left-side` has the same hypotheses as `plane-simple-collinear-forward`. It gives equality of the strict left half-planes of `a→b` and `b→c` by the positive scale `toReal(t)−1`. At each cut, this transfers the sign of a prescribed mark across its straight stub.

`plane-simple-bend-left-near` takes `X=(a,b)` and `Y=(c,r)`. The points are complex, `a≠b`, `b≠c`, and the two traces meet only at `b`. For real `r>0` it gives `z ∈ cpxBall(b,r)` strictly left of both `a→b` and `b→c`. It splits on the determinant and obtains the forward parameter from trace simplicity in the collinear branch.

`plane-after-bend-avoids-before` and `plane-before-bend-avoids-after` take `X=(new,((a,b),c))`. The displaced segment has distinct endpoints strictly left of its original travel line. The neighboring segment has distinct complex endpoints. If the turn determinant for `a,b,c` is positive, the displaced endpoints must also be on the left of the neighbor's oriented line. The conclusion is a path in the neighbor's complement. The proof uses the cyclic equality of triangle determinants, the zero values at the endpoints of a directed line and avoidance of a nonpositive segment by a strictly positive one.

## Indexed polygonal side pairing

`plane-polygonal-sides-joined` takes `X=(n,v)` and `Y=(U,D)`. Here `n` is a nonzero natural. Write `S_j` for the straight trace from `v[j]` to `v[j+1]` for `0≤j<n+2`. Each such edge has distinct complex endpoints, consecutive traces meet only at their shared vertex, and the two cut triples `(v[0],v[1],v[2])` and `(v[n],v[n+1],v[n+2])` are collinear. The plane subset `D` is the forbidden drawing. The open set `U` contains every middle trace `S_(i+1)` with `i∈n`. Each such trace is disjoint from the traces outside `{i,i+1,i+2}`, and `D∩U` lies in the union of all `S_j`.

The conclusion gives one positive real radius for the cuts at `v[1],v[n+1]`. Any prescribed pair of marks in their corresponding balls and strictly left of the oriented first and last middle segments are path joined in `cpxComplement(D)`. The same conclusion holds for any pair strictly left of the reversed first and last middle directions, meaning right of the original directions by `plane-side-reversal`. The original right result is built from the same left-bend construction on reversed local triples and transports their traces by `plane-segment-image-reversal`. The theorem applies when `n=1`, with both stubs and no internal bend. The later trimming and polygonal-redrawing construction supplies the indexed simple arc, isolation, straight stubs and matching contacts.

Index the extended vertex graph by `0,…,n+2` for `n≥1` middle segments. Write `S_j` for the trace from `v[j]` to `v[j+1]`. The middle segment with index `i∈n` is `S_(i+1)`, and its preceding and following traces are `S_i` and `S_(i+2)`. Use the image of the ordinal index set with `{i,i+1,i+2}` removed as the nonincident trace family. Its pieces are compact and disjoint from `S_(i+1)`. Use `plane-finite-family-obstacle` with `L=S_i ∪ (S_(i+1) ∪ S_(i+2))` to obtain a closed obstacle `K_i` disjoint from the middle trace and covering `D` together with `L`. Then apply `plane-middle-segment-clearance` and use complement antitonicity and path-joined monotonicity to place each join in the same `cpxComplement(D)`.

The indexed clearance conclusion is `∀i∈n. ∃r_i>0. ∀p,q`. If `p,q` are in the radius-`r_i` balls at `v[i+1],v[i+2]` and strictly left of the two lines meeting at their respective centers, then `pathJoinedC((p,q),cpxComplement(D))`. The local ball-disjointness proof supplies the distinctness premise. This conclusion takes the open isolation, coverage, distinct consecutive vertices and nonincident disjointness from the indexed polygonal arc. The finite side proof additionally uses adjacent trace simplicity and collinearity of the two cut triples.

The uniform-clearance theorems apply `finite-positive-lower-bound` to the finite image of the selected radii. Mark index `j∈[0,n]` uses the triple `v[j],v[j+1],v[j+2]`. At internal vertices the proof selects a common left point from `plane-simple-bend-left-near`. At indices `0,n` it uses the prescribed marks and transfers their signs across the straight stubs with `plane-simple-collinear-left-side`. The selected points form a graph consumed by `finite-path-component-chain`.

## Checked checkpoint

Fresh replay of `plane-polygonal-edge-and-turn` passed in `check-solution` and the separate C checker. The ordinary base was built with `build-axioms --fragment universes --universes 1`. All eleven fresh challenge dumps had the same 52 named axioms as that base. The runner also checked continuation and saved-result reuse. The [proof report](../../build/proof-dev/m96-edge-and-turn-verified/report.json) records the inputs, the [separate checker verdicts](../../build/proof-dev/m96-edge-and-turn-verified/independent-c-fresh.txt) record both challenge and certificate hashes, and the [obligation plan](m9-local-plan.json) records dependencies.

| Fresh theorem | Generated calls | Exported steps | Certificate bytes | Generation wall time |
|---|---:|---:|---:|---:|
| `square-boundary-next-left-mark` | 1,562,024 | 882,499 | 8,904,206 | 0.934 s |
| `square-boundary-prev-left-mark` | 1,547,666 | 873,647 | 8,813,830 | 0.937 s |
| `square-retained-turn` | 1,741,597 | 980,922 | 9,907,485 | 1.241 s |
| `plane-polygonal-sides-joined` | 2,781,149 | 1,567,054 | 15,859,100 | 1.947 s |
| `plane-polygonal-edge-and-turn` | 3,364,462 | 1,881,627 | 19,066,221 | 2.406 s |

These are standalone costs with overlapping preparation. The combined fresh result used 3,346,357 generated calls in named preparation, 18,095 in the target and 10 outside named builders. Continuation from the checked side and sector results generated 23,160 calls and exported 16,850 steps and 216,146 bytes. The continuation state is `plane-polygonal-edge-and-turn-theory.umd`. The original orientation cases exercised bends, stars, retained turns, and the theta graph. The [theta dart-orientation regression](../../tests/test-m96-orientation.py) remains active.

```sh
python3 tools/proof-dev.py topology plane-polygonal-edge-and-turn \
  --fragment universes --universes 1 --mode verify --profile
```

The finite path component and finite positive lower bound interfaces avoid a new induction. The square proof uses existing half embeddings and the scalar segment coverage and order laws. Preserving the half-open interval as a folded constant keeps the chosen parameter readable through the existential scope. Endpoint agreement supplies the second half value at an exact cut.

## Historical M9.6 exit

The retired polygonal theorem had the hypotheses recorded above.
Its historical reports retain the exact statement and checked proof costs.
