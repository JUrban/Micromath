# Jordan challenge statements

These modules build definitions only. They neither import prover code nor add
axioms. The public interface remains in `definitions/jordan.h`; the small
`definitions/jordan.c` registry presents the descriptors in `catalogue.h` order.

Statement builders are grouped by topic: metric, rectangles, segments, curves,
components, compactness, sequences, grids, walks, walk indices, polygons, and
polygon witnesses, boundary incidence, and vertex-side transport. `concepts.c` defines the main Jordan concepts and challenge.
Private helper-dependent builders stay in the same compilation unit.

## Add or change a statement

1. Put its static builder in the appropriate `.c` module, using `internal.h`.
2. Register its descriptor there with
   `JORDAN_LAW("challenge-name", "description", builder)`.
   Use `JORDAN_BINDER_LAW(name, description, arity, binder_mask, builder)`
   when the challenge needs other arity or binder metadata.
3. Add `JORDAN_CHALLENGE(builder)` to `catalogue.h` in the desired listing order.
4. Implement the proof separately in `prover/`, then verify it with the proof runner.

Builders remain static; only immutable descriptors are exposed to the registry.
No central builder prototype is needed. Make discovers new `.c` modules in this
directory automatically. Changing a statement recompiles its module; changing
catalogue order recompiles only the registry. Changing the shared internal
header can recompile all modules. The registry copies descriptors once into a
fixed contiguous array for the existing public API, without constructing any
terms or allocating memory.

```sh
make -j2 definitions/build-jordan-challenge prover/prove-topology
make check-jordan-modules check-jordan-definitions
python3 tools/proof-search.py --show grid-polygon-complement-disconnected --kind theorem
```

The module test checks registration coverage and isolated rebuild behavior;
the definition tests check construction, reuse, and input/output behavior.
The initial split also compared all 663 challenge dumps byte-for-byte against
the original catalogue. Challenge order, statements, and proof certificates
were unchanged.


The cycle representation bridge has two statement modules: `edge-sets.c`
contains walk images and support equalities; `edge-traversal.c` defines finite
connected degree-two edge families independently of walks, and states the
traversal reconstruction. See [the contracts](../../prover/jordan/EdgeSets.md).

`uniform-grid.c` defines affine uniform coordinates, their finite axis images,
an Archimedean choice of axis length, and padded axis frames. Its twelve
challenges are the consumer interface for arc milestone 2.7; see
[the argument layouts](../../prover/jordan/Interfaces.md#finite-uniform-grids).

`sample-blocks.c` constructs four-corner cell boundaries and full three-by-three
blocks of their elementary edge families. Filled rectangles remain separate
from edge supports. The uniform-window challenges state the coordinate
coverage and two-mesh estimates; the uniform-grid/plane adapter is still pending.

`subarcs.c` defines oriented affine restrictions and seam-crossing restrictions
of closed curves. Its challenges cover endpoints, exact images, endpoint-deleted
images, injectivity, and the exceptional (0,1) parameter collision of a simple
closed curve. See [the contracts](../../prover/jordan/Interfaces.md#subarcs-211).

`complementary-arcs.c` defines `arcDecompositionC` and states the actual
complementary-boundary-arc existence result, together with its closed-cover,
connected-subarc and parameter-decomposition lemmas. See
[the contracts](../../prover/jordan/Interfaces.md#complementary-boundary-arcs-212).

`first-contact.c` defines the unit contact-parameter set, its selected minimum
and the incoming subarc. Its original four challenges prove compactness, nonemptiness,
positive first contact and the restriction's exact contact/avoidance properties.
See [the contracts](../../prover/jordan/Interfaces.md#first-contact-restriction-213).

`embeddings.c` defines labelled K3,3 embeddings using two three-element vertex
lists and a function on `3 × 3`. Continuous arcs, rectilinear walks and simple
common-grid walks share the same endpoint/intersection contract. The grid
consumer, realization, and continuous-obstruction statements are checked.
See [step 3](../../prover/jordan/EmbeddingMilestones.md).

`collars.c` packages the six compact vertex obstacles and the common-radius
closed-square collars. Its three laws cover remote half-arcs, compact avoidance,
and actual collar existence. The half-interval cutoff is the library midpoint;
the collar radius is a constructed witness, not an input assumption.

`trimming.c` defines a two-collar arc interface and its canonical last/first
contact parameters, as well as positive open-square neighborhoods. The generic
trimming law returns exact singleton contacts, strict parameter bounds, and the
subarc's endpoint, image, compactness and connectedness facts. The additional
first-contact boundary law is in `first-contact.c`.

`embedding-trimming.c` applies this interface to all nine labelled edges.
`k33TrimmedFamilyC(X,(F,r))` is a function graph on `3 × 3`.
`k33TrimmedMiddlesC(X,(F,r))` packages its evaluations, all local trimming facts,
avoidance of the four nonincident collars per edge, and the eighteen pairwise
inequalities between contacts at a common vertex. Its existence theorem needs
only the original continuous embedding.


`square-boundary.c` defines clamped four-side rectangle loops, their square
specialization, square boundaries, and their unique half-open parameter
selector. Its nine challenges include coverage and simplicity, the reusable
seam-removal lemma, constant sup radius, and three exact rational port values.
See [the interface](../../prover/jordan/Interfaces.md#square-boundary-coordinates-34).


`annulus.c` defines coordinate homotheties, pointwise scaled curves, and the
clamped connectors from an inner square of radius r/2 to an outer square of
radius r. The radius and boundary parameter use existing affine segment graphs.
Its nineteen laws cover reusable metric homogeneity and curve continuity, the
exact radial formula, endpoints, simplicity, strict interior bounds, and full
trace disjointness for ordered endpoint pairs. See
[the interface](../../prover/jordan/Interfaces.md#square-annulus-connectors-35).


`fan.c` adds inverse square coordinates, radial prefix curves, and the local
three-arm fan contracts. A fan takes `(center,radius)` and three distinct
boundary contacts and returns `(innerAngle,outerAngle)` records in the original
contact order. Each record retains its straight prefix and annulus connector;
full traces stay inside the square, touch its boundary only at the assigned
contact, and meet each other only at the center. The fixed port triple and its
frame theorem are in `square-boundary.c`; generic curve-image extensionality is
stated in `curves.c`. See [the interface](../../prover/jordan/Interfaces.md#square-three-arm-fan-36).

`network.c` assembles six local fans with the retained original middles. It
defines the simultaneous fan assignment, a middle-set function on `3 × 3`,
and the full straight-ended network contract. `network.h` shares the finite
term layout with the prover; constructing these terms asserts no properties.
The individual builders construct only the parts they use, avoiding unused
anonymous definitions in challenge dumps. The two existence challenges retain
one `(radius, fanTuple6)` witness with the original incidence labels. See
[the consumer interface](../../prover/jordan/Interfaces.md#straight-ended-network-37).

`corridors.c` defines metric tubes, compact disjoint pairs, and the simultaneous
tube-separation predicate. Its generic finite-family theorem includes the empty
family. `network.c` specializes the interface to `k33CorridorsC` and its indexed
`k33CorridorFamilyC`; one paired witness keeps the network data from 3.7 and the
new common tube radius. See [the interface](../../prover/jordan/Interfaces.md#disjoint-open-corridors-38).

`rectilinear-joining.c` states two general topology interfaces: two points of a
connected subset of an open set can be rectilinearly joined there, and attaching
two outward spokes gives a walk whose trace lies in their union with the open
set. They support the existing `k33-rectilinear-realization` challenge without
changing its statement or introducing new named operations.

`grids.c` also states `walk-family-simple-grid-refinement`: a finite collection
of valid walks has simple refinements on its common coordinate grid, preserving
endpoints and trace containment. This supports `k33-grid-realization` without
changing that original challenge or adding new named operations.

`arc-surgery.c` defines explicit nested first-contact trimming and its exact
endpoint-contact predicate. Its laws cover endpoint-target trimming, arbitrary
closed targets with original parameter witnesses, and joining two meeting arcs
inside their union. `accessibility.c` additionally exposes the containment
already available in boundary following; the previous statement is preserved.
See [the 4.1 interfaces](../../prover/jordan/Interfaces.md#closed-target-arc-surgery-41).

`star-surgery.c` defines `threeArcArmsC` on `(H0,(H1,H2))`, with a common
start and avoidance of each other's leaves. Its recentering and protected-arm
challenges preserve the labels and containment. `arc-surgery.c` also states the
explicit interior split with exact singleton intersection and opposite-leaf
avoidance. See [4.2 contracts](../../prover/jordan/Interfaces.md#protected-arm-surgery-42).


`six-stars.c` defines the six overlapping three-arm input connections and the
`six-stars-k33-embedding` challenge. It uses the existing labelled embedding
contract; the proof extracts each star and constructs its vertex lists and
nine-arc family. `three-arc-star-arms` in `star-surgery.c` exposes the
other-leaf exclusions needed when transporting cross-side contact bounds.
See [the 4.4 interface](../../prover/jordan/Interfaces.md#six-stars-and-a-labelled-embedding-44).

`boundary-windows.c` supplies arbitrary-point closed-curve cuts and the explicit
three-subarc access-window construction. `boundary-windows.h` exposes the
window constructor and its consumer predicate; these are definition-only and
add no assumptions. See the [4.5 contract](../../prover/jordan/Interfaces.md#boundary-cuts-and-access-windows-45).

`access-family.c` packages three complementary points and the simultaneous
3-by-3 family of access arcs. Its records retain endpoint labels, boundary
window contacts, outside prefixes and all row/column intersection restrictions.
See the [4.6 consumer layout](../../prover/jordan/Interfaces.md#nine-access-arcs-and-intersections-46).

`terminal-tails.c` defines last-contact parameters and their **original-parameter**
terminal restrictions, the exact singleton-contact record, and the nine-tail
consumer record for 4.7. See the [layout](../../prover/jordan/Interfaces.md#private-terminal-tails-47).

`access-splitting.c` states the original-parameter outside-point and private
split challenges, and the access-family-to-`sixArcStarsC` consumer. The existing
six-star predicate is reused without modification. See the
[4.8 layout](../../prover/jordan/Interfaces.md#private-junctions-and-six-stars-48).

`separation.c` states the continuous simple-closed-curve separation consumers.
The upper-bound challenge uses the existing `atMostTwoPathComponentsC` predicate
with no extra assumptions; see the [4.9 interface](../../prover/jordan/Interfaces.md#continuous-curve-upper-bound-49).


`coordinate-extrema.c` adds real-valued signed coordinate graphs, the general
continuity domination and compact-minimum challenges, and the attained extrema
record `coordinateExtremaC(Q, ((p0,p1),(p2,p3)))`. All four points belong to Q;
their real/imaginary coordinates give the respective lower/upper bounds.
The general continuous-curve result and simple-closed specialization are checked
in milestone 4.10. No separation assumption enters their statements.


`coordinate-span.c` adds half-plane openness, coordinate IVT for connected sets,
nonflatness of complementary arc decompositions, and `closed-curve-positive-span`.
The final challenge takes the 4.10 extrema record as its second argument and
proves both coordinate inequalities strictly. It does not add a separation or
interior premise. All nine challenges are checked in milestone 4.11.


`outer-crosscut.c` defines `outerCrosscutC((Q,E),J)`, where E is the attained
coordinate record and J is an arc from the top to the bottom level, meeting Q
exactly at its endpoints. Its trace is on those two levels or strictly right
of xmax. The general closed-set and simple-closed-curve existence challenges
are checked in 4.12; the latter needs only the simple-closed premise and returns
the paired witness (E,J).
