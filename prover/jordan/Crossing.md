# Polygon crossing obstruction

This is the next mathematical package after grid Jordan. Its target is
`polygon-crossing-obstruction`; a statement builder alone is not a proof.
The target has no proof callback yet. The reusable separator and crosscut
interfaces below are its initial consumers, not substitutes for that target.

## Exact statement and scope

The initial version concerns finite grid walks. This suffices for the eventual
rectilinear K3,3 obstruction; extending it directly to arbitrary continuous
crosscuts would import part of the later approximation problem prematurely.

A `gridCrosscutC(P,(w,G))` is a nontrivial vertex-simple walk on G whose trace
meets polygon w exactly at its two endpoints. `walkInteriorC(P)` deletes both
endpoints from the trace. In the crossing target:

- X=w; Y=(G,(((a,b),(c,d)),(P,Q))).
- w is a grid polygon on G.
- a<b<c<d are indices of w's stored cyclic vertex listing, including its last
  vertex: a in b, b in c, c in d, d in succ(length(w)).
- P,Q are proper grid crosscuts; P runs from w[a] to w[c], Q from w[b] to w[d].
- There is a point z outside w such that both open crosscut traces lie in
  component(z,complement(trace(w))). This is a common side of the ORIGINAL
  polygon, not an assumed side relation for an auxiliary separator.
- Conclusion: trace(P) and trace(Q) are not disjoint.

The strict ordering ensures four distinct vertices once polygon simplicity is
used. Allowing the last index includes attachments at the closing edge's start.
Cyclic relabeling can be treated by rotating the chosen start when constructing
the six boundary pieces for K3,3; no equality of arbitrary pairs is assumed.

## Representation at the geometric boundary

The [edge-set bridge](EdgeSets.md) lets the ordered walk construction feed a
geometric separator. `polygon-crosscut-edge-separator` now returns its finite
edge family, traversal witness, exact union trace and Jordan components.
Local incidence should use `edgeStarC` and `grid-edge-set-incidence`; retain
walk indices only to select the ordered original boundary arcs. The finite connected degree-two characterization and its traversal converse
are checked; see `grid-edge-cycle-traversal` and `polygon-edge-cycle`.

## Proof obligations

1. Build the auxiliary simple grid polygon J from P and the boundary subwalk
   from a to c through b. This uses slice, reverse and concatenation, and the
   exact endpoint-only intersection. Its trace is the union of those two traces.
   The explicit sliced concatenation and exact union trace are now proved by
   `polygon-crosscut-auxiliary`. Its witness keeps the underlying walk formula,
   so the stored slice/concat value laws can recover attachment correspondence;
   the side-transfer consumer still has to prove the needed incidence facts.
2. Establish the side-transfer theorem at the attachments. A small initial
   interior portion of Q at b lies on one side of J, whereas a final interior
   portion at d lies on the other side. This is where cyclic ordering and the
   common side of w enter. It needs local vertex sectors, boundary-side
   propagation and the external component, not just the abstract fact that J
   has two components. Do not encode this conclusion in the definition of
   alternating attachments.
3. Use the connected open trace of Q, rather than constructing a new trimmed
   parametrization. `grid-crosscut-interior-connected` is proved, as is
   `connected-union-separator-crossing`: in an open complement, a connected set
   containing separated points and avoiding the first half of a union must meet
   the second half. The interior already avoids trace(w). Once step 2 supplies
   its two separated points, this gives the required intersection with P.

The raw endpoints b,d cannot be used directly in step 3: b belongs to J's
boundary subarc. It is necessary to select interior points. Connectedness of the
endpoint-deleted trace now supplies the joining argument without path trimming.

## Reusable checked-proof interfaces

- `path-endpoints-joined`: a path joins its own endpoints in its ambient set.
- `path-avoids-obstacle`: a plane path with image disjoint from A is a path in
  complement(A). No closedness, polygon or finiteness hypothesis is needed.
- `path-separator-crossing`: if its endpoints are not path joined in
  complement(A), the path image meets A.
- `path-union-separator-crossing`: if A union B separates the endpoints and
  the path avoids A, it meets B. This consumes the output of steps 1–2.
- `grid-crosscut-arc`: a proper grid crosscut has an injective continuous
  parametrization with the exact endpoints and trace.
- `grid-crosscut-interior-disjoint`: its endpoint-deleted trace avoids w.

Statements are in `definitions/jordan/crosscuts.c`. General path proofs belong
in `prover/topology/separator-crossing.c`; finite crosscut proofs belong in
`prover/jordan/crosscuts.c`. Load declarations through `crosscuts.h`; avoid
including a large proof implementation in the central topology unit.

## K3,3 consumer

Represent a rectilinear embedding as a simple six-vertex cycle with three
pairwise disjoint proper crosscuts joining opposite vertices. Their interiors
are connected and disjoint from the cycle, so each belongs to one of its two
components. Two crosscuts lie on the same side; their endpoints alternate, so
the crossing theorem contradicts their disjointness. The reduction from an
arbitrary nine-walk embedding to this data must prove the cycle and crosscut
properties; it is not part of a metadata interpretation.

This contract follows the polygon/utility-graph route in
[Hales, section 3](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hales3.pdf).
The attachment and trimming obligations above make explicit details not supplied
by the component-count theorem alone.

## Construction and interior package (2026-11-15)

`slice-zero-trace`, `grid-cycle-cut`, and `two-arcs-grid-polygon` construct
simple cyclic walks without treating their repeated final vertex as injective.
`polygon-crosscut-auxiliary` specializes them to the original boundary subarc
and the reversed crosscut. The middle attachment index guarantees the necessary
nontrivial prefix. No side relation is assumed for the new polygon.

`arc-interior-connected` connects any two interior points using the image of
the closed interval between their parameters. Injectivity excludes both deleted
endpoints. `arc-interior-nonempty` uses the parameter midpoint.
`walk-arc-interior-equality` transports the endpoint-deleted trace once; the
connectedness and nonemptiness consumers reuse it. Finally `grid-crosscut-side`
puts the entire nonempty open crosscut trace in one ORIGINAL complementary
component. This is the side assignment used by the eventual K3,3 pigeonhole
argument, not the missing side-transfer theorem for the auxiliary polygon.

Report and final state: `build/proof-dev/k33-foundations-final/`. The construction
regression is:

```sh
python3 tests/test-jordan-crosscuts.py --package construction \
  --report build/proof-dev/k33-foundations-final
```

The alternating-crosscut challenge still
has no proof callback, and the test explicitly checks that it cannot be exported
as a proved theorem.

## Checked K3,3 reduction (2026-11-15)

The cycle-and-chords challenge is now `grid-k33-obstruction`:

- `X=w`, `Y=(G,(((a,b),((c,d),(e,f))),(P,(Q,R))))`.
- `w` is a grid polygon, with `a<b<c<d<e<f` in its vertex domain.
- The proper crosscuts `P,Q,R` join `a-d`, `b-e`, and `c-f`, respectively.
- Their traces are pairwise disjoint.
- Conclusion: false.

`three-crosscuts-share-side` is proved without any endpoint-order or
mutual-disjointness assumption. It chooses one original component per open
crosscut trace, applies `atMostTwoPathComponentsC` once to the three chosen
points, and transports the two resulting inclusions to a common component.

`grid-k33-crossing-reduction` is also proved. Its premise contains the embedding
conditions AND the three appropriate crossing implications. It derives the
required four-index orderings from the six-index chain, then contradicts trace
disjointness in each of the three same-side cases. These crossing implications
are explicit object-language hypotheses, not installed kernel assumptions.

The final builder obtains those three implications through the named
`polygon-crossing-obstruction` getter. Since that proof is missing, the builder
fails with its name in the diagnostic. No K3,3 certificate has been produced.
The arbitrary-nine-walk to cycle-and-chords conversion remains separate from
this normalized target; it has not been silently assumed as a theorem.

Both available results passed continuation, fresh, reuse, and independent checks:
`build/proof-dev/k33-assembly-verified/report.json`. The regression
`tests/test-jordan-crosscuts.py --package assembly --report
build/proof-dev/k33-assembly-verified` also checks that the unconditional target
cannot be exported while the crossing proof is absent.

## Checked local side comparison (2026-11-15)

`framed-grid-boundary-components` retains the actual two distinct components,
their common boundary labels, and the cover of every complementary component.
Its layout is `X=w`, `Y=(grid,(outer rectangle,inner rectangle))`. The closed
inner rectangle contains the trace and lies inside the open outer rectangle.
Distinctness follows from the checked existence of two distinct components:
if the common label pair collapsed, the cover would identify those components.

The six `grid-vertex-*-transfer` theorems use `X` for the local coordinate star
and `Y=(grid,(w,J))`. Each polygon omits the same two radial sides and separates
the sectors adjacent to one of the retained sides. For each of the six pairs
of sectors, the theorems equate the propositions saying that their component
labels agree in the two complements. They do **not** equate component sets in
different ambient complements. The omitted-side graph has two chains; its
links are kernel-proved equalities. An equality between chains would contradict
the supplied separation. Both straight configurations and all four turns have
independently checked proofs.

`grid-crosscut-opposite-component` uses `X=P`,
`Y=((w,G),(p,q))`. If the open crosscut lies in p's component of the polygon
complement and p,q are not joined there, q's entire component lies outside
`trace(w) union trace(P)`. The proof treats the endpoints explicitly through
the crosscut intersection equation; it does not just delete them silently.

`grid-polygon-restrict` retains a polygon under coordinate restriction whenever
all its vertices remain. `two-polygons-common-grid` applies it to the coordinate
grid of the union of two vertex images. This preserves both original vertex
lists and indices. It establishes a shared finite real mesh, not yet a padded
local neighborhood containing all the crosscut vertices.

The remaining geometric consumer has **not** been proved. It must establish
these local hypotheses for the explicit auxiliary polygon: retain its length
relation (the current `polygon-crosscut-auxiliary` interface discards the length
equation supplied by `two-arcs-grid-polygon`), match its two boundary edges at b,
show d is outside it, and select the needed interior points of Q. Only then can
the sector comparison and the opposite-component reference prove the separated
points required by `connected-union-separator-crossing`.

Reports: `build/proof-dev/k33-local-sides-verified/` (seven laws) and
`build/proof-dev/k33-transfer-foundations-final/` (three laws). Tests:

```sh
python3 tests/test-jordan-crosscuts.py --package local-sides \
  --report build/proof-dev/k33-local-sides-verified
python3 tests/test-jordan-crosscuts.py --package transfer \
  --report build/proof-dev/k33-transfer-foundations-final
```


## Checked attachment incidence (2026-11-15)

The new incidence package uses the structural bridge, without reconstructing
an auxiliary polygon's cyclic index correspondence at each use:

- `edge-star-monotone`, `edge-star-empty`, `edge-star-support` give inclusion,
  emptiness away from the geometric support, and the exact support/nonempty-star
  equivalence for arbitrary edge families.
- `grid-edge-degree-two-local` needs only inclusion of the two stars, rather
  than global inclusion of their families.
- `grid-edge-degree-two-away`: if A is contained in B union D, both A and B
  have degree two, and D avoids the incident grid vertex v, then their stars
  at v agree.
- `grid-crosscut-boundary-star`: a proper crosscut P has an empty star at any
  point of the original boundary other than P's two attachments.
- `polygon-crosscut-star-transfer`: for polygons w and J on G and a proper
  crosscut P of w, if J's edges are contained in the union of w's and P's
  edges, then their stars agree at each common grid boundary vertex away
  from P's attachments.

The last law has explicit edge containment and common-vertex premises. It is
**not yet their proof for the constructed auxiliary polygon**, and it says
nothing by itself about which global complementary component contains Q.
It replaces the planned repeated recovery of J's incoming/outgoing indices
with local geometric edge-set comparison once those premises are established.
Remaining work is to establish them for the chosen boundary subarc, then use
local sectors and the opposite-component reference to separate Q's interior
points. `polygon-crossing-obstruction` and `grid-k33-obstruction` are still
unproved; no assumption or certificate has been substituted for these gaps.

All seven laws passed continuation, fresh and reuse with independent checking
in `build/proof-dev/attachment-incidence-verified/report.json`. Their incremental
certificates total 23,761 exported steps / 34,606 generated calls / 293,775 bytes.
The final star-transfer application uses 1,619 exported / 2,232 generated calls
with the preceding laws prepared. Fresh costs include the older library.

## Checked auxiliary containment

`polygon-crosscut-auxiliary-contained` strengthens the actual auxiliary
construction with
`polygonEdgeSetC(J) ⊆ polygonEdgeSetC(w) ∪ walkEdgeSetC(P)`.
It keeps the explicit sliced-concatenation witness and its exact trace equation.
This containment is now derived, not required as an extra premise of the
construction. The older auxiliary theorem and its statement remain available.

The proof reuses the boundary subarc's trace inclusion, then applies
`polygon-crosscut-edge-containment`. That theorem uses
`grid-edge-support-reflection`: for elementary edge families on the same grid,
containment of their geometric unions implies containment of the families.
Pick an interior point of each edge. Any target edge containing that point
must be the same unoriented edge, by `grid-edge-interior-disjoint`.
This avoids reconstructing auxiliary walk indices. Requiring the same grid is
essential; arbitrary segments may subdivide one another.

Seven new laws passed continuation, fresh construction, saved-result reuse and
independent checking in `build/proof-dev/auxiliary-containment-verified/report.json`.
Their chained incremental cost is 47,809 exported / 66,668 generated steps /
601,966 bytes. This includes missing preparation from the prior state.
The final strengthened construction uses 15,831 / 21,677 / 198,916 with the
preceding laws loaded. The original construction also passed its fresh regression.

The common-vertex hypotheses and the attachment-to-component argument remain
unproved. Consequently neither the crossing theorem nor unconditional K3,3
has a certificate. See [the formal reference map](Research.md#inspecting-the-formal-k33-argument).
