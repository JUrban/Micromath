# Interfaces for finite paths and polygon parity

## Vertex-list walks and prefixes

The active representation is a nonempty list of vertices. `walkLength(w)` is
`bigunion(listLength(w))`; a zero-edge walk has one vertex. Walks themselves
are the functions used for indexing: use `graphApply(w,i)`, never `p1(w)`.
Endpoint pairs and generic finite-sequence `(count,function)` records remain
pairs; do not replace their projections when adapting a walk consumer.

`topology_walk_structure(w)` exposes the proved natural-count/function/domain/
range/edge interface of a valid walk. Apply it with `fol_rewrite`, since the
unary symbol may have been constructed before its unary law was registered.
The theorem does not assert that an arbitrary object equals a pair or a list.

Count laws are proved from the list interface, not record projections:

- `topology_edge_walk_count(a,b)` / `edge-walk-length`: exact count one,
  without alignment or validity assumptions; a shared binary recipe.
- `topology_walk_append_count(w,a,valid)`: guarded count of the appended walk
  is `natSucc(walkLength(w))`.
- `topology_walk_count_natural(w)`: unconditional naturalness of the count.
- `topology_walk_vertex_list(w,valid)`: use the ordinary list/function library
  to reason about indexing and graph properties of the walk.

A prefix with n edges is `sliceWalk(w,(0,n))`, constructed in C by
`topology_walk_prefix(n,w)`. No separate prefix definition or count field is
needed. Reuse these interfaces from `prefix-arcs.inc`:

- `topology_prefix_trace_open(n,w)`: exact trace equals the singleton initial
  vertex union the indexed union of the first `toNat(n)` edge traces. It is a
  shared binary proof recipe and needs no validity assumption on w.
- `topology_prefix_start(n,w)`: exact start equals `graphApply(w,0)`.
- `topology_prefix_end(n,w,natural)`: guarded end equals `graphApply(w,n)`.
- `prefix-trace-zero`, `prefix-trace-successor`, `prefix-trace-monotone`, and
  `walk-trace-congruence` supply algebraic trace laws without opening function
  graphs. `slice-walk-trace-formula` is the general interval version.

The simple-grid prefix, slice-containment and arc proofs, including the
grid-polygon closed-curve construction, have been rechecked on this
representation; see Current.md for reports. For containment, introduce
membership directly into the trace formula's indexed union instead of building
a second validity/value/edge-in-trace argument for the prefix.

## Marked-edge crosscuts

Definitions: `definitions/jordan/marked-cuts.c`; proofs: `marked-cuts.inc`
and `marked-replacement.inc`, sharing the ear/pruning/cycle adapters through
`two-connected.c`.

**`grid-marked-edge-crosscut`** uses X=(C,P), Y=(G,(e,f)). Assume:

- C is a grid polygon and P a simple grid walk on G;
- both endpoints of P are vertices of C;
- e and f are distinct members of polygonEdgeSetC(C);
- walkEdgeSetC(P) is disjoint from {e,f};
- those endpoints are not gridFamilyJoinedC in
  `(polygonEdgeSetC(C) minus {e,f}, G)`.

The witness is `(Q,((A,B),(R,S)))`, with A,B **edge sets**, not walks:

- Q is a proper crosscut of C; its edges are a subset of P's edges, and
  its endpoints still are not joined in the retained boundary;
- R,S are grid polygons; A,B,edges(Q) are finite and pairwise disjoint;
- `edges(C) = A union B`, `edges(R) = A union edges(Q)`,
  `edges(S) = B union edges(Q)`;
- either R omits e and S omits f, or R omits f and S omits e.

These are the hypotheses needed by `three-cycle-joining` and the strict
outside-family decrease in milestone 2.6. Exact geometric support follows
from `polygon-edge-set-support`. The cut's geometric contact is an equality
with its two endpoint set, not merely absence of internal listed vertices.
No assumption says the marked edges have disjoint endpoints. No two-edge
lower bound is imposed on any selected arm.

`gridFamilyJoinedC((a,b),(E,G))` means a vertex-simple grid walk from a to b
whose elementary edge traces belong to E. It includes zero walks: a complex
point is joined to itself even when E is empty. Reflexivity, transitivity,
symmetry, and joining along an elementary edge have named theorems. This is a
component interface that does not need enumeration or a list of component
labels. Unlike gridFamilyVertexC, joining itself does not discard isolated
vertices. In the final theorem the endpoints are vertices of the original
boundary, not necessarily of the retained edge support.

`gridComponentBridgeC(W,(E,(F,(G,H))))` means W is simple, its grid edges
belong to E, its endpoints are F-vertices, and they are not joined using H.
`grid-component-shortest-bridge` minimizes length among these candidates and
eliminates internal vertices on bigunion(F). `grid-component-crosscut` adds
that F is elementary and `intersect(E,F) subset H`, then constructs a bridge
whose trace meets bigunion(F) exactly at its distinct endpoints, with its
edge set contained in E and disjoint from F. This is reusable beyond cycles.
The bridge need not preserve the original endpoints; it preserves separation.

`simple-walk-split`: X=(W,k), Y=edge predicate (binder argument). For simple W,
`0 in k`, `k in length(W)`, and walkEdges(W,Y), the slices `(0,k)` and
`(k,length(W)-k)` are simple, inherit Y, have the prescribed endpoints and
junction, and each is strictly shorter. `walk-boundary-vertices` converts
absence of internal contact indices to the all-contact endpoint statement.
`grid-walk-family-edges` converts grid-edge validity and edge-set inclusion
into the local edge predicate used by joining, without expanding the walk.

## Surrounding cycles

Definitions: `definitions/jordan/surrounding.c`; proof: `surrounding.inc`,
sharing the ear/pruning adapters in `two-connected.c`. General component
reasoning lives in `prover/topology/trapped.c`; strict cardinality in
`prover/sets/finite-order.inc`.

- **`grid-two-connected-surrounding`**: X=E, Y=G. From gridTwoConnectedC(E,G),
  constructs w with gridPolygonC(w,G), polygonEdgeSetC(w) subset E, and
  every point trapped by bigunion(E) trapped by polygonTraceC(w). This is the
  original universally quantified conclusion, not a selected-point version.
- `gridSurroundingCandidateC(H,(E,G))`: H subset E, H two-connected on G,
  and trappedPointsC(bigunion(E)) subset trappedPointsC(bigunion(H)).
  The proof applies `minimum-value` to this predicate and cardinality;
  no set of all candidate polygons is needed.
- `grid-two-connected-cycle-reduction`: X=E, Y=G. A two-connected E either
  equals a polygon's edge family, or contains a polygon w and a point p
  in both bigunion(E) and trappedPointsC(polygonTraceC(w)). The latter
  witness makes interior pruning proper via its support-disjointness law.
- `grid-theta-trapped-cycle`: X=(A,(B,C)), Y=G. A runs u to v, B and C run
  v to u; all are nonempty simple grid walks, with pairwise trace
  intersections contained in {u,v}. Produces (w,p): w is a grid polygon,
  its edges lie in the union of arm edges, and p lies in the union of arm
  traces and is trapped by w. One-edge arms are permitted. The exterior
  point and interior marks are constructed, not premises.
- `simple-grid-walk-geometry`: X=walk, Y=G. A nonempty simple grid walk has
  compact trace and nonempty endpoint-deleted interior.
- `compact-separated-trapped`: X=compact obstacle K, Y=(z,p). If z and p
  are outside K, z's complementary component is unbounded, and p is not
  in that component, then p is trapped by K. Uses uniqueness of the
  compact obstacle's unbounded complementary component.
- `finite-proper-subset-cardinality` (cardinal library): finite(Y), X subset Y,
  and X != Y imply card(X) in card(Y). No universe assumption. Remove a
  missing point of Y, then use finite cardinal monotonicity and ordinal
  comparison. This supplies the strict decrease for `minimum-value`.

## Interior-edge pruning

Definitions: `definitions/jordan/pruning.c` and `trappedPointsC` in
`definitions/plane-topology.c`. Proofs: `pruning.inc` (sharing the finite-walk
adapters in `two-connected.c` and `ears.inc`) and `prover/topology/trapped.c`.

`trappedPointsC(S)` consists of p in cpxComplement(S) for which
pathComponentC(p,cpxComplement(S)) is bounded. This is exactly the trapped-point
predicate already used by `grid-two-connected-surrounding`, packaged as a set.
It does not include points on S.

`gridInteriorPruneC(E,(w,G))` selects those e in E whose **open** edge interior
is not a subset of trappedPointsC(polygonTraceC(w)). Its definition uses the
selected endpoints of e. The checked `grid-prune-edge` law removes any dependence
on that orientation: for a member e of an elementary family and a polygon w,
retention is equivalent to disjoint(e,trappedPointsC(polygonTraceC(w))).

- **`grid-interior-pruning`**: X=(E,w), Y=G. Assume gridTwoConnectedC(E,G),
  gridPolygonC(w,G), and polygonEdgeSetC(w) subset E. With N the pruned family,
  returns N subset E, polygonEdgeSetC(w) subset N, gridTwoConnectedC(N,G), and
  trappedPointsC(bigunion(E)) subset trappedPointsC(bigunion(N)). There is no
  extra side, first-contact, or rerouting premise.
- `grid-prune-geometry`: same layout, only elementary-family (not
  two-connectivity) required of E. Returns the two edge inclusions,
  bigunion(E) subset union2(bigunion(N),trappedPointsC(polygonTraceC(w))), and
  disjoint(bigunion(N),trappedPointsC(polygonTraceC(w))).
- `grid-prune-edge`: X=(E,w), Y=(G,e). Under elementary-family, polygon and
  e in E assumptions, returns the retention/disjointness equivalence and
  the fact that a removed e is contained in polygonTraceC(w) union its trapped
  region. Boundary endpoints of removed edges are permitted.
- `grid-prune-access`: X=(E,w), Y=(G,(a,c)). Under the main pruning hypotheses,
  a retained vertex a different from c reaches some cycle vertex q different
  from c, using retained edges and avoiding c. a on the boundary is handled by
  a zero walk. The proof otherwise constructs a first-contact prefix.
- `grid-walk-first-contact-exterior`: X=path, Y=(polygon,G). A simple nonzero
  grid path starting off the polygon and its trapped region, meeting the
  polygon exactly at its final endpoint, has its entire trace disjoint from
  the trapped region. The contact point need not be supplied separately.
- `grid-polygon-two-connected`: X=w, Y=G. A grid polygon gives a two-connected
  geometric edge family, including the three-distinct-vertices requirement.
- `grid-avoiding-joined-symmetric`: X=(a,b), Y=(E,(G,c)). Reverse an avoiding
  path. c is arbitrary; only visits to c as a vertex are forbidden.
- `grid-edge-core`: X=directed edge, Y=G. The open edge interior is nonempty,
  connected, dense in the closed trace, and contained in that trace.
- `grid-edge-barrier-sides`: X=(edge,polygon), Y=G. If the open interior is
  trapped, the closed trace lies in the polygon union its trapped region;
  otherwise the closed trace is disjoint from that region.

The general topology interfaces are independent of the grid:

- `path-component-monotone`: X=(A,B), Y=p; inclusion A subset B implies
  inclusion of p's path components.
- `dense-connected-trapped`: X=(K,I), Y=(S,p). Assume complement(S) open,
  I nonempty connected and contained in that complement, K subset closure(I),
  p in K and p outside S. Then p is trapped by S iff I subset trappedPointsC(S).
- `dense-core-sides`: X=(K,I), Y=S; replace the two p-premises by
  K subset complexes. Returns both whole-trace side implications used above.
- `trapped-pruning`: X=(A,B), Y=C. C subset B subset A and
  A subset union2(B,trappedPointsC(C)) imply trappedPointsC(A) subset
  trappedPointsC(B). No openness, compactness, or polygon premise is required.

The two-connectivity proof uses two incoming first-contact paths and one cycle
path, followed by reversal/splicing. It allows equal requested endpoints,
equal contact points, and a forbidden vertex on or off the cycle. The generic
trapping proof compares complementary components, avoiding an unnecessary
far-point/path construction.

## Ear extraction and first contact

Definitions: `definitions/jordan/ears.c`; proofs: `ears.inc`, sharing the
witness and scope adapters in `two-connected.c`. All four laws are checked.

- `walk-first-hit-index`: X=w, Y=S. A valid walk ending in S has a first
  index k in succ(length(w)) with w[k] in S, and w[j] outside S for every j<k.
  The terminal index is allowed; if the start is in S, k=0 is allowed.
  Membership minimum is applied directly to the bounded contact predicate,
  without constructing a separate event graph.
- `grid-edge-external-contact`: X=(p,q), Y=(H,grid). An elementary edge whose
  trace is not a member of H meets bigunion(H) only at p or q, provided H is an
  elementary family on the same grid. It returns a subset, not an equality:
  neither endpoint is assumed to belong to H.
- `grid-walk-first-contact`: X=w, Y=(H,(E,(grid,c))). Given a simple walk with
  gridAvoidingEdgeC edges in (E,(grid,c)), H an elementary family, the start
  outside bigunion(H), and the end inside, it returns a nonempty simple prefix.
  The prefix starts at the original start, ends in bigunion(H) away from c,
  retains the avoiding-edge predicate, has no edge in H, and its trace
  intersection with bigunion(H) is exactly its endpoint singleton.
- `grid-two-connected-ear`: X=(E,H), Y=grid. Assume E and H are two-connected,
  H is a proper subfamily of E. Returns a walk w with distinct endpoints,
  nonzero length and vertex simplicity. Its edges are elementary, belong to E,
  and do not belong to H. Its trace intersection with bigunion(H) is exactly
  upair(start(w),end(w)). Also returns walkEdgeSet(w) subset E and disjointness
  of walkEdgeSet(w) from H, so consumers need not unpack the edge predicate.

The last theorem allows a one-edge ear. It does not require the supplied
families to have polygon traversals. The witness is selected by the proof;
there is no extra ear/first-contact assumption in its statement.

## Cycle cuts and vertex avoidance

Definitions: `definitions/jordan/cycle-cuts.c`; proofs: `cycle-cuts.inc`, sharing
K3,3's bounded-slice/contact machinery. All five are checked named theorems.

- `grid-polygon-cut-arms`: X=w, Y=(grid,(i,j)), with i<j<=length(w).
  The forward arm is slice(w,i,j-i); the return arm is the suffix at j,
  the polygon's closing edge, then the prefix at i. Both are nonempty simple
  grid walks, oriented w[i]→w[j] and back. Their trace intersection is exactly
  the two endpoints, their trace union is polygonTrace(w), and their edge-set
  union is polygonEdgeSet(w). i=0 and j=length(w) are permitted.
- `grid-polygon-cut-vertices`: X=w, Y=(grid,(a,b)). Distinct incident vertices
  of the polygon yield a paired existential witness of two arms with all the
  same properties, oriented a→b and b→a. The consumer need not choose indices.
- `grid-walk-avoiding`: X=w, Y=(family,(grid,c)). A simple grid walk whose
  edges lie in family and whose trace excludes c yields gridAvoidingJoined
  of its endpoints in Y. Zero walks are permitted.
- `grid-polygon-avoiding-indices`: X=w, Y=(grid,((i,j),c)). Both indices are
  in ordSucc(length(w)); their values differ from c. The result joins those
  values in polygonEdgeSet(w) avoiding c. No index ordering is required.
- `grid-polygon-avoiding-vertex`: X=w, Y=(grid,((a,b),c)). Both a,b are incident
  vertices and differ from c. They are joined within the polygon avoiding c.
  a=b is allowed, and c need not belong to the polygon or even to the grid.

These cut at vertices; the marked-edge crosscut selection in milestone 2.5
still needs its own construction. No arbitrary-object pair eta is assumed.

## Canonical edge labels

`gridPointComponentsC(p,(G,S))` is the image of the canonical cells selected by
closed-rectangle containment of p, under `c -> pathComponentC(cellPointC(c),S)`.
`edgeMidpointC(e)` is the arithmetic coordinate midpoint, and
`gridEdgeComponentsC(e,(G,S))` evaluates that point label at the midpoint.
These definitions are in `definitions/jordan/edge-labels.c`; the proofs are in
`prover/jordan/edge-labels.c`.

- `vertical-edge-point-components` / `horizontal-edge-point-components` use
  X=(normal triple,(tangent span,interior coordinate)), Y=(grid,ambient).
  They turn the existing two-cell classifications into equality with an upair
  of cell components. The ambient set is arbitrary.
- `vertical-edge-components` / `horizontal-edge-components` remove the interior
  coordinate: X=(normal triple,tangent span), Y=(grid,ambient). They use the
  arithmetic midpoint and the previous laws, without redoing set extensionality.
- `grid-edge-components-reverse` ignores orientation. `grid-edge-components-same`
  uses X=(edge1,edge2), Y=(grid,ambient), and needs only sameEdgeC(edge1,edge2).
  Its proof repacks endpoint projections explicitly; it assumes no pair eta.
- `grid-vertex-labels` uses the usual X=(horizontal triple,vertical triple),
  Y=(grid,ambient), with just the four consecutive-coordinate premises. It
  returns ((S-label,E-label),(N-label,W-label)) as a balanced conjunction of
  equalities. Each label uses sector components in the cyclic order SW,SE,NE,NW,
  matching the six existing vertex transition laws.
- `grid-vertex-points-distinct` uses the same X and Y=grid. Its ten conjuncts
  enumerate i<j for the points S,E,N,W,center, accumulated left to right.
  Coordinate comparisons are shared; complex injectivity supplies separation.
- `edge-endpoint-separator` uses X=(edge1,edge2), Y=point. Membership in the first
  endpoint set and nonmembership in the second imply not(sameEdgeC(edge1,edge2)).
- `grid-vertex-label-transport` uses X=coordinate star,
  Y=(grid,(walk,(incoming index,outgoing index))). Its premises are the four
  adjacency facts, polygon validity, both indices in ordSucc(length), and the
  two incident endpoints equal to the star center. It concludes equality of the
  canonical incoming/outgoing labels in the polygon complement. Direction facts
  are prepared once per edge/direction and reused across the sixteen cases.
- `framed-grid-common-boundary-pair` uses X=walk, Y=(grid,outer rectangle).
  Finite real coordinate sets contain the rectangle endpoints, and the polygon
  trace lies strictly inside the rectangle. It returns one paired witness (U,V)
  with every edge label equal to upair(U,V), for all indices in ordSucc(length).
  The closing edge is included; U and V need not be distinct.

Contract A is independently checked in fresh, continuation, and reuse modes:
`build/proof-dev/grid-contract-a-final/report.json`. Contract B is now supplied by
`framed-grid-boundary-reachability` below; Contract C now combines the two.

This is a source map for proof development, not a second theorem catalog.
Use `definitions/build-jordan-challenge --list` and definition-only dumps for
complete statements. The source links below identify the relevant proof layer.
The established facts are kernel proofs; entries marked pending are obligations,
not available theorems. No geometric inference is added to the checker.

## Finite-to-topological interfaces

Fix a polygon w on grid G and write S for its trace complement,
p(c) for `gridCellPointC(c)`, and K(c) for `pathComponentC(p(c),S)`.
The table summarizes mathematical hypotheses; follow the statement links for
the exact paired argument layouts. The complete remaining argument is in
[GridArgument.md](GridArgument.md), with proof status in [Plan.md](Plan.md).

| Transition | Existing theorem and required input | Output / remaining work |
|---|---|---|
| A cell represents one component | `grid-cell-point-member`: c is a grid cell. `grid-cell-polygon-component`: additionally w is a grid polygon and p lies in the open cell. [Statements](../../definitions/jordan/polygons.c) | The open cell lies in the component of p. Apply at p(c); the selector is not a prescribed midpoint. |
| Cross an omitted side | `horizontal-cell-points-joined`, `vertical-cell-points-joined`: consecutive coordinate triples in the normal direction, a consecutive span along the side, polygon validity, and omission of the shared side. [Statements](../../definitions/jordan/segments.c) | The two cell points are path joined in S. The names describe the side orientation. `adjacent-cell-points-joined` packages the same input using `cellAdjacentC`. |
| Join a boundary point to a cell | `grid-cell-boundary-joined`: valid cell and polygon, p in the closed cell **and in S**. `grid-cells-common-boundary-equal` requires p in both closed cells and in S. [Statements](../../definitions/jordan/grids.c) | Join p to p(c), or identify K(c) and K(d). A point on the polygon does not satisfy these hypotheses. |
| Transport along a finite chain | `finite-path-component-chain`: natural n and joined successive graph values for every k in n. [Statements](../../definitions/jordan/sequences.c) | Components of F(0) and F(n) agree. No graph-validity hypothesis; n=0 is included. Construct the row chain and its crossing premises separately. |
| Transport the unordered labels at a vertex | The six `grid-vertex-…-components` laws: consecutive coordinates around the vertex, polygon validity, and omission of the two unselected radial sides. [Statements](../../definitions/jordan/vertex-sides.c) | Equality of the selected sides' unordered pairs of cell components. `grid-vertex-label-transport` identifies these pairs with canonical labels and discharges the omissions. The framed common-pair theorem supplies the stars at every required index (Contract A checked). |
| Transport a label to every edge | `finite-sequence-constant-at`: natural n, equal successive labels below n, and i in `ordSucc(n)`. [Statements](../../definitions/jordan/sequences.c) | F(0)=F(i). Store labels on `ordSucc(n)`, including the closing edge. The preceding row must supply the step premise. |
| Cover all components by cells plus one component | `framed-grid-exterior-component-cover`: finite real coordinate sets containing the outer rectangle endpoints, polygon validity on G, trace contained in the closed inner rectangle, and that rectangle contained in the open outer rectangle. [Statements](../../definitions/jordan/grids.c) | Exists p in S: the inner rectangle exterior is contained in its component, and every component is K(c) for c in `gridCells(G)`, or the component of p. Consumed by the checked Contract B, `framed-grid-boundary-reachability`. |
| Finish the grid theorem | `two-path-components-from-bound`: the triple upper bound and two unjoined points in S. `grid-polygon-jordan-from-bound`: polygon validity and that upper bound. [Consumer](grid-integration.c) | Checked conditional assembly into two covering components and the Jordan conclusion. **Checked:** `grid-polygon-at-most-two` combines A+B and the shared frame; the full grid target is proved. |

### Local neighborhoods and the exact two-cell characterization

`finite-previous-coordinate` selects a predecessor from the last step of the
existing finite coordinate walk, with no new induction. Its input is a finite
real set Y and two members X0 < X1. `finite-coordinate-neighbors` combines that
with the existing successor theorem: X=(a,(b,c)), all three in finite real Y,
a<b<c, yields one paired witness (p,q) with next(p,b) and next(b,q).

`framed-grid-vertex-neighborhood` takes X=(rectangle,point), Y=grid. Its premise
is the finite real coordinate-frame condition, grid-vertex membership, and point
membership in the open rectangle. It returns the two coordinate triples used by
the six local transition laws, their four adjacency facts, and the equation
identifying the point with the triples' center. No polygon assumption is needed.

`vertical-edge-cell-classification` and `horizontal-edge-cell-classification`
take X=(normal triple,(tangent span,interior coordinate)), Y=(grid,cell). Assume
adjacency of both normal intervals and the tangent interval, a real strictly
interior tangent coordinate, and validity of the tested cell. They give the
object-language equality

```
point in closedRectangle(cell)
  = (cellRecord(cell) = firstFlankingCell ||
     cellRecord(cell) = secondFlankingCell).
```

Both directions are proved, not just exclusion of a third cell. The record
reconstructs all three descriptor pairs; this statement makes no pair-eta
assumption about the arbitrary input cell. The one-dimensional inputs are
`next-coordinate-interior-overlap` and `next-coordinate-at-grid-point`. The
[statement builders](../../definitions/jordan/vertex-sides.c) and
[proofs](vertex-sides.c) share the horizontal/vertical implementation.

These interfaces feed the canonical-label and indexed-vertex theorems above.
Contract A now obtains their hypotheses at every needed vertex and transports
the common pair over the full finite edge domain.

### Information that must survive the interfaces

`framed-grid-exterior-component-cover` retains the inclusion of the inner
rectangle exterior in the distinguished component alongside the cover, **for the
same witness p**. Its [proof](component-cover.inc) owns the geometric argument.
The old `framed-grid-component-cover` statement remains compatible and is proved
by dropping that inclusion. Use the stronger theorem in Contract B; separately
chosen witnesses would not supply the required identification.

The coarser `grid-polygon-component-cover` also hides the relation between its
existentially selected mesh and the polygon. Use the framed interface when the
consumer needs adjacency on the specific G used for L(e).

`finite-predicate-crossing` finds a true-to-false transition, not necessarily the
first one. A first-occupied-side argument must encode the prefix condition or
select a least index. A finite component catalogue by itself proves neither
boundary reachability nor the at-most-two bound.

## Finite sequence transport

[`finite-chains.c`](finite-chains.c) supplies `finite-sequence-constant`:

```
natural(n) && all k in n. F(k) = F(natSucc(k))
    => F(0) = F(n)
```

Here `F(k)` means total `graphApply(F,k)`. No function-graph validity premise is
required. This theorem includes `n = 0`; do not add a positive-length premise
or repeat natural induction when transporting another label along a walk.

`finite-sequence-constant-at` takes X = `(n,F)` and Y = `i`. Given the same
naturalness/step premises and `i in ordSucc(n)`, it proves `F(0) = F(i)`.
It restricts the existing theorem to the prefix ending at i, using ordinal
inclusion, rather than repeating induction. This is the interface for showing
that every indexed boundary edge has the initial component-pair label.

For a label body, build `functionGraph(ordSucc(n), body)` once. The helper
`topology_finite_index_bounds` obtains membership of `k` and `natSucc(k)` in that domain
from `natural(n)` and `k in n`. `topology_finite_label_value` then evaluates a label at
either index using the existing function-graph theorem. The final indices are
0 and n, so the graph must include n: a graph with domain n is insufficient.
`finite_path_component_chain` is an earlier application;
[`path-parity.c`](path-parity.c) is a second worked example.

## Segment geometry

- [`crossings.c`](crossings.c): `polygon-parity-disjoint-move` is horizontal
  motion, requiring equal imaginary parts and disjointness of the entire closed
  motion segment from the polygon trace. It does not require polygon validity.
- [`cyclic-parity.c`](cyclic-parity.c): `polygon-parity-vertical-move` also
  requires `gridPolygonC(w,grid)`. It permits either height order and equal
  endpoints. It does not assume the ray avoids vertex heights.
- [`path-parity.c`](path-parity.c): `polygon-parity-aligned-move` combines
  them. X is the polygon walk; Y packs `(grid,(a,b))`.

Disjointness of just the endpoints is insufficient for these theorems.
The proof of a longer walk uses `walk-edge-in-trace`, subset transitivity,
and inherited disjointness. It does not unfold individual polygon crossings.

## Walks, paths, and components

The remaining parity transport statements pack `(polygon,grid)` into X:

| Theorem | Y | Additional premise |
|---|---|---|
| `polygon-parity-walk` | walk | `walkInC(walk, complement(polygonTraceC(polygon)))` |
| `polygon-parity-rectilinear-joined` | `(a,b)` | Rectilinear reachability in that complement |
| `polygon-parity-path-joined` | `(a,b)` | Path reachability in that complement |
| `polygon-parity-component` | `(a,b)` | b belongs to a's complementary path component |

Each concludes equality of endpoint parities. Walks carry a natural edge count
and a graph of vertices indexed through that count. `walkStartC` uses index 0;
`walkEndC` uses `toNat(length)`. Normalize this last index using validity of the
walk, rather than treating `toNat` as globally identity.

`grid-polygon-complement-open` and `open-path-joined-rectilinear` transfer the
walk result to continuous paths. The component wrapper uses the existing
membership characterization of `pathComponentC`. Neither wrapper needs new
induction, compactness arguments, or low-level parity reasoning.

An arbitrary object Y is **not** equal to `pair(p0(Y),p1(Y))`. Projection equations
only go in the other direction. If a membership characterization constructs an
endpoint pair, instantiate the reachability theorem with that pair explicitly;
its resulting projections simplify to the intended endpoints.

## From parity to distinct components

`polygon-opposite-parity-separated` uses `(polygon,grid)` in X and endpoints
in Y. Equality of the first parity with the complement of the second implies
that the endpoints are not path joined in the polygon complement.

[`component-separation.c`](../topology/component-separation.c) is a reusable
open-set layer, independent of polygon geometry. With X an open plane set and
Y packing two points in X that are not path joined:

- `open-separated-components` proves their path components are open, connected,
  nonempty, disjoint, and different.
- `open-separated-disconnected` proves X is not connected, using the earlier
  `connected-subset-component` maximality theorem.

The local polygon results are `polygon-vertical-distinct-components` and
`polygon-vertical-complement-disconnected`. They retain exactly the premise of
`polygon-vertical-complement-parity`: X packs `(walk,edgeIndex)` and Y packs
`(grid,((lowerHeight,upperHeight),(horizontalCoordinate,interiorHeight)))`.
The edge is explicitly identified with the upward coordinate pair, its index
is bounded, all coordinates are real, and the interior height lies strictly
between the endpoint heights. The first result existentially supplies two
complement points that are unjoined and have unequal components; the second
proves disconnection of the complement.

When evaluating the local witness, keep `cpxPair` folded before eliminating the
existential. Its internal encoding is irrelevant here and expanding it causes
large, unnecessary context proofs. A cyclic edge trace can appear named, as
projected endpoints, or with its endpoints expanded, depending on the loaded
library. `topology_indexed_trace_definition` provides the checked conversion;
proof availability must not depend on which prerequisite was loaded first.

## Unconditional polygon separation

[`polygon-witness.c`](polygon-witness.c) removes the selected-edge premise.
`grid-polygon-height-nonconstant` excludes a horizontal simple cycle.
`grid-polygon-upward-edge` selects an index in `ordSucc(length(w))` at which
imaginary coordinate increases. `grid-polygon-vertical-witness` converts that
to the exact local interface: the witness packs
`(index,((lowerHeight,upperHeight),(horizontalCoordinate,interiorHeight)))`.
Its index uses `natSucc(length(w))`, matching the existing local theorems.

`grid-polygon-distinct-components` and
`grid-polygon-complement-disconnected` have only `gridPolygonC X Y` as premise.
The former supplies two complement points which are not path joined and whose
path components are different. The latter proves the complement disconnected.
Neither theorem asserts that these components cover the complement.

The generic finite-order layer is in
[`sequence-order.c`](../topology/sequence-order.c):

- `finite-sequence-antitone`: X packs `(n,F)` and Y packs `(i,j)`. Given natural
  n, nonincreasing steps below n, j in `ordSucc(n)` and i in `ordSucc(j)`,
  `F(j) <= F(i)`.
- `finite-cycle-nonincreasing-constant`: X packs `(n,F)` and Y is k. Given those
  steps, the closing inequality `F(0) <= F(n)`, and k in `ordSucc(n)`,
  `toReal(F(k)) = toReal(F(0))`.
- `finite-sequence-minimum`: X is n and Y is F. Natural n suffices for an index
  attaining the minimum among indices in `ordSucc(n)`.

These statements use total `graphApply` and need neither function validity nor
real-valuedness assumptions. Minimum attainment reuses finite-image and finite
real-minimum results. The only new induction is the finite antitone theorem.

Cyclic incidence is separate from grid geometry. `polygon-edge-indices` selects
the second vertex index of an edge; `polygon-incoming-edge` selects an edge ending
at a given vertex. Both return the full endpoint-pair equality and require only
natural length and a bounded index. `grid-horizontal-fork` states the local
leftmost-vertex obstruction, independently of any cycle.

### Practical proof interfaces

- `topology_finite_label_value` evaluates a `functionGraph` label under an explicit
  domain-membership proof. Keep its binder fold active. First-use graph application
  now uses an explicit definition equality, so it also works before its library
  recipe has been prepared.
- `topology_finite_index_bounds` shares ordinary/successor index bounds;
  `topology_walk_next_as_successor` converts `natSucc` to `ordSucc` under naturalness.
- `topology_matched` supplies checked definitional conversions for bare versus
  applied projections. It does not replace a mathematical hypothesis.
- Defined unary coordinate operators use `fol_object_congruence`, rather than
  assuming they have primitive pointwise ite propagation.
- A stored cyclic-edge theorem may already use the named edge, or its expanded
  endpoint pair. Only expand the named edge when the theorem actually needs that
  conversion. The fresh polygon checks cover both preparation orders.

## What this does not establish

The remaining grid obligation is at most two components. The arbitrary continuous
curve still requires the subsequent approximation and separation arguments.
See [Plan.md](Plan.md).

The final consumer is reusable independently of the grid geometry:
`atMostTwoPathComponentsC(S)` says that every triple in S contains a path-joined
pair. `two-path-components-from-bound` combines it with two unjoined points of S
to obtain `twoPathComponentsC(S,points)`. `grid-polygon-jordan-from-bound` combines
that result with polygon separation and openness to obtain the exact two-piece
Jordan conclusion. Both are conditional theorems. The full integration builder
now applies the proved `grid-polygon-at-most-two`; see the
[complete argument](GridArgument.md) and [integration spine](grid-integration.c).

Current checked development checkpoint:
`build/proof-dev/polygon-witness-checked/grid-polygon-complement-disconnected-theory.umd`.
The adjacent `report.json` records all 14 additions in fresh, continuation, and
reuse modes, including independent kernel checking of each certificate.


## Nonbranching vertices and local side transport

[`boundary.c`](boundary.c) supplies the combinatorial boundary interface:

- `polygon-edge-first-injective` and `polygon-edge-last-injective` identify an
  edge index from its first or last vertex. X is a vertex-simple walk; Y packs
  the two indices, both in `ordSucc(length(X))`. The implications apply even to
  the closing edge; no polygon geometry or nonzero-length shortcut is used.
- `polygon-vertex-incidence` uses Y = `(incomingIndex,(vertexIndex,otherIndex))`.
  Given bounded indices, the incoming endpoint equality, and incidence of the
  other edge at that vertex, its index is incomingIndex or vertexIndex.
- `grid-polygon-vertex-degree-two` uses Y = `(grid,vertexIndex)`. It chooses an
  incoming index different from the vertex's outgoing index and proves that
  these exhaust the incident indexed edges. Distinctness comes from grid-edge
  nondegeneracy, not from an assumption that cyclic indices are different.
- `polygon-omit-from-indices` bridges a universal omission statement over all
  cyclic indices to `polygonOmitsEdgeC`, whose definition stores the ordinary
  walk edges and closing edge separately.
- `polygon-vertex-unused-edge` uses Y = `((incomingIndex,vertexIndex),edge)`.
  An edge incident at the vertex but different, unoriented, from both polygon
  incident edges is omitted. The theorem needs only vertex simplicity and its
  displayed incidence/bound premises. `same-edge-endpoints` is the shared
  unoriented endpoint-set transport law.

[`vertex-sides.c`](vertex-sides.c) handles the six local geometric cases. X packs
`((a,(b,c)),(d,(e,f)))`; Y packs `(grid,polygon)`. The coordinates satisfy
`next(a,b)`, `next(b,c)` horizontally and `next(d,e)`, `next(e,f)` vertically.
Cells are SW, SE, NE, NW around `(b,e)`, and radial sides are S, E, N, W.

`grid-vertex-south-north-components`, `grid-vertex-east-west-components`, and the
four turn variants `south-east`, `east-north`, `north-west`, `west-south` assume
that the other two radial sides are omitted. They prove equality of the unordered
pairs of complementary components beside the selected sides. They use the
existing horizontal/vertical cell-crossing theorems and explicit equality chains;
no new geometric inference rule is introduced.

These pairs can be singletons if all relevant sides are omitted. The statements
do **not** assert that the selected sides are polygon edges, that the pair has
two distinct members, or that it covers the entire complement. Connecting the
local premises to successive polygon indices and proving global coverage remain
separate obligations in [the plan](Plan.md).

The same module now provides the classification needed before those six cases:

- `next-coordinate-lower-bound` is the predecessor counterpart of the existing
  upper-bound theorem. `previous-coordinate-unique` identifies predecessors
  without reflecting or rebuilding the coordinate set.
- `grid-neighbor-two-sided` uses X = `(a,(b,c))`, Y = `(coordinates,d)`.
  Consecutive pairs `(a,b)`, `(b,c)` and adjacency of b to d imply `d=a || d=c`.
- `grid-vertex-neighbors` uses the coordinate-triple layout above and
  Y = `(grid,p)`. A grid edge from `cpxPair(b,e)` to p implies
  `(p=S || p=N) || (p=W || p=E)`, where the four points are
  `cpxPair(b,d)`, `cpxPair(b,f)`, `cpxPair(a,e)`, `cpxPair(c,e)`.
  This needs neither finiteness nor polygon validity; those enter when selecting
  the surrounding triples and applying the incidence lemmas.

Fresh and loaded templates may expose a bare predicate differently. The local
`star_named` helper accepts either a named application or its expanded body,
using an explicit kernel conversion in both cases. Assuming one form because
it happened in a continuation run is insufficient.

Practical notes from this batch:

- Fold `gridEdgeC` before eliminating its universal indexed-edge law. Otherwise
  evaluation can descend through coordinate/complex encodings unnecessarily.
- Some bare-symbol statements instantiate to their defining expression. When a
  consumer holds the named predicate, use its explicit definition equation before
  matching that premise. Do not disable folding for the whole proof.
- `upair` has derived context behavior, not an assumed primitive ite-propagation
  law. Use object congruence through its proved context law for conditional
  endpoint-set equality; primitive `logic_eq_congruence` alone is insufficient.

## Finite row traversal with a fixed exterior

The statements and proofs are in `definitions/jordan/row-traversal.c` and
`prover/jordan/row-traversal.c`. All nine new challenges passed independent
checking, including fresh construction and saved-result reuse (reports linked
in History.md).

- `finite-first-event`: X=(n,F), Y=P. For natural n, selects k in succ(n)
  with no rounded event P(j) for j in k, and either k=n or P(k). The terminal
  index is an implicit sentinel; no event-existence premise is required.
- `finite-stopped-sequence`: same layout. If F(i)=F(natSucc(i)) whenever i in n
  has no event, the selected k also satisfies F(0)=F(k). The first-event prefix
  lets this reuse `finite-sequence-constant`, rather than introduce another
  induction over grid geometry. Graph validity is not required.
- `gridRowCellC((F,v),i)` is the cell with horizontal endpoints F(i),F(natSucc(i))
  and vertical span v; `gridRowSideC((F,v),i)` is its left vertical side.
- `grid-row-boundary-or-exterior`: X=(walk,(grid,vertical span)), Y=(coordinate
  walk,exterior point). Requires a nonzero-length coordinate walk, a consecutive
  vertical span, and the final side's midpoint in the specified exterior
  component. Its first cell's component either equals that component or belongs
  to a polygon edge label. Indices include the closing edge. Label graphs use
  the exterior component as their terminal value; an occupied side is the event.
- `grid-cell-edge-label`, `grid-cell-vertical-side-midpoints`, and
  `grid-cell-vertical-side-labels` connect a cell to its side labels without
  classifying every adjacent cell. `polygon-occupied-edge-index` and
  `polygon-occupied-label` identify an actual polygon edge, allowing reversal.
- `framed-grid-boundary-or-exterior`: X=(outer rectangle,walk), Y=(grid,inner
  rectangle). The premise is exactly that of `framed-grid-exterior-component-cover`.
  Its conclusion retains that theorem's point p, exterior inclusion and cell
  cover, and adds, for every z in the complement S,
  `component(z,S)=component(p,S) || exists i in succ(length). component(z,S) in L(e_i)`.
  The proof introduces the same p, not a separately chosen exterior point.

For the final consumer, a cell not in the exterior component has its representative
inside the inner enclosure. A finite coordinate walk from its left coordinate
to the right outer frame supplies the row. The terminal midpoint lies outside
the inner rectangle, hence in the supplied exterior component. This closes the
row-traversal goal. The following theorem puts that same exterior in a label.

Keep row cells/sides, pathJoined and components folded while evaluating the
finite label graph. Open row cells/sides locally for geometry. In particular,
normalize a row cell to its explicit record before projecting its endpoints;
do not use pair eta on an arbitrary cell. `grid-cell-record-geometry` transports
cell representatives back to the original cell. Explicit graph-value rounding
uses the cached proposition theorem instead of unfolding predicates.

For coordinate-walk consumers, use the lazy views in
[`coordinate-view.h`](../topology/coordinate-view.h). They expose endpoint
membership/order, natural walk length, normalized endpoint values and indexed
adjacency without depending on conjunction association. The row proof uses them
in both the scan and framed consumer. Indexed specialization preserves its named
operations even without caller folding scopes. Keep views inside a single scratch
lifetime; repeated field access reuses the cached theorem.


## Exterior-to-boundary and full reachability

- `polygon-indexed-edge-occupied`: X=walk, Y=index. If the length is natural
  and the index belongs to ordSucc(length), its cyclic edge is not omitted by
  the polygon. This includes the closing edge, and does not require simplicity.
- `grid-row-boundary-label`: same layout and common premises as
  `grid-row-boundary-or-exterior`, but the terminal side is assumed occupied
  instead of having its midpoint in an exterior component. Its conclusion is
  just the boundary-label existential for the first cell, without an exterior
  alternative. Y's second field is unused. The two row builders share the
  first-event proof and side-crossing machinery.
- `framed-grid-exterior-boundary-label`: X=(outer rectangle,walk),
  Y=(grid,(inner rectangle,p)). Requires the original framed hypotheses and
  rectangleExterior(inner) contained in component(p,S). Returns an edge index
  in ordSucc(length) whose label contains component(p,S). It uses the supplied
  p, and does not add an extreme-edge or new exterior-witness assumption.
- `framed-grid-boundary-reachability`: X=(outer rectangle,walk),
  Y=(grid,inner rectangle), exactly the original framed premise. Returns the
  original exterior witness p with its exterior inclusion and cell cover,
  a boundary label containing component(p,S), and universal boundary reachability
  for every z in S. The final universal statement has no exceptional E branch.

Checked report: `build/proof-dev/exterior-reachability-final/report.json`.
The three auxiliary results also passed all modes individually in
`build/proof-dev/exterior-helpers-final/report.json`. Contract C is checked in `build/proof-dev/grid-jordan-verified/report.json`.

## Component-pair upper bound and shared frame

`component-pair-upper-bound` uses X=S, Y=(U,V). Its premise is S contained in the
complex plane and every component(p,S), p in S, belonging to upair(U,V). It
concludes `atMostTwoPathComponentsC(S)`. U,V need not be distinct, nonempty or
components themselves. The proof splits labels only until two of three components
coincide, transports self-membership, and applies the component membership law.
It lives in `prover/topology/component-separation.c`, independently of polygons.

`PolygonFrameView` in [frame-view.h](frame-view.h) packages one checked choice of
inner/outer squares and a finite padded grid. Prepare prerequisites before
consumer folds. The view preserves the caller's guard and scratch lifetime;
its two premise accessors arrange the same fields for common-boundary-pair and
boundary-reachability. Both the older `grid-polygon-component-cover` and the
final upper-bound proof use it. Nested squares come from compactness/boundedness;
`grid-polygon-frame` adds the outer endpoints to the finite coordinate grid.
The existing `grid-polygon-framed` gives only a single square, so is insufficient
by itself for the reachability interface's inner/outer distinction.

The final assembly keeps components, labels and polygon edges folded. It chooses
the common pair, specializes reachability at one generic point, substitutes the
label equality, universally closes the resulting pair membership and applies
the generic upper bound. No endpoint or midpoint geometry is reopened.

## Chain surgery

Milestone 2.6 is complete; these interfaces and the final chain theorem are checked.

- `three-cycle-trapped-cover`: X=(C0,(C1,C2)), Y=(G,((A,(B,Q)),p)).
  The three grid polygons have finite pairwise-disjoint edge pieces with
  edges(C0)=A∪B, edges(C1)=A∪Q, edges(C2)=B∪Q. If p is trapped by C0 and
  off both other boundaries, it is trapped by C1 or C2. The proof obtains a
  common exterior point once and uses `three-cycle-joining` and compactness.
- `grid-cycle-bridge-decrease`: X=(cycle,path),
  Y=(G,((e,f),(B,p))). In addition to the precise `grid-marked-edge-crosscut`
  premises, path edges are in B, neither mark is in B, and p is trapped by
  the cycle while outside the support of edges(cycle)∪B. It constructs a
  trapping polygon R on G with edges(R)⊆edges(cycle)∪B and
  card(edges(R)\B) ∈ card(edges(cycle)\B). No replacement or decrease is
  assumed, but the separated bridge remains an input to this theorem.
- `gridTrappingCycleC(W,(E,(G,p)))` is the named candidate predicate:
  polygon(W,G), edges(W)⊆E, p trapped by trace(W).
- `grid-trapping-cycle-minimum`: X=E, Y=(G,(p,B)). Two-connectivity of E
  and p trapped by its support supply such a candidate W with no candidate
  having strictly smaller card(edges(candidate)\B).
- `finite-difference-decrease` belongs to cardinals. X=(F,R), Y=(B,e):
  finite(F), R⊆F∪B, e∈F\B, e∉R imply card(R\B)∈card(F\B).
  Finiteness of B is unnecessary. This is checked from finitary axioms.

The checked `grid-chain-nontrapping` uses X=(N,F), Y=(G,p), where
F is evaluated as a graph at indices 0 through N. It assumes natural N,
two-connectivity of every F[i], nonempty edge intersection of successive
families, disjoint closed supports when i+1<j, and exterior membership for
neighbor unions. The separate implication N=0 ⇒ p exterior to F[0] handles
the base case. It concludes exterior membership for the support of
`iunion(succ(N), b. graphApply(F,b))`. It has no supplied cycle, minimum,
crosscut, or cardinal decrease premise.


The bridge and induction interfaces added to complete 2.6 are:

- `simple-grid-closing-polygon`: a vertex-simple grid walk closed by a grid
  edge absent from its edge set is a grid polygon. The one-edge case is excluded
  by that absence, rather than an extra length premise.
- `grid-cycle-two-edge-cut`: removing two distinct cycle edges separates the
  endpoints of either mark, including adjacent marks.
- `polygonCutIndices(C,S)` and `polygon-cut-parity`: arbitrary membership
  labels on a cyclic sequence have even change parity. This needs a natural
  length, not grid geometry. `grid-cycle-single-cut-impossible` uses indexed-edge
  injectivity to rule out exactly one geometric crossing edge.
- `gridJoinedClassC(a,(E,G))` is the set of complex points joined to a in E.
  `grid-joined-class-transport` preserves class membership along a joining path;
  `grid-edge-label-congruence` makes an edge's membership change independent of
  orientation.
- `grid-cycle-separator-contacts`: a cycle in L∪B∪R, with disjoint outer
  supports, has B-contacts of both labels when a marked L-edge changes the label
  and all cycle edges except it and a marked R-edge preserve it.
- `grid-cycle-separated-bridge`: X=(C,oriented e),
  Y=(G,(L,(B,(R,f)))). With B two-connected, the marks on C and in their respective
  outer families, and both outside B, it constructs a `gridComponentBridgeC`
  in B across C minus the marks. No separation witness is an input.
- `grid-two-connected-joined` forgets the forbidden vertex; the zero-edge case
  remains valid. `grid-two-connected-shared-edge` packages union connectivity.
- `grid-three-family-nontrapping`: X=(L,(B,R)), Y=(G,p). The whole union and
  B are two-connected and the outer supports are disjoint. Exteriority of both
  neighboring unions implies exteriority of the full union. L may be empty.
- `finiteFamilyUnion(n,F)` is `iunion(n,b. graphApply(F,b))`.
  `gridChainStateC(k,(F,(G,p)))` records connectivity and exteriority of the
  prefix through k. These definitions keep the final finite induction folded.

Prover modules: `chain-cuts.inc`, `cut-parity.inc`, `chain-separator.inc`,
`chain-gluing.inc`, and `chain-induction.inc`. The cyclic-label proof shares the
existing finite cyclic-change/parity library; no face enumeration is introduced.

## Finite uniform grids

Milestone 2.7 lives in `definitions/jordan/uniform-grid.c` and
`prover/jordan/uniform-grid.c`. It supplies axes with an affine origin; zero
alignment is unnecessary for cells, grid edges, and the forthcoming 3×3 blocks.
All arithmetic below is real arithmetic, including its usual totalization.

- `uniformCoordinateR(k,(a,h)) = a + h*k`.
- `uniformAxisR(n,(a,h)) = image(succ(n), b. uniformCoordinateR(b,(a,h)))`.
  Its indices are 0 through n, inclusive.
- `uniformAxisSizeR((a,b),h)` chooses a natural n with
  `b < uniformCoordinateR(n,(a,h))`. `uniform-axis-size-bound` proves both
  properties from `0<h`, using the Archimedean theorem; the definition does
  not assume that such a bound exists.
- `uniformAxisFrameR((lo,hi),h)` returns `(n,(a,h))`, where
  `m=(h+h)+(h+h)`, `a=lo-m`, and `n=uniformAxisSizeR((a,hi+m),h)`.
  No ordering or typing of lo and hi is required to construct this record.

The consumer interfaces are:

| Theorem | X | Y | Conclusion / hypotheses |
|---|---|---|---|
| `uniform-coordinate-successor` | k | (a,h) | natural k ⇒ c(succ k)=c(k)+h |
| `uniform-coordinate-order` | (i,j) | (a,h) | natural i,j and 0<h ⇒ (c(i)<c(j))=(i∈j) |
| `uniform-axis-finite` | n | (a,h) | natural n ⇒ axis finite and a subset of reals |
| `uniform-axis-member` | (n,k) | (a,h) | natural n and k∈succ n ⇒ c(k)∈axis |
| `uniform-axis-next` | (n,k) | (a,h) | natural n, k∈n, 0<h ⇒ nextCoordinate((c(k),c(succ k)),axis) |
| `uniform-axis-bracket` | (n,t) | (a,h) | natural n, 0<h, c(0)≤t<c(n) ⇒ ∃k∈n. c(k)≤t<c(succ k) |
| `uniform-bracket-close` | (i,j) | ((a,h),(t,u)) | natural indices, positive mesh, respective half-open brackets and abs(t−u)<h ⇒ i∈succ(succ j) and j∈succ(succ i) |
| `uniform-grid-padding` | (lo,hi) | h | 0<h ⇒ frame length natural, axis finite/real, c(0)+4h=toReal(lo), hi+4h<c(n) |
| `uniform-grid-cover` | ((lo,hi),t) | h | 0<h and lo≤t≤hi ⇒ ∃k∈n. nextCoordinate((c(k),c(succ k)),axis) and c(k)≤t<c(succ k) |
| `uniform-coordinate-four-steps` | k | (a,h) | natural k ⇒ c(succ⁴ k)=c(k)+4h |
| `uniform-grid-interior-indices` | ((lo,hi),(t,k)) | h | positive mesh, lo≤t≤hi, k∈n and the half-open bracket ⇒ succ³(0)∈k and succ⁴(k)∈n |

In the last four rows, n and the coordinate data come from the constructed
frame. `4h` abbreviates the balanced sum `(h+h)+(h+h)`, not an additional
number representation. The last theorem provides more than the k−1 through
k+2 vertex margin needed by 2.8. The next milestone must still construct the
blocks and establish their geometric and connectivity properties.

Apply the one-dimensional constructor separately to horizontal and vertical
bounds and pair the resulting axis sets. Mesh-line points belong to the cell
on their right (or above); the half-open inequalities deliberately allow equality
at the lower endpoint. No general floor function, integer enumeration, or
infinite grid is introduced.

General natural-to-real interfaces are in `prover/reals/naturals.inc`:
`real-natural`, `real-natural-successor`, `real-natural-less`, and
`real-less-rational`. They reuse the integer/rational embeddings. The finite
bracket proof reuses `finite-real-crossing`, with `functionGraph` used only
as the finite sequence interface. Graph validity and a second induction are
unnecessary.

## Thick sample blocks (2.8)

The construction uses a four-coordinate record `((a,b),(c,d))` on each
axis. Three successive elementary intervals give the nine cells. The block
edge family is the union of their four-edge boundaries; its filled region is
the closed rectangle with extreme coordinates. These are deliberately separate
sets. The mathematical obligations are:

1. Construct the four-corner simple polygon of an elementary cell, prove side
   membership and identify its support. Obtain two-connectivity from
   `grid-polygon-two-connected`.
2. Adjoin the nine cells in row order, using an actual common side at every
   union. Prove the resulting family is finite, elementary, and two-connected.
3. At a sample in the middle half-open cell of a uniform block, prove that its
   open h-ball is inside the filled rectangle and the whole edge support is
   within distance 2h. This includes lower mesh-line equality.
4. Use the 2.7 close-bracket index bounds to exhibit a common elementary edge
   for two sample blocks at distance <h, without assuming overlap.
5. Instantiate the block record at predecessor/current/two successive bracket
   indices. The 2.7 interior-index bounds discharge every axis-domain premise.

The final consumer must provide all of these properties for the constructed
block, not assume a polygon, connectivity, or overlap witness. The next arc
milestone will still need to turn filled coverage into exclusion from exterior
components and assemble the sampled chain.

Checked interfaces added during 2.8:

- `fourCornerWalkC(((a,b),(c,d)))` is a zero walk at a followed by three
  appends. `four-edge-grid-polygon` requires its four grid edges and unequal
  opposite corners. `four-edge-grid-trace` computes its trace; the side-membership
  theorem uses elementary-edge support reflection, avoiding another indexed
  graph calculation.
- `cellBoundaryWalkC(((a,b),(c,d)))` uses corners (a,c), (b,c), (b,d), (a,d).
  `cellEdgeFamilyC` is its polygon edge image. Under `gridCellC`, the boundary
  is a polygon and two-connected; all four sides belong to the edge family.
  `grid-cell-boundary-sides` orients horizontal sides left-to-right and vertical
  sides bottom-to-top, so neighboring cells use exactly the same shared node.
- `gridBlockC((horizontal4,vertical4))` unions the nine cell edge families in
  row order. `gridBlockValidC(record,grid)` asserts the six consecutive-coordinate
  facts. Under it, `grid-block-two-connected` proves two-connectivity and
  `grid-block-support` places the entire support in `gridBlockFilledC(record)`.
  The latter is the closed rectangle of the extreme coordinates.
- `uniform-window-cover` / `uniform-window-bound`: X=(a,t), Y=(h,r), with all
  values normalized to reals. Write a1=a+h, a2=a1+h, a3=a2+h. Under a1≤t<a2,
  |r−t|<h implies a≤r≤a3; conversely a≤r≤a3 implies |r−t|≤h+h.
  These coordinate estimates feed the plane-level `metric-block-cover` and
  `metric-block-bound` via the sup-metric coordinate laws.
- `interval-weak-bounds`, the horizontal/vertical closed-rectangle segment
  lemmas, and `axis-trace-closed-rectangle` supply the endpoint-inclusive
  convexity interface. Open-rectangle/ball consumers retain their existing
  statements and share the implementation.

The constructed sample interface is now checked. Its argument layouts are:

- `bounds = (horizontalBounds, verticalBounds)`, with each axis bound `(lo,hi)`.
  `env = (bounds,h)`. Admissibility is `real(h) && 0<h && p∈closedRectangle(bounds)`.
- `sampleGridFramesC(bounds,h)` constructs the two padded frames from 2.7;
  `uniformBlockGridC(frames)` gives the pair of finite coordinate sets.
- `sampleAxisIndexR(t,(axisBounds,h))` chooses a certified half-open bracket.
  `sample-axis-data`, at X=(axisBounds,t), Y=h, derives its natural index,
  nonzeroness and room for the successor window, together with `c(k)≤t<c(k+1)`.
  Callers supply only positive mesh and `lo≤t≤hi`.
- `uniformWindowR(k,frame)` is `((c(pred(k)),c(k)),(c(k+1),c(k+2)))`.
  `uniformWindowIndex(k,n)` means `natural(n) && natural(k) && k≠0 && k+1∈n`.
  `uniform-window-valid` supplies three adjacent intervals on the finite axis.
- `sampleGridRecordC(p,env)` pairs the two windows selected for p.
  `sampleGridBlockC(p,env)` is its nine-cell edge family;
  `sampleGridFilledC(p,env)` is the closed rectangle of its extreme coordinates.
- `sample-grid-block`, at X=p, Y=env, has only admissibility as premise. It gives
  two-connectivity on the constructed grid, `ball(p,h)⊆sampleGridFilledC(p,env)`,
  and `∀z∈bigunion(sampleGridBlockC(p,env)), distance(z,p)≤h+h`.
- `sample-grid-overlap`, at X=(p,q), Y=env, assumes admissibility of both points
  and `distance(p,q)<h`. Its conclusion is nonempty intersection of the actual
  edge families, not merely intersection of their filled regions or supports.

The lower layers can be used independently:

- `threeStepAxisR(a,h)` and `metricBlockRecordC((a,b),h)` use normalized real
  coordinates. `metricBlockSampleC((origins,p),h)` means that p's normalized
  coordinates lie in the two middle half-open intervals. The metric cover and
  bound theorems need only this condition. `uniform-window-metric` is the checked
  bridge from indexed windows to these records.
- `upperCloseIndex(i,j)` chooses j if i∈j, otherwise i. `close-index-upper` shows
  that under the two successor bounds it is i or i+1 and j or j+1.
- `blockCoreCellC(record,cell)` selects a middle-or-last interval on each axis.
  The containment and validity laws make its bottom side a common elementary
  edge. `grid-blocks-common-cell` needs validity of the first record and core-cell
  membership in both; `uniform-block-overlap` supplies these from close indices.

The sample view in `prover/jordan/sample-grid.c` obtains brackets, index validity,
normalization and block validity once per sample. Small packing definitions are
unfolded only at interface boundaries; affine coordinates and arithmetic stay
folded. No pair-eta assumption is used. The completed 2.9 consumer uses these blocks to construct
an arc-wide chain with non-neighbor separation and exterior conditions.


## Arc subdivision and common separation (2.9 preparation)

These checked interfaces are prerequisites of the completed
`arc-neighborhood-chain` proof below.

- `subdivisionPointR(i,n)` is the affine uniform coordinate with origin 0
  and step `realInv(n)`. `subdivision-endpoints`, `subdivision-step`, and
  `subdivision-order` expose its arithmetic without unfolding real operations.
- `natural-reciprocal-small`: a positive tolerance and arbitrary lower count
  bound admit a natural n above the bound, with `0 < inv(n) < tolerance`.
- `uniform-subdivision-control`: X=(curve,domain), Y=(tolerance,count bound).
  Uniform continuity and positive real tolerance give n such that all domain
  pairs with parameter distance **at most** inv(n) have output distance
  **less than** the tolerance. This includes interval endpoints.
- `subdivision-cover`: positive natural n and t in [0,1] give i in n with
  t in [point(i,n),point(succ(i),n)], including t=1.
- `subdivision-index-bounds` and `subdivision-cell-geometry`: all vertices and
  cells stay in [0,1]; a cell's parameter diameter is at most inv(n).
  The general `interval-diameter` theorem is in topology's metric library.
- `arc-coarse-subdivision`: arc f and positive real tolerance give n>1 and
  image diameter below the tolerance on **every** closed subdivision cell.
- `arc-subdivision-separated`: X=(f,n), Y=(i,j). Valid indices with succ(i)
  in j have positively separated closed subarc images.
- `metricSeparationRadiusC(A,B)` selects a radius; `metric-separation-radius`
  proves its properties under metric separation. `finite-metric-separation`
  combines a finite family of ordered set pairs into one positive radius.
  The empty-family case is included, with no minimum of an empty set.
- `arc-subdivision-common-separation`: X=f,Y=n. Arc f and positive natural n
  give one positive radius for all non-neighbor subarc pairs and all their
  points. Its implementation uses finite selection/image and the general
  finite-family theorem, not host-side enumeration of indices.
- `grid-chain-connected`: X=(last index,family graph),Y=grid. Each family is
  two-connected, and consecutive families share an edge. Their finite union
  is two-connected. Neither exteriority nor non-neighbor disjointness is
  required for this connectivity lemma.

Definitions: `definitions/jordan/subdivision.c`, `metric-family.c`, `chain.c`.
Proofs: `prover/jordan/subdivision.c`, `metric-family.c`, `chain-induction.inc`.
Check the package with `tests/test-jordan-arcs.py --package subdivision`.


## Sampled curve families and arc chains (2.9)

`curveGridFamilyC(f,env)`, where `env=(bounding rectangle,h)`, is an actual
finite edge family on `uniformBlockGrid(sampleGridFramesC(bounds,h))`.
Its internal `curveSampleCountC(f,h)` and `curveSampleBlocksC(f,env)` use
uniform continuity and a function graph over the sample indices.

All `continuous-sampled-grid-*` laws require continuous f, positive real h,
and the whole unit-interval image inside the given closed rectangle:

- `connected`: the family is two-connected on the common grid.
- `cover`: every curve-image point is **not exterior** to its support.
- `support`: every support point is within h+h of a curve-image point.
- `endpoints`: the full blocks centered at f(0) and f(1) are subfamilies.

`interval-composed-image(f,(a,b))`, assuming a<=b, identifies the image of
`composeCurve(f,segmentParameter(a,b))` with `curveImageOn(f,[a,b])`.
The sampler counts of adjacent reparametrized pieces need not agree; their
endpoint blocks do, so no integer-product reindexing bridge is necessary.

Filled coverage uses `bounded-region-barrier`: if I is open, K closed and
bounded, I subset K, and K\I subset S, then every p in K is not exterior to S.
`grid-cell-boundary-cover`, `grid-cell-filled-barrier`,
`grid-block-filled-barrier` and `sample-grid-ball-barrier` supply this for the
sample blocks. `exterior-antitone((S,T),p)` takes S subset T and exteriority
to T to exteriority to S. It requires no closedness hypothesis.

`metricNearC(S,(A,r))` means every point of S is within r of some point of A.
`metric-near-ball` transports a ball enclosure of A to one of S.
`metric-near-disjoint` separates two such neighborhoods if their common
radius doubled is strictly smaller than the separation of their source sets.
`ball-enclosed-exterior((S,c),(r,p))` needs r>0, S subset ball(c,r), and a
complex p outside ball(c,r+r). It supplies complement membership and
unboundedness of p's component. `rectangle-enclosed-exterior` is the reusable
rectangular form; neither assumes S closed.

The final `arc-neighborhood-chain` witness is `((bigunion(N),families),grid)`
with family graph domain N and N>1. `nat-predecessor` proves its required
successor-domain equation. Each family samples one coarse subarc, including
both endpoints. `ACData` retains the checked common choices and `ACPiece`
retains the checked local interval/image/sampler/graph-label views.
The chain contract is in `definitions/jordan/arc-chain.c`; the proof is in
`prover/jordan/neighborhood-chain.c`.

Checked reports: `arc-sampling-final`, `arc-curve-sampling-verify`,
`arc-sampled-filled-verify{,2}`, `arc-neighborhood-metric-verify`, and
`arc-neighborhood-final-verify` under `build/proof-dev/`. Reports/logs survive
pruning; only the final continuation state is needed for new development.

## Arc nonseparation (2.10)

The final consumer lives in `arc-exterior.c`. It uses the existing neighborhood
chain, not an assumption that the arc lies on a finite grid-edge support.

- `compact-finite-union`: finite(X) and all sets in X compact imply compact(bigunion X).
  The proof specializes the general `finite-union-closure` theorem to compactness;
  it supplies compact-empty and compact-union rather than repeating induction.
- `grid-family-support-compact`: finite(X) and gridEdgeFamilyC(X,Y) imply
  compact(bigunion X). Each edge is an axis trace, hence compact.
- `arc-exterior-witness`: for an arc f and any two points outside its image,
  there is an open connected set containing both and disjoint from the image.
  No neighborhood-chain or enclosure premise remains.
- `arc-complement-path-joined` and `arc-complement-connected` consume that witness
  through `open-avoiding-set-path` and the existing path-connectedness interface.

Assembly: `grid-chain-connected` gives the total family's finiteness and grid
edge typing. `grid-chain-nontrapping` puts both supplied points in unbounded
components of its complement. Compactness gives a unique unbounded component;
its openness and connectedness follow from the ordinary component theorems.
Every member of this component is exterior to the full support. Every individual
chain support is a subset of the full support, so `exterior-antitone` makes
that point exterior to every chain piece. Filled coverage of the arc gives the
contradiction if it were on the arc. This also handles equal supplied points
and a chain with just one family.

The unique-component theorem is used at the level of sets: an equality of
components transports membership and unboundedness. There is no unfolding of
path witnesses or repetition of finite-chain surgery in this assembly.

Keep `pathJoinedC` folded when closing the universal pairwise statement in
`pathConnectedC`. Opening its existential path representation at this boundary
causes unnecessary expansion and prevents the prepared predicate from matching.

## Subarcs (2.11)

Definitions: `definitions/jordan/subarcs.c`; proofs: `prover/jordan/subarcs.c`.
All curves remain set graphs on the real numbers, with simplicity only required
on the unit parameter interval. Restricting does not change that convention.

- `subarcC(f,(a,b))` uses the increasing affine restriction when `a < b` and
  reverses the increasing restriction from b to a otherwise. This reuses the
  established reversal library instead of repeating orientation arguments.
- `parameterSpan(a,b)` is `[a,b]` when `a < b`, and `[b,a]` otherwise.
- `subarc-endpoints`: for real endpoints, the values at 0 and 1 are f(a), f(b).
- `subarc-image`: unconditionally, its image is `curveImageOn(f,parameterSpan(a,b))`.
- `interval-arc`: continuity and injectivity on an increasing interval imply
  simplicity of its affine parametrization. `arc-subarc` specializes this to
  unit parameters of an arc; distinctness is expressed as `a < b || b < a`.
- `parameter-span-endpoints`: real endpoints belong to their parameter span.
- `curve-image-delete-pair`: an injective graph on D commutes with deleting
  two points of D from its image. This lemma needs no continuity.
- `subarc-interior-image`: when f is injective on the span, deleting the two
  subarc endpoints gives the image of the span with a,b deleted. It also handles
  equal endpoints; the simplicity theorem itself requires distinct endpoints.

For a simple closed curve:

- `closed-curve-parameter-equality` handles all unit parameters: equal curve
  values imply equal parameters, or the parameter pair is (0,1) or (1,0).
- `closed-interval-arc` parametrizes a proper increasing interval: endpoints
  in [0,1], a<b, and `0<a || b<1`. The last condition excludes the entire loop.
- `wrappedSubarcC(f,(a,b))` traverses b to 1 and then 0 to a. If a=0 it omits
  the degenerate second piece. `wrappedParameterSpan(a,b)` is correspondingly
  `[b,1]` when a=0, otherwise `[b,1] union [0,a]`.
- `closed-wrapped-subarc`: for `a<b` in [0,1), the wrapped constructor is an arc,
  has endpoints f(b),f(a), and has exactly the image of the wrapped parameter
  span. Reversing it is covered by the existing reversal theorems.

The wrapped proof uses `arc-concat`, `concat-image` and `concat-endpoints`.
The parameter collision theorem shows that its two restrictions meet only at
the seam. This is a constructor for the complementary parameter direction;
identifying an *arbitrarily supplied* simple subarc with one of these directions
is supplied by the following milestone 2.12 interfaces.

Preserve the original endpoint record when instantiating a folded `subarcC`:
`pair(p0(Y),p1(Y))` cannot silently replace Y (the kernel has no pair eta law).
The module prepares interval constants and arities before opening fold scopes,
so context transport is independent of the loaded theory's preparation history.


## Complementary boundary arcs (2.12)

Definitions: `definitions/jordan/complementary-arcs.c`.
Proofs: `prover/jordan/complementary-arcs.c` and the general topology module
`prover/topology/closed-cover.c`. All five results are independently checked.

`arcDecompositionC(C,(R,S))` means that R,S are simple arcs, S runs from R(1)
to R(0), their images have union C, and their intersection is {R(0),R(1)}.
There is no hidden requirement that the arcs use the same parametrization.

- `connected-closed-cover`, X=Z, Y=(K,L): connected Z, closed K,L,
  Z subset K union L, and Z disjoint from K intersect L imply
  Z subset K or Z subset L. Proof: the relative-open complements of the two
  closed sets separate Z unless one is empty.
- `arc-connected-endpoints`, X=f, Y=Z: arc f, connected Z, Z subset image(f),
  and f(0),f(1) in Z imply Z=image(f). A missing f(t) would split Z between
  the closed images of [0,t] and [t,1], with the two endpoints on opposite sides.
- `closed-curve-two-arcs`, X=f, Y=(a,b): simple closed f, a,b in [0,1), a<b
  imply `arcDecompositionC(image(f),(subarcC(f,Y),wrappedSubarcC(f,Y)))`.
  Includes a=0. Exact coverage uses interval splitting; exact intersection
  uses the closed-curve parameter-collision theorem, including seam cases.
- `arc-in-decomposition`, X=(C,A), Y=(R,S): decomposition(C,Y), arc A,
  image(A) subset C, and equality of the *unordered* endpoint pairs of A,R
  imply image(A)=image(R) or image(A)=image(S). The endpoint-deleted image
  of A is connected, hence lies on one side; the endpoint theorem makes the
  resulting containment an equality.
- `complementary-boundary-subarc`, X=f, Y=A: simple closed f, arc A,
  image(A) subset image(f) imply `exists B. arcDecompositionC(image(f),(A,B))`.
  Both endpoint orders are handled, and no inverse graph is needed. The
  witness is an ordinary/wrapped subarc or its reversal.

The private `subarc-internal.h` shares already proved construction recipes
with 2.11. It is not an alternative mathematical API: consumers should load
the named theorems above. Opaque set constructors use binder-aware object
congruence; ordinary ite propagation is not assumed for upair.


## First-contact restriction (2.13)

Definitions: `definitions/jordan/first-contact.c`; proof:
`prover/jordan/first-contact.c`. The argument is in [FirstContact.md](FirstContact.md).
All statements use X=f, Y=K, where f is the curve graph and K is the target.

- `curveContactParameters(f,K)` is the selection of t in [0,1] with f(t) in K.
- `firstContactParameter(f,K)` is `realSetMinimum(curveContactParameters(f,K))`.
- `firstContactArc(f,K)` is `subarcC(f,(0,firstContactParameter(f,K)))`.
  Outside the proved hypotheses, these remain total functions without the
  geometric guarantees below.
- `curve-contact-compact`: continuous f and closed K imply compactness of
  curveContactParameters(f,K). K need not be compact or bounded.
- `curve-contact-nonempty`: `!disjoint(curveImage(f),K)` implies that the
  contact parameter set is nonempty. Neither continuity nor closedness is
  needed for this graph/image fact.
- `closed-real-first-contact`: continuous f, closed K, f(0) outside K, and
  `!disjoint(curveImage(f),K)` imply, for t=firstContactParameter(f,K),
  `leastReal(t,curveContactParameters(f,K))`, t in [0,1], 0<t, and f(t) in K.
  The least-member predicate retains the quantified lower-bound law.
- `first-contact-restriction`: under the same conditions with arc f replacing
  continuous f, h=firstContactArc(f,K) is an arc, h(0)=f(0), h(1) belongs to K,
  curveImage(h) is a subset of curveImage(f), and its intersection with K is
  exactly {h(1)}. Also every u in [0,1) satisfies h(u) outside K. Contact at
  t=1 is allowed; the incoming arc can be the entire original arc image.

The input arc only needs to meet K somewhere; its final endpoint need not lie
in K. The contact set is not assumed finite. These are the consumer facts
needed before appending a boundary subarc in 2.14.

For binder evaluation of the final half-open avoidance clause, keep
`halfUnitInterval` folded as a constant. Otherwise evaluation descends into
its real-set construction. Shared topology recipes now expose preimage
membership, complex output typing and image monotonicity through the internal
header; their mathematical proofs are unchanged.

## Reference accessibility (2.14)

`curveOutsidePrefix(f,C)` names the paired-parameter assertion
`all (s,t). (s∈[0,1] && t∈[0,1] && s<=t && f(t)∉C) -> f(s)∉C`.
The definition groups the two memberships together, followed by order and
nonmembership. The output is the original accessibility prefix condition.

- `arc-terminal-prefix`: X=f, Y=C. Arc(f) and
  `image(f)∩C ⊆ {f(1)}` imply `curveOutsidePrefix(f,C)`.
- `concat-boundary-prefix`: X=(f,g), Y=C. Prefix(f,C) and image(g)⊆C imply
  Prefix(concat(f,g),C). No continuity, arc or joining hypothesis is needed.
- `subarc-contained`: X=f, Y=(a,b). Unit membership of a,b implies
  image(subarc(f,(a,b)))⊆image(f), regardless of orientation or whether a=b.
- `arc-follow-boundary`: X=(E,A), Y=(C,x). Both E,A are arcs; image(A)⊆C;
  E(1),x∈image(A); and image(E)∩C⊆{E(1)}. Produces an arc h with
  h(0)=E(0), h(1)=x, image(h)∩C⊆image(A), and Prefix(h,C).
  It handles E(1)=x without constructing a degenerate boundary subarc.
- `jordan-curve-access`: X=(f,A), Y=(t,p), exactly as in
  [ArcComplement.md](ArcComplement.md#accessibility-contract-and-finite-construction).
  This existing challenge still spells out the prefix binder rather than using
  the new named predicate. Its statement has not changed.

[Accessibility.md](Accessibility.md) records the complete assembly and
[Current.md](Current.md) the checked costs. First contact need not be proved
interior to A: the image and single-contact facts suffice for the extension.

## Two-collar trimming (3.3)

`arcCollarDataC(f,((S,U),(T,V)))` assumes an arc, closed S,T, open U,V,
U⊆S and V⊆T, f(0)∈U and f(1)∈V. Its closed terminal half avoids S,
and its closed initial half avoids T. The cutoff is h=1/2.

`arcTrimParametersC` returns `(s,t)`, with
s=unitReverse(firstContactParameter(reversedCurve(f),S)) and
t=firstContactParameter(f,T). `arcTrimmedMiddleC` is subarc(f,(s,t)).
`arc-trimmed-middle` proves `arcTrimmedPropertiesC`:

- real s,t and 0<s<h<t<1;
- f(s)∈S\U and f(t)∈T\V;
- the middle is an arc with compact, connected image;
- its endpoints are f(s),f(t), its image is imageOn(f,[s,t]), contained in image(f);
- its intersections with S and T are exactly {f(s)} and {f(t)}.

`first-contact-open-boundary`, with X=f,Y=(S,U), proves that the incoming
first-contact arc ends outside U when U is open and contained in the closed
target S. It uses the existing endpoint-deleted arc closure theorem.
`square-neighborhood` supplies the closed/open collar premises at a typed
complex center with positive real radius.

`k33-trimmed-middles` constructs r and the corresponding named function family
from the original embedding alone. Its contract retains all `k33VertexCollarsC`
facts. The nine balanced per-edge records contain the trimming predicate,
family evaluation equation, and four nonincident-collar disjointness facts.
The last balanced group contains three contact inequalities at each of the six
vertices. Keep `k33TrimmedMiddlesC` registered as a folded operator when
introducing/eliminating its existential radius; unfolding it at a binder
boundary duplicates the entire nine-edge contract.


## Square-boundary coordinates (3.4)

Definitions live in `definitions/jordan/square-boundary.c`; proofs are in
`prover/jordan/square-boundary.c` and its topic includes.

- `rectangleBoundaryLoopC((a,b),(c,d))`: clamped bottom/right/top/left loop,
  equal quarter durations. `rectangle-boundary-simple` and
  `rectangle-boundary-image` assume four real endpoints and strict span bounds.
- `squareBoundaryLoopC(p,r)`: same traversal on the square centered at p with
  half-width r. `squareBoundaryC(p,r)` is closed square minus open square.
  `square-boundary-loop` assumes `p in complexes`, `real(r)`, `0<r`, and returns
  `simpleClosedCurve(loop) && curveImage(loop)=boundary`.
- `squareBoundaryParameterC((p,r),z)`: unique preimage in `halfUnitInterval`.
  `square-boundary-coordinates` needs the same validity guard and boundary
  membership; its result contains membership of the selected parameter, the
  value equation, and universal uniqueness among all half-open parameters.
  The selector uses choice over a singleton, not a four-way inverse formula.
- `square-boundary-radius` uses X=(p,r), Y=z and the boundary-membership guard.
  `square-boundary-value-radius` uses X=(p,r), Y=t and t in the closed unit
  interval. Both conclude exact sup distance r from p.
- `square-boundary-ports` is unconditional and gives the three unit-square
  midpoint values at 1/8, 3/8, 5/8, using canonical rational constants.
- `closed-curve-half-parameter` applies to any simple closed curve and an image
  point, returning a half-open preimage. It folds `halfUnitInterval` while
  introducing the witness, avoiding expansion into the real-set construction.

The 3.5 connectors use B=`squareBoundaryLoopC(0,1)` and these unique parameters; the
parameter order is the counterclockwise order starting at the bottom-left
corner. The unit seam remains explicit. No trig or arbitrary-circle interface
is involved. Geometry of arbitrary centers/radii is already proved through the
square family; the variable-radius algebra is supplied by the following interface.

`topology_real_weak_ball_bound(x,c,r,low,high)` transports the guarded inequalities
`c-r<=x<=c+r` to `abs(x-c)<=r`. Prepare real additive group/order laws before
opening local folding scopes, as in the radius theorem. The new rational API
`rational_number_not_le_zero` exposes the calculator's existing exact positivity
proof for a fraction with positive natural numerator and denominator.


## Square-annulus connectors (3.5)

Statements: [annulus.c](../../definitions/jordan/annulus.c). Proof dispatcher:
[annulus.c](annulus.c), with metric, parameter, continuity and connector proofs
in separate includes. No Jordan or K3,3 theorem is used here.

Let G=(p,r), E=(u,s), B=`squareBoundaryLoopC(0,1)`, h=1/2.
`annulusConnectorValidC(G,E)` means p∈complexes, real r>0, and u,s∈[0,1).
`planeSimilarityC((p,a),z)` has coordinates
`(Re(p)+a*Re(z), Im(p)+a*Im(z))`.
`annulusRadiusR(r,t)` evaluates `segmentParameter(r*h,r)` at t.
`annulusConnectorC(G,E)` is the clamped pointwise similarity of that radius
curve and `composeCurve(B,segmentParameter(u,s))`.

- `annulus-radius-formula`: real r,t imply R(r,t)=r*(1+t)*h.
- `annulus-connector-radius`: X=(G,E), Y=t. Validity and t∈[0,1]
  imply d(H(t),p)=R(r,t).
- `annulus-connector-endpoints`: X=G,Y=E. Validity implies
  H(0)=similarity((p,r*h),B(u)) and H(1)=similarity(G,B(s)).
- `annulus-connector-injective` and `annulus-connector-arc`: X=G,Y=E.
  Validity gives injectivity on [0,1] and the globally continuous arc contract.
- `annulus-connector-interior`: X=(G,E),Y=t. Validity, t∈[0,1] and
  0<t<1 imply r*h<d(H(t),p)<r.
- `square-annulus-connectors`: X=G,Y=(E,E'). Validity of both connectors,
  u<u' and s<s' imply disjointness of their **whole unit-interval images**.
  The proof compares independent times; it does not assume equal parameters.

The single-time reduction (`an_same_time`) is shared between injectivity and
trace disjointness. Equality of points gives equality of radii, and injectivity
of `segmentParameter(r*h,r)` gives equality of times. Positive homothety
injectivity then gives equal B-values. Half-open boundary injectivity and
`segment-parameter-ordered` finish the contradiction.

Reusable analytic laws:

- `plane-similarity-distance` / `plane-similarity-radius`: exact nonnegative
  homogeneity of the sup metric. `plane-similarity-injective` concludes equality
  of normalized complex inputs for positive scale.
- `plane-similarity-mixed-bound`: X=((p,a),b),Y=(z,w) bounds the changed
  similarity distance by `abs(a-b)*d(z,0)+abs(b)*d(z,w)`.
- `scaledCurveC((p,F),G)` is a function graph on the reals; evaluation and map
  laws are named. `continuous-scaled-unit-curve` needs continuous real F,
  continuous complex G, and d(G(t),0)<=1 for every real t. Its epsilon proof
  is prepared once; connector continuity only applies it.
- `unit-square-global-radius` extends the unit-square radius law to all real
  parameters via clamping. `segment-half-range` and `segment-parameter-ordered`
  supply the half-open range and ordered interpolation facts.

Keep similarity, connector, radius and the square loop folded. At the
continuous-clamp boundary a saved substitution recipe may expose the scaled
curve's function graph: unfold just `scaledCurveC` to align that boundary, then
restore the fold. For an arithmetic result's normalization use the operation
closure equation directly, rather than making the general typed normalizer
rediscover its body. Endpoint preparation deliberately does not build square
simplicity or the metric lemmas.

Run `make check-jordan-annulus` for every law in fresh, continuation and reuse
modes, with independent checking. The next consumer is the three-arm fan:
radial prefixes can only meet connectors at their inner endpoints, and the
ordered connectors are already pairwise disjoint.

## Square three-arm fan (3.6)

`square-three-arm-fan` takes `X=(p,r)` and `Y=(z0,(z1,z2))`. Its hypotheses
are exactly: p is complex, r is real and positive, and the three zi are distinct
members of `squareBoundaryC(p,r)`. There is **no ordering hypothesis** on zi.
It returns `(E0,(E1,E2))`, with `Ei=(ui,si)`, in the original contact order:
`annulusConnectorC(X,Ei)(1)=zi`. Thus the returned inner-port assignment carries
the inverse permutation; callers need not sort their incident edges again.

For each Ei, `squareFanArmC(X,Ei)` provides:

- valid half-open inner and outer parameters;
- the prefix `P=squareSpokeC(X,ui)`, with q=P(1), is axial and has exactly
  `axisTraceC(p,q)` as its image;
- the connector H is an arc and H(0)=q;
- `squareFanTraceC(X,Ei)=curveImage(P) ∪ curveImage(H)` contains p;
- every trace point lies in the closed square, and any trace point on its
  boundary equals H(1).

`squareFanC` collects the three arm records and `squareFanSeparatedC` for
all three pairs. The latter says every common trace point equals p; combined
with the recorded center memberships this is intersection **exactly** {p}.
The final contact equations and the elementary image-membership introduction
also give boundary intersection exactly {zi}. The theorem returns the two
pieces separately; it does not impose an unnecessary global parametrization.

The construction uses the fixed inner angles 1/8, 3/8, 5/8, matching ordered
outer parameters, then relabels the checked arm records. Geometry is proved only
once in `ordered-square-fan`. Its three prefixes point down, right, and up.
`square-port-frame` records both their exact unit-square coordinates and their
half-open membership/order. `square-spoke-axes` identifies their traces with
actual axial segments, rather than just an enclosing box.

Further reusable interfaces:

- `closed-square-metric` and `open-square-metric` are unconditional **kernel
  equalities**: membership is complex membership plus the corresponding weak
  or strict sup-distance bound. Negative or untyped radii need no special case.
- `plane-similarity-surjective` gives the explicit inverse coordinate map for
  a positive scale; `scaled-square-coordinates` selects half-open parameters
  of arbitrary contacts relative to the unit-square loop. No pair-eta rule
  is used for arbitrary geometry data.
- `annulus-trace-radial` gives r/2 ≤ distance ≤ r for every connector trace
  point; equality at either bound forces the corresponding endpoint.
- `square-spoke-trace-ray` gives distance ≤ r/2 and an exact positive-homothety
  ray equation. `square-spokes-meet` and `spoke-connector-contact` derive the
  necessary intersections without repeating coordinate cases.
- `curve-image-extensionality` turns agreement at every unit-interval
  parameter into equality of curve images; no continuity hypothesis is needed.

For 3.7, instantiate the fan at each vertex using its three trimmed contacts.
Use the returned records in those original labels. The positive radial gap and
`spoke-connector-contact` separate prefixes from all the other pieces. Keep the
named fan/trace predicates folded while transporting an entire arm record;
only open the specific contract being consumed.

## Straight-ended network (3.7)

`k33-straight-ended-network` proves
`k33EmbeddingC(X,F) => exists W. k33StraightNetworkC(X,(F,W))`.
Here `W=(r,fanTuple6)` holds the common positive collar radius and six labelled
fans. A fan tuple is right-nested, with its last item as the final tail; each
fan is the three-record tuple `(E0,(E1,E2))` from 3.6. The original vertex lists
and edge function remain unchanged. `k33-fan-assignment` proves this shared
choice before the incidence table is assembled.

`definitions/jordan/network.h` exposes `JordanNetworkTerms` and
`jordan_network_terms(state,X,F,r,fans,&view)`. This is a pure term constructor,
not a theorem or an assertion about its inputs. Use it to avoid duplicating
projection layouts. Its nine edges are ordered `e=3*i+j`, with label `(i,j)`
in `3 × 3`. Spoke `k=2*e+side` belongs to vertex `i` when `side=0`, and vertex
`3+j` otherwise. Local fan slots are respectively `j` and `i`.

For each spoke, the view gives its axial prefix curve, inner port (prefix at 1),
connector, one-edge vertex-list walk, and the corresponding traces. For each
edge it gives the retained original trimmed curve and
`middle[e] = connectorTrace[2*e] ∪ (trimTrace[e] ∪ connectorTrace[2*e+1])`.
`k33NetworkMiddlesC(X,(F,W))` is an actual function graph with domain `3 × 3`;
all nine evaluation equations are part of the checked contract.

The balanced conjunction in `k33StraightNetworkC` has 434 top-level leaves,
in this order (some leaves themselves bundle related facts):

- Fan assignment, then function/domain of the middle family.
- Nine middle evaluations with compactness, connectedness and both port memberships.
- Eighteen spokes: rectilinear, length 1, exact start/end, trace equal to the
  axial prefix image, and port different from its vertex.
- 36 disjointness facts for unordered distinct middle pairs.
- 54 vertex exclusions from the middles.
- 162 middle/spoke facts: 18 exact singleton intersections at own ports,
  and 144 disjointness facts for other edges' spokes.
- 153 unordered spoke-pair facts: 18 exact singleton intersections at shared
  vertices, and 135 disjointness facts for distinct vertices.

The generic `square-fan-arm-geometry` consumer exposes prefix containment in
the open square; connector containment in the closed square, center exclusion,
compactness and connectedness; port memberships; and the singleton bound on
prefix/connector intersection. It avoids reopening connector analysis at each
of the eighteen arms. Pairwise leaf disjointness is cached within assembly;
the general set recipes `set_disjoint_union`, `set_singleton_upper_equal`, and
`set_disjoint_point` handle the repeated set reasoning.

For 3.8, use the middle family plus each middle's forbidden set consisting of
all vertices and all *other* edges' spokes. Own-spoke contacts are intentional.
No stronger claim that a three-piece middle is a globally parametrized simple
arc is required for the corridor argument.

## Disjoint open corridors (3.8)

`metricTubeC(A,r)` is the indexed union of the open radius-r balls centered
at the points of A. It is open for every A and r, and is `metricNearC` to A
with bound r. If A is a subset of C and r is positive, it contains A.
These are the three `metric-tube-*` laws.

`finite-compact-corridors` takes a finite set P of pair records, each satisfying
`compactDisjointPairC(p)` (both projected sets compact and disjoint). It returns
one positive real r for which every p in P satisfies `metricCorridorPairC(p,r)`:

- Both tubes are open and contain their respective source sets.
- The two tubes are disjoint.

There is no nonemptiness requirement on P or its source sets. Only the two
projections of a record matter; the generic theorem does not assume pair eta.
To use this for a finite indexed family and per-index forbidden sets, form
constraints for each distinct middle pair and each middle/forbidden pair.
Finite images and unions prove that the constraint set is finite. Forbidden
unions can instead be supplied as their constituent constraints, avoiding
unnecessary compact-union proofs. The chosen r works for all constraints.

`k33-disjoint-corridors` assumes only `k33EmbeddingC(X,F)` and supplies a paired
witness `(W,rho)` satisfying `k33CorridorsC(X,((F,W),rho))`. Here W is exactly
the network witness of 3.7. `k33CorridorFamilyC` is a function on `3 × 3`,
sending an edge label to the rho-tube around its middle. Its definition uses
`functionGraph`, and its function/domain and nine evaluation equations are
proved. The 246 top-level conjunction leaves of `k33CorridorsC` are:

1. The original straight-ended network, and positivity/reality of rho.
2. The corridor function and its domain.
3. Nine evaluations, each bundled with openness, containment of the whole
   middle, and membership of both inner ports.
4. The 36 pairwise corridor-disjointness facts.
5. The 54 vertex exclusions.
6. The 144 exclusions of spokes belonging to other edges.

The proof builds 234 compact separation constraints (36 + 54 + 144). Vertices
are supplied as singleton compact sets. Spoke compactness is taken from their
already proved axial trace equations. The general theorem supplies one radius;
shrinking from a forbidden tube to its contained source gives the final
exclusions. The scalar geometric argument is not repeated for each constraint.

For 3.9, obtain the two inner ports in the same open-set component from their
membership in a connected middle contained in its corridor. Keep own spokes
exempt from the exclusions: they meet their middle at the intended inner port.
The corridor need not itself be connected. Apply rectilinear joining in that
component, then concatenate the protected spokes.

`set_all_singleton` and `set_all_union` in `prover/sets/algebra.h` are reusable
quantified-predicate introduction recipes over finite literal sets. Their
predicate argument is a binder body. The singleton rule's premise is rounded
`let(a,P)`; use `fol_evaluate` to connect it to a concrete predicate instance.
They avoid repeating forall-introduction proofs at every node of a finite
constraint tree.

## Rectilinear realization (3.9)

`connected-subset-rectilinear-joined` takes X=(M,U), Y=(p,q). From open U,
connected M, M⊆U and p,q∈M it gives `rectilinearJoinedC(Y,U)`. The existing
rectilinear-component theorem suffices; continuous path joining is unnecessary.

`protected-rectilinear-joining` takes X=(a,b), Y=(M,U), with valid outward walks
a,b and their ends in connected M⊆open U. It supplies a valid walk from start(a)
to start(b) whose trace is contained in trace(a)∪(U∪trace(b)). This is a general
walk lemma; the spokes need not be one-edge or disjoint.

`k33-rectilinear-realization` takes only `k33EmbeddingC(X,F)` and supplies a
family satisfying the existing `rectilinearK33C(X,G)`. G is a function with domain
3×3. Its nine walks have the original labelled endpoints. For distinct edges,
the intersection of their traces is contained in the intersection of their two
endpoint sets. Walks may contain loops and meet their own spokes again.

The proof keeps the single corridor witness from 3.8. It stores nine joining
results and 36 unordered contact bounds, obtains the reverse bounds by
commutativity, and proves the quantified index contracts by cases on membership
in 3. Arbitrary paired objects are never identified with their projections.
The next consumer must refine all walks on a single shared coordinate grid,
then simplify them with endpoints and trace containment preserved.

Reusable set recipes added in `prover/sets/algebra.h` are
`set_singleton_subset_member`, `set_intersection_monotone`,
`set_intersection_union_bound`, and `set_disjoint_intersection_subset`. These
produce implications; the last works for any target, including the empty set.

## Common-grid realization (3.10)

`walk-family-simple-grid-refinement` takes a set X of walks. Its premise is
`finite(X)` and validity of every member. For every old walk in X it supplies a
vertex-simple walk with the same endpoints, trace contained in the old trace,
and edges satisfying `gridEdgeC` for the **single** grid
`coordinateGridC(walkFamilyVertices(X))`. The collection may be empty. Reduction
preserves this edge predicate and never selects a replacement grid.

`k33-grid-realization` assumes only `k33EmbeddingC(X,F)` and supplies
`gridK33C(X,(G,W))`. G has two finite sets of real coordinates; W is a function
on 3×3. Every walk is vertex-simple, uses G's edges, and retains its prescribed
original endpoints. Distinct-edge trace intersections are contained in the
intersection of their endpoint sets. This is exactly the premise of
`grid-k33-family-obstruction`, with no further geometric hypotheses to prove.
The six distinct endpoints are retained; the consumer can use
`walk-distinct-endpoints-nonzero` as before.

`grid-realization.inc` shares the finite function-table and quantified-incidence
machinery in `rectilinear-realization.inc`. The optional grid field chooses the
simple-walk/edge-predicate version of the same proof. `em_literal` builds a
balanced finite literal family with a supplied predicate; it is shared with
corridor construction. All table cases use kernel-proved finite membership and
equalities, never host-language equality of arbitrary objects.

The corrected `walk-family-vertices-member` proof uses image(Y), not image(p1 Y):
a walk is a bare vertex list. Fresh tests of the family refinement theorem
exercise this migration fix.

## Continuous K3,3 obstruction (3.11)

`continuous-k33-obstruction` proves `k33EmbeddingC(X,F) => false`, with no
extra realization or separation assumptions. It retains the original embedding
contract: six distinct labelled complex vertices, an arc family on 3×3 with
the prescribed endpoints, and the full distinct-edge trace-contact bounds.

Use `topology_implication("continuous-k33-obstruction", vertices, family, facts)`
after constructing that embedding. Step 4 must establish the complete
`k33EmbeddingC` contract for each hypothetical failure of Jordan separation;
nonplanarity alone does not produce those embeddings. The final builder lives
in `prover/jordan/embeddings.c` and composes the checked grid-realization and
grid-family obstruction through one existential witness.

## Closed-target arc surgery (4.1)

Statements: `definitions/jordan/arc-surgery.c`; proofs:
`prover/jordan/arc-surgery.c`. These use one universe for the existing real and
complex sets, with no additional axioms.

- `arcTargetContactsC(J,(K,L))` means J is an arc, J(0) is in K, J(1) is in L,
  and its intersections with K,L are exactly `{J(0)}`, `{J(1)}`.
- `arcBetweenTargetsC(H,(K,L))` is the explicit nested restriction
  `reverse(firstContactArc(reverse(firstContactArc(H,L)),K))`.
- `arc-trim-closed-targets`: H is an arc, K,L are closed, H(0) belongs to K,
  H(1) belongs to L, and `disjoint(image(H) intersect K,L)`. The defined
  `arcBetweenTargetsC` satisfies the contact contract and has trace in image(H).
- `arc-between-closed-targets`: replace the endpoint hypotheses by H meeting
  both K and L. Obtain a paired witness `(a,b)` of distinct unit parameters
  with H(a) in K, H(b) in L. The construction is applied to `subarcC(H,(a,b))`;
  the conclusion retains the parameters, exact contact contract and containment
  in the original H. Nested parametrizations remain explicit; no flattening law
  is required by this interface.
- `arc-follow-boundary-contained`: the old boundary-following hypotheses and
  conclusions, plus trace containment in the union of the two input traces.
  Its witness body is `(oldBody, containment)`. The old theorem follows by
  projection, preserving its original statement and consumer layout.
- `two-arcs-join`, arguments X=F,Y=G: two arcs with meeting traces and
  `F(0) != G(1)` yield `exists J. arc(J) && ((J(0)=F(0) && J(1)=G(1)) &&
  subset(image(J),union(image(F),image(G))))`. No assumption excludes overlaps
  or requires F(0) outside G. Reverse input arcs to select other outer endpoints.

For step 4.2 use the two-arc theorem after cutting the protected arm. It does
not preserve the old branching point; its guarantee is endpoint preservation
and trace containment, which are the properties needed for star surgery.

## Protected-arm surgery (4.2)

`threeArcArmsC` is a unary predicate on the triple `(H0,(H1,H2))`: each
component is an arc, all start at H0(0), and each trace avoids the two other
arcs' final endpoints. No disjointness of their interiors is assumed.

- `arc-split-interior`, X=H,Y=t: assume H is an arc, t belongs to the unit
  interval, and t differs from 0 and 1. For A=`subarcC(H,(t,0))` and
  B=`subarcC(H,(t,1))`, conclude
  `(arc(A) && arc(B)) && (endpoints && (containments && (avoidances && contact)))`.
  Endpoints are paired `(A(0)=H(t) && A(1)=H(0))` and
  `(B(0)=H(t) && B(1)=H(1))`; both traces are contained in H;
  H(1) is absent from A and H(0) from B; their intersection is `{H(t)}`.
  These are explicit restrictions, with no choice of a replacement arc.
- `two-arcs-recenter`, X=(F,G),Y=c: assume two arcs start together, each
  avoids the other's leaf, c belongs to image(F), and c differs from F(0),F(1).
  Return a single existential pair (A,B) of arcs starting at c, ending at
  F(1),G(1), contained in `image(F) union image(G)`, and still avoiding the
  other leaf. Witness layout is `arcs && (starts && (ends && (subsets && avoids)))`,
  with each field a pair of claims. The conclusion's common interface is used
  even in the old-center case of the next theorem; that case proves it directly
  without attempting to discharge this theorem's interior-point premise.
- `three-arcs-protected-arm`, X=H0,Y=(H1,H2): assume
  `threeArcArmsC((X,Y))`. Return one existential triple J=(J0,(J1,J2)), with
  `threeArcArmsC(J)`, the original labelled leaves, all three traces contained
  in the original union, and both intersections J0∩J1, J0∩J2 equal `{J0(0)}`.
  The center may change; J1∩J2 is not restricted yet. Witness fields are
  `valid && (ends && (subsets && contacts))`; triple fields use `(a,(b,c))`.

Proofs are in `prover/jordan/arc-star.inc`, sharing the checked arc-surgery
helpers. The splitting statement is in `definitions/jordan/arc-surgery.c`;
recentring and the three-arm predicate/result are in `star-surgery.c`.
For 4.3, split an appropriate arm at its last contact with the other; reuse the
protected intersections and the explicit split's containment/avoidance facts.

## Disjoint three-arm stars (4.3)

Definition and statements: `definitions/jordan/star-surgery.c`; proofs:
`prover/jordan/arc-disjoint-star.inc` (included by `arc-surgery.c`).

`threeArcStarC` is unary on `(J0,(J1,J2))`. It means each Ji is an arc, all
start at p=J0(0), p differs from all three leaves Ji(1), and each pair of
traces intersects exactly in `{p}`. Its body has layout
`arcs && (starts && (distincts && contacts))`, with triple fields
`(a,(b,c))`. Starts are `(J1(0)=p,J2(0)=p)`; contacts are ordered 01,02,12.
Do not confuse this predicate with the weaker `threeArcArmsC`: the latter
permits arbitrary overlapping traces and explicitly excludes the other leaves.

- `arc-endpoints-distinct`, X=H: `arc(H) => H(0) != H(1)`.
- `protected-arcs-disjoint-star`, X=H0,Y=(H1,H2): assume
  `threeArcArmsC((X,Y))` and the 01,02 intersections equal `{H0(0)}`.
  Obtain one existential triple J satisfying the star predicate, ending at
  the original labelled leaves, with all traces in the original trace union.
- `three-arcs-disjoint-star`: same conclusion with only `threeArcArmsC((X,Y))`
  as premise. The witness body is `star && (ends && subsets)`; both triple
  fields use `(a,(b,c))`. No original center is prescribed.

The proof first protects arm 0, then retains the tail of arm 1 after its last
contact c with arm 2. If c is the old center, retain arms 0 and 2. Otherwise,
split arm 2 at c, append its backward part to arm 0, and retain its forward
part. Intersection bounds use only the two protected contacts and the exact
split contact; endpoint membership upgrades bounds to equality.

Opaque pair is not assumed surjective: a witness t is not globally identified
with `(p0(t),p1(t))`. The composition unfolds/refolds `threeArcArmsC`, whose
body uses only those projections, to transport that particular predicate.
Normalize raw versus folded trace-union views before exact guarded application.
For 4.4 use the star predicate and containment directly, without reopening
last-contact parametrizations.

## Six stars and a labelled embedding (4.4)

Definitions: `definitions/jordan/six-stars.c`; proof:
`prover/jordan/six-stars.inc`, included by `embeddings.c`.
`three-arc-star-arms` is in the existing star-surgery statement/proof modules.

- `three-arc-star-arms`, unary X: `threeArcStarC(X) => threeArcArmsC(X)`.
  It exposes the six other-leaf exclusions; exact contacts plus the explicit
  center/leaf inequalities discharge them without inspecting parametrizations.
- `sixArcStarsC(X,Y)` is a binary input predicate. X=(A0,(A1,A2)) and
  Y=(B0,(B1,B2)); each Ai and Bj is another triple. A_ij starts at a_i;
  B_ji starts at b_j; both end at q_ij. All 18 components are arcs. The nine
  q_ij are distinct. Distinct row triples have disjoint traces, as do distinct
  column triples. A_ij and B_lk are disjoint unless i=k and j=l, in which
  case their intersection is exactly `{q_ij}`. Internal overlaps are allowed.
  The body is a balanced conjunction of 210 explicit facts: 30 arc/start
  facts, 9 matched endpoints, 36 junction inequalities, 54 same-side
  disjointness facts, and 81 cross-side contact/disjointness facts.
- `six-stars-k33-embedding`: `sixArcStarsC(X,Y) => exists Z.
  k33EmbeddingC(p0(Z),p1(Z))`. Here p0(Z) is the pair of new vertex lists,
  and p1(Z) is the edge family on `3 × 3`. This is the existing embedding
  contract and can immediately be consumed by `continuous-k33-obstruction`.
  No assumption keeps the original centers fixed.

The extracted star's entire trace union may contain several original arms.
First prove original row-union/column-union intersection bounds `{q_ij}`;
then use the extracted arms' other-leaf exclusions to remove all nonmatching
contacts. Same-side exclusions follow directly from containment. To separate
opposite-side centers, choose a row arm aimed at a different column. Its
trace is disjoint from the chosen column arm and contains the row center.

The finite incidence assembler in `rectilinear-realization.inc` now selects
arc versus walk validity, endpoints and trace through small accessors, and
accepts a constructed vertex pair instead of only X. Existing walk paths keep
their original representation. The 3-valued index enumeration and all four
coordinate incidence quantification are shared; pair eta is never assumed.

## Boundary cuts and access windows (4.5)

`closed-curve-cut-points`: X=f, Y=(p,q). From simpleClosedCurve(f),
p,q in curveImage(f), p != q, obtain W=(a,b) with
arcDecompositionC(curveImage(f),W), a(0)=p and a(1)=q. The decomposition
already includes b(0)=q, b(1)=p, exact trace union, and endpoint intersection.

`closedCurveWindowsC(f)` (unary) is the triple (a0,(a1,a2)) of the ordinary
restrictions on [1/8,1/4], [3/8,1/2], [5/8,3/4]. The theorem
`closed-curve-three-windows` gives
`threeBoundaryWindowsC(curveImage(f), closedCurveWindowsC(f))`.
The binary predicate has X=boundary set, Y=arc triple. Its conjunction layout:

- Interior parameter: h=ratDiv(1,2) is in [0,1], h != 0 and h != 1.
- Three window records (w0,(w1,w2)), each `arc(a) && (image(a) subset X && a(h) in image(a))`.
- Pairwise trace disjointness, in order (01,(02,12)).
- Pairwise mark inequality, in the same order.

The last two records are paired, and the full layout is
`interior && (windows && (disjoint && distinct))`.
Use the fixed h directly for `jordan-curve-access`; there is no need to compute
its corresponding original-curve parameter. The outside points/nonjoining
premises of accessibility remain obligations of milestone 4.6.

Definitions: `definitions/jordan/boundary-windows.[ch]`.
Proofs: `prover/jordan/boundary-windows.inc`, included by complementary-arcs.c
to reuse its half-open parameter selector. `subarc_ordered_image` is shared in
`subarc-internal.h` and returns the guarded exact image of an increasing restriction.

## Nine access arcs and intersections (4.6)

Definitions are in `definitions/jordan/access-family.[ch]`; proofs in
`prover/jordan/access-family.inc` (included by accessibility.c).

`threeComplementPointsC(Q, P)` uses P=(p0,(p1,p2)). Its six balanced conjunction
leaves are p0,p1,p2 in complement(Q), followed by non-path-joining of pairs
01,02,12 in that complement. Nonjoining implies the required point inequalities
by path reflexivity; it also excludes arc joining by `arc-joined-path-joined`.

`boundaryAccessC((Q,(p,(S,b))), e)` is
`arc(e) && ((e(0)=p && e(1)=b) && (image(e) intersect Q subset S && curveOutsidePrefix(e,Q)))`.
The named prefix law is retained; no single-contact condition is added.

`three-component-access-family`: X=f, Y=P. From
`simpleClosedCurve(f) && threeComplementPointsC(curveImage(f),P)`, obtain one
witness E=(row0,(row1,row2)), each row=(e0,(e1,e2)), satisfying
`threeComponentAccessC((f,P),E)`.

The family predicate is a balanced conjunction of 66 leaves:

1. simpleClosedCurve(f), threeComplementPointsC(Q,P), threeBoundaryWindowsC(Q,W),
   where Q=curveImage(f), W=closedCurveWindowsC(f).
2. Nine boundaryAccessC records in row-major order, with window image S_j,
   mark b_j=W_j(ratDiv(1,2)), and start p_i.
3. For e<d in row-major numbering with different rows, the 27 bounds
   `image(E_e) intersect image(E_d) subset Q`.
4. For e<d with different columns, the 27 facts
   `disjoint(image(E_e) intersect image(E_d),Q)`.

No function-table encoding is needed for this fixed 3-by-3 family. The actual
arc witnesses and their parameterization remain available for 4.7/4.8.
Use set commutativity when the pair order is reversed.

`curve-outside-prefix-joined`: X=(f,Q), Y=p. Given continuity, the outside-prefix
property, p in image(f) and p in complement(Q), concludes pathJoinedC((f(0),p),
complement(Q)). It works for continuous curves, without requiring injectivity.

`outside-prefix-separated`: X=(f,g), Y=Q. Given both curves continuous, both
outside-prefix laws and nonjoining of their starts in complement(Q), concludes
`image(f) intersect image(g) subset Q`.

The general set recipe `set_intersection_bounds_disjoint(A,B,Q,S,T)` has premise
`((A intersect Q subset S) && (B intersect Q subset T)) && disjoint(S,T)` and
conclusion `disjoint(A intersect B,Q)`. It lives in `prover/sets/algebra.[ch]`.

## Private terminal tails (4.7)

Definitions: `definitions/jordan/terminal-tails.[ch]`. General proof:
`last-contact.inc`, included by first-contact.c. Nine-tail proof:
`private-terminal-tails.inc`, included by accessibility.c.

`lastContactParameter(E,K) = unitReverse(firstContactParameter(reversedCurve(E),K))`.
`lastContactArc(E,K) = subarc(E,(lastContactParameter(E,K),1))` **by definition**.
The theorem `last-contact-restriction` assumes
`arc(E) && (closed(K) && (E(1) notin K && not disjoint(image(E),K)))`
and concludes `terminalContactC(E,K)`. With t=lastContactParameter(E,K),
T=lastContactArc(E,K), u=E(t), the predicate's exact conjunction layout is:

```
(t in unitInterval && t < 1) &&
(arc(T) &&
 ((T(0)=u && T(1)=E(1)) &&
  (u in K && (image(T) subset image(E) && image(T) intersect K = singleton(u)))))
```

`privateTerminalTailC((E,K),Q)` is
`terminalContactC(E,K) && E(lastContactParameter(E,K)) in complement(Q)`.
The theorem `access-private-terminal-tails` has the single premise
`threeComponentAccessC(X,Y)` and concludes `accessPrivateTerminalTailsC(X,Y)`.
It preserves X=(f,P), Y=(row0,(row1,row2)), Q=image(f). The conclusion is:

```
threeComponentAccessC(X,Y) && balancedAnd(nine privateTerminalTailC records)
```

Records are row-major. For column j (zero-based), K is exactly
`union(image(E_i,((j+1)%3)), image(E_i,((j+2)%3)))` with this operand order.
Here `E_i,j` denotes the j-th arc of the i-th row, not function application.
The conjunction splits n leaves into n/2 and n-n/2 recursively, as in 4.6.
All parameters and tails are explicit defined terms; there are no new choice
witnesses to extract. Use the actual original t and the suffix definition in
4.8, rather than replacing them with trace containment.

The proof first combines column separation into
`disjoint(image(E) intersect K,Q)`, using set distributivity. Compactness of the
other two images makes K closed. Their common start proves E meets K, and the
boundary endpoint is excluded by the combined separation. After applying the
general theorem, its exact contact and containment prove u is outside Q.
Image typing is obtained from compactness once per arc.

## Private junctions and six stars (4.8)

Definitions: `definitions/jordan/access-splitting.[ch]`. Proofs:
`access-outside.inc` (first-contact.c), `private-access-split.inc` and
`access-six-stars.inc` (accessibility.c).

`arc-outside-after`: X=E, Y=(t,Q). From
`arc(E) && (t in unitInterval && (t<1 && (closed(Q) && (E(t) notin Q && E(1) in Q))))`,
obtain v with `v in unitInterval && ((t<v && v<1) && E(v) notin Q)`.
The proof uses an interior point of the first-contact restriction of
subarc(E,(t,1)); its preimage recovers v in the original interval, and
injectivity excludes v=t. The boundary endpoint excludes v=1.

`private-access-split`: X=(E,K), Y=Q. Its premise is
`arc(E) && (curveOutsidePrefix(E,Q) && (closed(Q) && (E(1) in Q && privateTerminalTailC((E,K),Q))))`.
It returns v in unitInterval, lastContactParameter(E,K)<v<1, and
`privateAccessSplitC((E,v),(K,Q))`.

Write A=reversedCurve(subarc(E,(v,0))), B=reversedCurve(subarc(E,(v,1))),
p=E(v). The split record is exactly:

```
(arc(A) && arc(B)) &&
(((A(0)=E(0) && A(1)=p) && (B(0)=E(1) && B(1)=p)) &&
 ((image(A) subset image(E) && image(B) subset image(E)) &&
  ((disjoint(image(A),Q) && disjoint(image(B),K)) &&
   image(A) intersect image(B) = singleton(p))))
```

The stored original parameter is used to prove the suffix is contained in the
private tail and omits its starting contact. The prefix uses the outside-prefix
law. Reversal only changes orientation; its exact image law transports the
existing `arc-split-interior` result.

`three-component-six-stars`: X=(f,P), Y=E. Its sole premise is
`threeComponentAccessC(X,Y)`. It returns one pair (A,B) with `sixArcStarsC(A,B)`,
using the **unchanged** 4.4 consumer predicate. A contains row triples of initial
arcs; B contains column triples of terminal arcs, so B_j,i corresponds to A_i,j.
Their ends agree. All nine ends are distinct. Every pair of arms in different
row stars is disjoint, every pair in different column stars is disjoint, and
cross-side arms are disjoint except for the matching singleton endpoint.
Thus 4.9 can eliminate the witness and apply `six-stars-k33-embedding` directly.

General set-library recipes added for the intersection table:

- `set_intersection_bound_disjoint(A,B,Q)`: if A∩B⊆Q and A is disjoint from Q,
  then A and B are disjoint.
- `set_separated_intersection_disjoint(A,B,Q)`: the same conclusion from A∩B⊆Q
  and disjoint(A∩B,Q).
- `set_restricted_intersection_disjoint(A,B,C,D,Q)`: packages A⊆C, B⊆D,
  C∩D⊆Q and disjoint(A,Q) into disjoint(A,B).
- `set_disjoint_members_distinct(A,B,p,q)`: disjoint sets have unequal members.

`subarc_selected_image` exposes the existing oriented interval-image calculation
through `subarc-internal.h`; arc surgery and access splitting now share it.

## Continuous-curve upper bound (4.9)

`jordan-at-most-two-components` is defined in `definitions/jordan/separation.c`
and proved in `prover/jordan/separation.inc` (included by accessibility.c).
Its complete statement is:

```
simpleClosedCurve(X) => atMostTwoPathComponentsC(complement(curveImage(X)))
```

It reuses the existing unary predicate, whose one quantifier ranges over
w=((p,q),r). Given (p in O && q in O) && r in O, the conclusion is
`pathJoinedC((p,q),O) || (pathJoinedC((p,r),O) || pathJoinedC((q,r),O))`.
There is no distinctness premise: nonjoining supplies all needed inequalities
inside the already proved access-family theorem.

Under the negation of that disjunction, repackage the actual projections as
P=(p,(q,r)); do not assume pair eta on the arbitrary quantified object w.
The six balanced leaves of `threeComplementPointsC(curveImage(X),P)` follow
from the three memberships and De Morgan's law. Then use, in order:

1. `three-component-access-family(X,P)` and eliminate its family witness E.
2. `three-component-six-stars((X,P),E)` and eliminate its pair of star triples.
3. `six-stars-k33-embedding(A,B)` and eliminate its (vertices,arc-family) witness.
4. `continuous-k33-obstruction(vertices,arc-family)` to obtain false.

All geometric predicates stay folded. Discharge the negated joining disjunction,
eliminate double negation and close the existing quantified upper-bound body.
The output supplies only the upper bound; the lower-bound branch must still
prove that the complement is disconnected before the full JCT assembly.


## Attained coordinate extrema (4.10)

`closed-curve-coordinate-extrema`:
`simpleClosedCurve(f) => exists w. coordinateExtremaC(curveImage(f),w)`.
The stronger `curve-coordinate-extrema` needs only `continuousRC(f)`.
The record is **((xmin point,xmax point),(ymin point,ymax point))**. Its points
belong to the image; their relevant coordinates bound every image point.
This records actual attainment, not a loose rectangle. The extrema can coincide;
4.11 must prove strict spans using simplicity. The statement does not depend on
upper-bound separation or accessibility.

Useful general interfaces:

- `continuous-dominated`: `continuousRC(f)` plus `mapRC(g)` and
  `forall real s,t. distance(g(s),g(t)) <= distance(f(s),f(t))`
  imply `continuousRC(g)`.
- The four `continuous-*-coordinate` laws yield `continuousRR` for the real,
  imaginary and negated coordinate graphs. Each graph has domain all reals.
- `compact-real-minimum`: compact nonempty S subset reals has
  `leastReal(realSetMinimum(S),S)`. No separately supplied lower bound is needed.
- `real-curve-minimum`: `continuousRR(f)` implies
  `leastReal(realSetMinimum(curveImage(f)),curveImage(f))`.

The general proof lives in `prover/topology/coordinate-extrema.inc`; statement
and observation-graph builders are in `definitions/jordan/coordinate-extrema.c`.
Signed observations share minimum reasoning; negation reverses the order for
maxima. The minimum proof obtains -r directly from a containing ball, avoiding
an unnecessary interval-construction layer.


## Positive coordinate spans (4.11)

`closed-curve-positive-span`: X=f, Y=an extrema record. From
`simpleClosedCurve(f) && coordinateExtremaC(curveImage(f),Y)`, conclude
`Re(Y00)<Re(Y01) && Im(Y10)<Im(Y11)`. It applies to every such record, so use
4.10 for existence and this theorem for strictness. The proof uses the ordinary
and wrapped subarcs between 0 and 1/2; it does not select extremum preimages.

Reusable interfaces:

- `{right,left,upper,lower}-halfplane-open` are unconditional openness theorems
  for the named coordinate half-planes. They expose the previously internal
  metric-neighborhood argument as stored facts.
- `connected-{real,imag}-intermediate`: X=S, Y=(c,(p,q)). Premise:
  `connectedC(S) && (real(c) && ((p∈S && q∈S) &&
  (coord(p)<c && c<coord(q))))`. Conclusion:
  `existsAnd (z. z∈S) (z. coord(z)=c)`. No curve or compactness premise.
- `arc-decomposition-not-horizontal`: X=S, Y=(D,c).
  `arcDecompositionC(S,D) && all z∈S. Im(z)=c` implies false.
  `arc-decomposition-not-vertical` has the analogous real-coordinate statement.
  The constant c need not be separately assumed real.

`definitions/jordan/coordinate-span.c` contains these contracts.
`prover/topology/coordinate-intermediate.inc` proves the general IVT and
half-plane laws; `prover/jordan/coordinate-span.inc` proves nonflatness and the
span result. Both coordinate variants share C proof builders. They reuse
actual-real antisymmetry/strictness and the existing midpoint law, rather than
expanding real arithmetic or duplicating sign cases.

At the IVT entry, explicitly align the supplied `connectedC(X)` fact to its
canonical unary node before opening its definition. The statement may retain
an explicit diagonal application from definition construction; node equality
must be proved, not assumed. The continuation and fresh runs check this case.


## Outer crosscut (4.12)

`closed-curve-outer-crosscut`, X=f, assumes only `simpleClosedCurve(f)` and
returns `existsAnd (w. coordinateExtremaC(curveImage(f),p0(w)))
(w. outerCrosscutC((curveImage(f),p0(w)),p1(w)))`.
The witness is **(extrema record, crosscut arc)**, not two curves.

`outerCrosscutC((Q,E),J)` is conjoined as follows:

- `arcC(J)`;
- `((J(0)∈Q && J(1)∈Q) &&
  (Im(J(0))=Im(E11) && Im(J(1))=Im(E10)))`;
- `(image(J) intersect Q = upair(J(0),J(1)))`;
- `all p∈image(J). ((Im(p)=Im(E11) || Im(p)=Im(E10)) || Re(E01)<Re(p))`.

The actual binary conjunction tree is `arc && (ends && (contact && location))`.
J runs **top to bottom**. The usual extrema record E is
`((xmin point,xmax point),(ymin point,ymax point))`. The equality for the whole
intersection supplies both endpoint-only avoidance and endpoint attainment.
The coordinate bound is the one needed to separate this arc from the middle
horizontal crosscut in 4.13.

The more general `closed-set-outer-crosscut`, X=Q,Y=E, assumes
`closedC(Q) && (coordinateExtremaC(Q,E) && Im(E10)<Im(E11))` and returns
`exists J. outerCrosscutC((Q,E),J)`. No connectedness or horizontal strictness.

The construction uses R=xmax+1 and the original extreme-height attaining
points only as destinations for incoming horizontal segments. First contact
with Q supplies the true contacts. Reverse the top incoming arm, join it to
the descending vertical segment at R, and join to the bottom incoming arm.
Two applications of `two-arcs-join` preserve endpoints and containment. This
avoids unnecessary pairwise-intersection bookkeeping; the precise segment
parametrization is not promised or needed by the contract.

Definitions: `definitions/jordan/outer-crosscut.[ch]`. Proof:
`prover/jordan/outer-crosscut.c`, compiled separately and dispatched through
`topology_outer_crosscut_derivation`. Its helpers retain only temporary
applications; the two public results are named library theorems.

## Two disjoint crosscuts (4.13)

`closed-curve-two-crosscuts` has only `simpleClosedCurve(f)` as its premise.
Its witness is **(E, ((A,B),(J,D)))**, with E an attained coordinate record
of Q=curveImage(f), and `twoCrosscutsC((Q,E),((A,B),(J,D)))`:

- `outerCrosscutC((Q,E),J)`, so J goes from top to bottom.
- `arcDecompositionC(Q,(A,B))`; A goes from J(0) to J(1), B in the
  opposite direction. In particular their union is Q and their intersection
  is exactly the two endpoints of J.
- `arcTargetContactsC(D,(image(A),image(B)))`; D goes from its single
  contact with A to its single contact with B.
- `image(D) intersect Q = {D(0),D(1)}` explicitly.
- Neither endpoint of D belongs to `{J(0),J(1)}`. Together with the
  preceding membership this puts them in the endpoint-deleted traces of A,B.
- D is contained in the horizontal segment from xmin to xmax at
  `(ymin+ymax)/2` and its trace is disjoint from J's trace.

The definition is in `definitions/jordan/two-crosscuts.[ch]`; the proof is in
`prover/jordan/two-crosscuts.c`. The existential record does not assert pair eta
for arbitrary objects: use its projections, or a checked reconstruction, when
applying a statement to a constructed tuple. B retains its opposite orientation;
consumers must account for that when splitting at D(1).

The proof applies `closed-curve-cut-points` at the endpoints of J, uses
`connected-imag-intermediate` on A,B, and invokes `arc-between-closed-targets`
on the horizontal segment. Its target-disjointness hypothesis follows from the
exact A/B overlap and the strict midpoint inequalities. Set distributivity
combines the two singleton contacts into the displayed contact with Q. The
horizontal segment itself is disjoint from J by the outer coordinate bounds.
No connected-complement or separation hypothesis is used.

## Joining the crosscuts and five-arc data (4.14)

`crosscutJoinC((Q,(D,J)),K)` retains these facts:

- `arcTargetContactsC(K,(image(D),image(J)))`: K is an arc, K(0) belongs
  to D, K(1) belongs to J, and those are the only respective contacts.
- `image(K) subset cpxComplement(Q)`; thus the entire new arc avoids Q.
- K(0) is not an endpoint of D; K(1) is not an endpoint of J.

`disjoint-crosscuts-join`, X=Q,Y=(D,J), produces such a K assuming the
complement of Q is open and connected, D and J are disjoint arcs, and each
meets Q in exactly its two endpoints. Q need not be a simple closed curve.
It obtains an interior point of each crosscut, joins them in the complement
by `open-connected-arc-joined`, then uses `arc-trim-closed-targets` directly.
The endpoints already lie in the targets, so the more general surgery theorem
with separately chosen restriction parameters is unnecessary. Containment in
the complement proves the new contacts are interior to the original crosscuts.

`fiveArcsC((Q,E),(data,K))` combines `twoCrosscutsC((Q,E),data)` with this
joining contract, where **data=((A,B),(J,D))**. It preserves every fact from
4.13. The complete existential witness in `connected-complement-five-arcs`
is **(E, (((A,B),(J,D)),K))**. That theorem assumes
`simpleClosedCurve(f) && connectedC(cpxComplement(curveImage(f)))`, and retains
`coordinateExtremaC(curveImage(f),E)` along with the five-arc predicate.

For the K3,3 consumer, the six labelled points are:

| Label | Expression |
|---|---|
| v_top | J(0)=A(0)=B(1) |
| v_bottom | J(1)=A(1)=B(0) |
| w1 | D(0), an interior point of A |
| w2 | D(1), an interior point of B |
| x1 | K(0), an interior point of D |
| x2 | K(1), an interior point of J |

K goes from x1 to x2; J and A go from top to bottom, B from bottom to top.
The names E (extrema record) and K (joining arc) here avoid the reference's
ambiguous reuse of E for the fifth arc. These are actual parametrized arcs,
not only trace sets. The source is `definitions/jordan/five-arcs.[ch]` and
`prover/jordan/five-arcs.c`. No disconnectedness conclusion has yet been drawn.

## Five arcs to K3,3 and disconnectedness (4.15)

`five-arcs-k33-embedding`, X=(Q,E), Y=(((A,B),(J,D)),K), proves
`fiveArcsC(X,Y) => exists b. k33EmbeddingC(p0(b),p1(b))`.
The witness contains the two three-element vertex lists and the nine-edge
function graph on 3×3. Every list value, graph value and incidence statement is
proved; no host-language incidence check substitutes for a kernel theorem.

The bipartition is **(top,bottom,x1) | (w1,w2,x2)**, where top=J(0),
bottom=J(1), w1=D(0), w2=D(1), x1=K(0), x2=K(1). The four applications of
`arc-split-interior` produce outward halves, from the marked point to each
original endpoint. Write F0/F1 for those halves and rev for reversal:

| Edge source | w1 | w2 | x2 |
|---|---|---|---|
| top | rev(A0) | rev(B1) | rev(J0) |
| bottom | rev(A1) | rev(B0) | rev(J1) |
| x1 | D0 | D1 | K |

A is split at w1, B at w2, J at x2 and D at x1. B has the opposite original
orientation from A,J. The split theorem gives arc validity, endpoints,
containment, omission of the opposite original endpoint, and exact singleton
intersection of the two halves. Each interior parameter is chosen once and its
value equation is reused for both halves.

Ten parent intersection bounds are proved once. A/B/J meet only among top and
bottom; D meets A at w1, B at w2 and misses J; K misses A,B and meets D at x1,
J at x2. For each of the 36 distinct edge pairs, containment reduces the contact
to one of these bounds (or a same-parent split intersection). Opposite-endpoint
exclusion removes every candidate that is not a common endpoint. This yields
the full embedding contract's endpoint-pair intersection bound.

`prover/jordan/embedding-assembly.h` exposes the checked finite-family assembler
`topology_k33_assemble`. Supply six typed distinct points, nine oriented arcs,
and the 36 intersection bounds, all under the same guard. It uses the existing
list/index-family implementation shared with six-star and rectilinear proofs.
It returns the actual kernel proof of `k33EmbeddingC(vertices,family)` and both
symbols. Only the vertex-list builder was factored out of the six-star code;
that original theorem was also freshly rebuilt and independently checked.

`jordan-complement-disconnected` proves
`simpleClosedCurve(f) => not(connectedC(cpxComplement(curveImage(f))))`.
Assuming complement connectedness supplies the five arcs by 4.14; the new
embedding theorem and `continuous-k33-obstruction` give the contradiction.
This does not yet assert exactly two components. Step 4.16 still has to combine
it with the upper bound and produce the exact `twoPathComponentsC` witness.

## Exact two path components (4.16)

`two-path-components-from-bounds` is general plane topology:

```
subset(S, complexes) && (!connectedC(S) && atMostTwoPathComponentsC(S))
  => exists p. twoPathComponentsC(S,p)
```

The plane-subset premise is essential because `connectedC` includes typing.
Negate the paired universal clause of `pathConnectedC`: otherwise
`path-connected` contradicts disconnectedness. Its choice witness w gives
p=p0(w), q=p1(w) in S and not pathJoinedC(w,S). The checked definition of
pathJoinedC converts this last predicate to pathJoinedC(pair(p,q),S);
it does not assert pair eta for w. Instantiate the upper bound at ((p,q),z)
to get the covering disjunction for every z in S. Fold the existing
`twoPathComponentsC` definition and introduce its existential.

`jordan-two-path-components` specializes this to S=cpxComplement(curveImage(f))
under only `simpleClosedCurve(f)`, using `jordan-complement-disconnected`,
`jordan-at-most-two-components` and the selection subset law. Its conclusion
is exactly the existential premise of `jordan-from-path-components`; there
are no additional nonemptiness, accessibility or coverage assumptions.
The definitions and proof are in the two `component-count.c` modules.

The next step is to conjoin simplicity with this witness and apply
`jordan-from-path-components` to the unchanged `jordan-curve` challenge.

## Final Jordan assembly (step 5)

The unchanged `jordan-curve` challenge is now proved. Under its premise
`simpleClosedCurve(f)`, apply `jordan-two-path-components`, conjoin the witness
with that same simplicity fact, and apply `jordan-from-path-components`.
The conclusion is exactly
`exists p. twoComponentsC(cpxComplement(curveImage(f)),p)`.

`twoComponentsC` asserts that the two sets are open, connected, nonempty,
disjoint, and have union equal to the complement. No additional premise is
introduced. The final callback is `jordan_curve` in
`prover/topology/component-count.c`. Its two named dependencies are the
witness producer and the component converter; it does not unfold geometry.
The converter's simplicity extraction uses a checked alias alignment so it
works both in a loaded theory and after fresh prerequisite preparation.
