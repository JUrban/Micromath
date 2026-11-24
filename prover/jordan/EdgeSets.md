# Walks and geometric edge sets

The checked bridge is in `definitions/jordan/edge-sets.{c,h}` and
`prover/jordan/edge-sets.c`, with the structural converse in
`definitions/jordan/edge-traversal.{c,h}` and `prover/jordan/edge-traversal.c`.
It introduces definitions and kernel-proved laws,
not assumptions. The common grid is still a pair of finite real coordinate
sets; there is no migration to a unit integer grid.

## Representation

An edge is its **closed axis segment as a set of complex points**. An edge
family is a set of those segments. It forgets traversal order, orientation and
multiplicity. Its geometric support is simply `bigunion(E)`.

For a vertex list `w`, put `n = walkLength(w)`:

```
walkEdgeSetC(w) = image(toNat(n), i. axisTraceC(w[i], w[natSucc(i)]))
polygonEdgeSetC(w) = image(natSucc(n), i. polygonEdgeTraceC(w,i))
edgeStarC(E,v) = select(E, e. v in e)
```

The cyclic image includes the closing edge. Both images are finite without a
validity assumption, since their index sets are totalized naturals. Geometric
validity is separate: `polygon-edge-set-typed` proves that every member
of a valid polygon's family is an elementary segment on its specified grid.
The existing `axis-trace-symmetric` supplies orientation independence for
aligned endpoints.

A zero-length walk has an empty edge family and a singleton trace. Accordingly
the unconditional bridge is

```
walkTraceC(w) = singleton(walkStartC(w)) union bigunion(walkEdgeSetC(w)).
```

For valid walks of nonzero length, `nontrivial-walk-edge-set-support` removes
the singleton. For grid polygons, `polygon-edge-set-support` gives
`bigunion(polygonEdgeSetC(w)) = polygonTraceC(w)`.

## Choosing the representation

| Proof task | Interface |
| --- | --- |
| Traversing, reversing or slicing an arc; selecting cyclically ordered attachments | Keep the indexed walk and its existing value/length laws |
| Constructing the auxiliary polygon from two arcs | Reuse `two-arcs-grid-polygon` and `polygon-crosscut-auxiliary` once |
| Passing the resulting separator to geometry | `polygon-crosscut-edge-separator` returns `(E,w)`, with `gridPolygonC(w,G)`, `E = polygonEdgeSetC(w)`, finiteness, exact union support and two complementary components |
| Union of geometric boundaries | `edge-set-support-union`: `bigunion(E union F) = bigunion(E) union bigunion(F)` |
| Local incidence | `edgeStarC`, `edge-star-union`, `grid-edge-set-incidence` |
| Applying the existing grid Jordan theorem | `edge-set-polygon-jordan` with a traversal witness; `structural-edge-set-jordan` with structural edge conditions |
| Reconstructing cyclic order from edges | `grid-edge-cycle-traversal` |
| Forgetting cyclic order while retaining its structural consequences | `polygon-edge-cycle` |
| Connectedness and crossing an obstacle | The existing connected-set/path-component interfaces operate on `bigunion(E)` |

The incidence theorem requires a **grid vertex on the same grid** as the edge.
Under this hypothesis, membership in the closed segment is exactly membership
in the unordered pair of endpoints. Without it, interior points are also in
the segment. `edge-star-union` is unconditional, including overlapping edge
families; the union removes duplicated edges automatically.

The auxiliary edge-separator producer preserves the original crossing
hypotheses. It does not assume the desired separation of the two crosscut
interior points. Its output permits downstream geometry to forget the sliced
concatenation formula, but does not itself prove attachment-side transfer.

## Structural reverse bridge

`gridEdgeCycleC(E,G)` means exactly:

- E is finite and nonempty;
- every member is an elementary closed grid segment on G;
- E is connected through intersecting edges;
- at every incident grid vertex, `edgeStarC(E,v)` is an unordered pair of
  **distinct** edges.

Connectedness is expressed without assuming a traversal: every nonempty
subfamily closed under adjacency within E equals E. Elementary segments on a
common grid can intersect only at a shared grid vertex; this is proved in
`grid-edge-common-vertex`.

The two checked directions are:

```
gridPolygonC(w,G) -> gridEdgeCycleC(polygonEdgeSetC(w),G)
gridEdgeCycleC(E,G) -> exists w. gridPolygonC(w,G) && E = polygonEdgeSetC(w)
```

They are `polygon-edge-cycle` and `grid-edge-cycle-traversal`. Thus a consumer
may supply structural edge conditions instead of an already-constructed walk.
The forward theorem also supplies the complete degree-two and connectedness
properties of the existing polygon edge image.

The converse uses walks only where ordering helps:

1. Choose endpoints of the elementary edges. Their images give a finite vertex
   carrier (`gridEdgeVerticesC`), unlike the generally infinite geometric support.
2. Start a nonzero vertex-simple path. Minimize the cardinality of the unused
   vertices. A fresh neighbor would extend the path and strictly decrease that
   cardinality, so its last vertex has no unvisited neighbor.
3. Degree two supplies an edge other than the last path edge. Its other endpoint
   occurs earlier in the path, before the previous vertex. Slice this suffix and
   close it to obtain a simple polygon whose edges are contained in E.
4. Return to edge sets: its two-edge stars exhaust the corresponding stars of E.
   Hence its edge family is closed under adjacency in E. Connectedness gives
   equality of the two edge families.

Reusable intermediate results include `grid-edge-maximal-path`,
`grid-edge-cycle-contained`, `polygon-star-at-index`, and
`grid-edge-cycle-saturated`. The general `minimum-value` and
`finite-remove-cardinality` lemmas live in the set/cardinality libraries.

`structural-edge-set-jordan` now gives exactly two complementary components
from `gridEdgeCycleC(E,G)`, using the reconstructed traversal and the existing
support equality. It adds no crossing or attachment assumptions.

This is a bridge for elementary grid **cycles** and for the existing walk
support operations. It does not yet reconstruct an open arc from a family with
two degree-one vertices, or handle arbitrary multigraphs. Existing constructed
polygons should retain their witnesses rather than reconstruct them unnecessarily.
The alternating-crosscut/attachment-side theorem remains a separate obligation.

## Verification and cost

All eleven laws passed continuation, fresh construction, saved-theorem reuse,
and independent kernel replay in `build/proof-dev/edge-bridge-final/report.json`.
Reuse costs four exported steps per named law. See `History.md` for the measured
continuation costs; fresh costs include the existing mathematical library.

Fresh verification also exercises grid Jordan after the bridge has prepared
some of its dependencies. This caught and fixed an older boundary consumer
which assumed a containment theorem always expanded its named edge trace.
The generic `bigunion(image(A,F)) = iunion(A,F)` recipe is now retained as a
library theorem, so applications do not rebuild it with large geometric bodies.

```
python3 tests/test-jordan-crosscuts.py --package edge-bridge \
  --report build/proof-dev/edge-bridge-final
```

The 29 structural/endpoint/path laws passed all three modes and independent
checking in `build/proof-dev/edge-traversal-verified/report.json`. Their chained
continuation from the previously checked support bridge totals **163,255
exported steps / 239,220 generated calls / 2,072,752 certificate bytes**. This
includes new helper preparation, but excludes the already-loaded library. It
is a sum of separate incremental certificates, not the size of one merged proof.
Reuse is four exported steps per named law.

The final structural Jordan application uses 29 exported steps once its
prerequisites are loaded. From bare axioms, including arithmetic, topology and
grid Jordan, its proof uses 2,075,686 exported steps (21,027,590 bytes).

```sh
python3 tests/test-jordan-crosscuts.py --package edge-traversal \
  --report build/proof-dev/edge-traversal-verified
```
