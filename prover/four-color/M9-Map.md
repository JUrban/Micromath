# Finite drawn graphs and the conditional four-color theorem

## Euler-planar primal map

The exit theorem `finite-drawn-graph-euler-map` takes a finite simple graph
(G=(V,E)) and its original `planeGraphEmbeddingC` witness (H).
It returns `M=(D,(E_M,(N_M,F_M)))` with these properties.

- `isFiniteMap(M)`, `mapPlain(M)`, and `mapPlanar(M)`.
- (D={(u,v)in V\times V:\{u,v\}in E}) and (E_M(u,v)=(v,u)).
- At every dart (d), the (N_M)-orbit is exactly the subset of (D) with
  first coordinate (d_0). There is a representative for every (vin\bigcup E).
  The orbits of (d) and (E_M(d)) differ.
- The (F_M) successor of (d) has tail (d_1).
- Every component restriction is Euler-planar. The existing
  `component-closed` and `map-restriction-planar` imply this from the
  global equality on the valid map.

The canonical carrier and reversal give witnesses for both dart orientations
of every original edge. The empty map is a witness when (E=\varnothing).
Isolated vertices lie outside `bigunion(E)` and are handled by the coloring.

### Graph connectivity and simple paths

Use graph adjacency ({u,v}in E) as the relation in `listPath`.
A simple vertex word is a nonempty `isList` with an injective graph, image
in (V), and adjacent entries linked by that relation. Its endpoint pair
uses the zero lookup and `listLastOr`. A singleton covers equal endpoints.

Define a vertex component as the least subset of (V) that contains its
root and is closed under adjacent vertices. To prove the path characterization,
show that the endpoints of simple vertex words from the root form a closed
set. At a next vertex already in a word, take the prefix through that
occurrence. Otherwise append the vertex by `list-path-snoc` and
`list-snoc-injective`. In the opposite direction `list-path-closed-range`
puts the entire word in every closed set containing its first entry.
The closure and leastness laws also give symmetry and equality of components,
and show that a union of connected vertex sets with a common vertex is
connected. All these contracts are finitary.

### Finite ears and cycles

Let (K\subsetneq E) be retained, with a nonempty active vertex set
(S=\bigcup K), in the graph on its active vertices. Assume the graph has
at least three vertices and remains connected after each one-vertex deletion.

If an edge in (E\setminus K) has both ends in (S), use the one-edge ear.
Otherwise (S) is proper. Connectivity gives an edge (a w) from (S) to its
complement. Pick (b'\in S\setminus\{a\}), using any edge of (K).
Take the simple path from (w) to (b') in the graph with (a) deleted.
Truncate at the first contact (b\in S) and prepend (a).
This gives a simple ear with endpoints (a,b), internal vertices outside
(S), and no edge in (K). Convert the word to the indices required by
`drawnEar` using its length and its final two indices.

For the initial cycle choose an edge (e) and retain only that edge. Since
the connected graph has at least three vertices, a crossing from the two
endpoints to a third vertex gives an edge outside the retained set. Apply
`drawn-ear-exists` to this singleton. The resulting ear has the two endpoints
of (e), with fresh internal vertices. It has at least two edges, since a
single edge with those endpoints would be (e). Its realized arc meets the
closing arc exactly at the endpoints by the embedding's contact clauses.
Apply `arc-cycle`, `jordan-curve`, and `jordan-common-boundary`.

On the canonical darts of the cycle the node permutation exchanges the
two outgoing darts at each vertex. The face successor (N_M E_M) follows
the cyclic order in each of the two opposite directions. Its only two
orbits carry the same curve trace. Label them by the two supplied Jordan
regions. This proves `drawnFaceWalkStateC` and the initial count
(|\bigcup K|+|F_K|=|K|+2).

### Block assembly and Euler identity

Within a 2-connected graph, choose a retained edge set (K) and
`drawnFaceWalkStateC` with the count (|\bigcup K|+|F_K|=|K|+2),
minimizing the cardinality of (E\setminus K). The cycle gives a witness.
If edges remain, extract an ear, apply `drawn-ear-insertion`, and use the
three count increments to preserve the equality while strictly reducing the
remaining count. All arcs and positions continue to come from (H).

The component of a dart in a primal map is the darts whose tails belong to
the vertex component of that dart's tail. Its preimage under the tail
projection is closed under (E_M,N_M,F_M), because the edge and face steps
go to the head and the node step preserves the tail. Conversely, the
tails of a map component form an adjacency-closed vertex set. The full
node fiber supplies whichever outgoing dart is needed and the edge step
reaches its head. Taking the least closed subset on each side proves the
exact correspondence. A connected active graph with nonempty carrier has
one map component.

The count argument sends each active vertex to its outgoing
fiber and each edge to the fiber of its unordered ends. For each kind of
fiber, the corresponding endpoint label is constant on the orbit and
every label has a representative. Distinct labels give distinct nonempty
fibers. The resulting bijections give (|N_M|=|\bigcup E|) and
(|E_M|=|E|). The finitary `map-plain-edge-count` gives (|D|=2|E|).
Use these counts with the face-state Euler equality to close `mapPlanar`.

For general (E), use strong induction on its cardinality. The embedding
is fixed and the induction ranges over subsets of its edges. A nontrivial
vertex-component partition gives edge blocks with disjoint vertex supports.
Take the disjoint union of their maps and add the Euler equalities. A
connected active graph with at most two vertices has one edge, handled by
`single-drawn-edge-map`. For a connected graph with a cut vertex (c),
use a component of the graph after deleting (c) and its complement.
Each induces a proper edge block with (c) put back. Each block contains
an incident edge at (c), by connectivity of the original graph, and their
vertex supports intersect exactly at (c). Each block is connected because
every component after deletion joins (c). The edge blocks have disjoint
darts, so build their map union. Choose the respective incoming darts
at (c) and apply `face-corner-exchange`. It merges their two node
orbits and their two face orbits, leaving all other orbits intact. The
new node orbit is the union of the two outgoing fibers at (c).
The component count drops from two to one. The two orbit-count drops
match the change of the Euler component term. This finishes the
induction over the fixed drawing.

## Occurrence coning and transport

Construct the dual directly on the carrier `D × 3` with the base-side map
`d ↦ (d,0)`. Its node step cycles the tags in reverse triangle order and
leaves the old dart unchanged. The edge step is the involution of the
triangulation. These two permutations determine the face step by the
checked map product convention.

| Dart | Dual edge | Dual node | Dual face |
|---|---|---|---|
| `(d,0)` | `(E(d),0)` | `(d,2)` | `(E(d),1)` |
| `(d,1)` | `(F(d),2)` | `(d,0)` | `(F(d),0)` |
| `(d,2)` | `(inverseF(d),1)` | `(d,1)` | `(inverseF(d),2)` |

Two dual face steps from tag 0 project to `inverseN`. For a primal node
orbit `A`, its dual face contains `(d,0)` and `(E(d),1)` for every `d` in
`A`. The tag-2 faces are tagged copies of primal face orbits. Prove each
identity by leastness of the respective orbit closures in both directions.
The dual node orbits are single triples. Each dual component projects to
one primal component, with all three tags over each of its darts. Closure
under the dual node and edge steps gives closure under the primal edge
and face steps after projection. The preimage of a primal component is
closed under the displayed steps, including `inverseF`.

The dual has `3|D|` darts, `|E_M| + |D|` edge orbits, `|D|` node orbits,
and `|N_M| + |F_M|` face orbits with the original component count.
Adding `2|D|` to the primal Euler equality proves the dual equality.
Across an edge at tag 0 the original
vertex orbits differ by looplessness. At tags 1 and 2 the two endpoints
are an original vertex and a face center. Thus the dual is bridgeless,
plain, planar and precubic, exactly `mapEligible`. These proofs use
boundary occurrences and allow repeated vertices and bridges in primal
face walks.

A dual face coloring is constant on each of the original vertex orbits
as identified by tag 0, and gives unequal values across the tag-0 edge
pairs. Use an outgoing representative of every active vertex, clamp by
`toColor`, and choose zero on isolates. Construct `functionGraph` over
exactly (V). Its image is contained in the ordinal four and adjacent
vertices differ. The edgeless and empty cases use the same zero rule.
Use the membership minimum of the ordinal palettes admitting such a
function to obtain `chromaticNumber(G) <=i 4`.

## Conditional assembly

The exit statement has antecedent the existing closed nullary
`combinatorialFourColor` proposition and conclusion the exact public
`challenge.fourcolor.four-color.v2` at (G). Choose (H) from
`finitePlanarGraphC`, require the checked map theorem, construct the
eligible dual, apply the assumed combinatorial theorem, and read back
the coloring and chromatic bound. No catalog replay occurs in this
conditional proof. Fresh, continuation and saved-result reuse use the
ordinary one-universe base and both C checkers.
