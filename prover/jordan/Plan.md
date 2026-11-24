# Current Jordan proof plan

## Target and current boundary

**The original `jordan-curve` challenge is proved** (2026-11-19), with no
additional axioms or changes to its statement. Steps 0–5 passed independent
checking, including fresh construction from one-universe axioms and saved
result reuse. See [Current.md](Current.md) for the final certificate, costs,
and reproduction commands.

Walks use bare nonempty vertex lists. The grid, arc/accessibility, continuous
nonplanarity and arbitrary-curve separation developments supply the two
path-component witness; the existing topology consumer completes the theorem.

The proved `jordan-curve` challenge uses the original axioms. Curves
are set graphs, globally continuous from the reals to complexes, with matching
values at 0 and 1 and injectivity on the half-open unit interval. The plane uses
the sup metric, so its balls are open squares. Read the exact definition in
`definitions/jordan/concepts.c`; the printer is a presentation of that definition.

Parity is constant along paths in a grid polygon's complement. Every grid
polygon now supplies an upward cyclic edge and a strictly interior height;
the local parity witnesses therefore give two points in distinct complementary
components and prove the complement disconnected. The reusable open-set lemmas
provide nonemptiness, connectedness, openness, and disjointness of these components.

**Grid Jordan is proved:** `grid-polygon-jordan` passed fresh construction,
continuation and reuse, with independent certificate checking
(`build/proof-dev/grid-jordan-verified/report.json`). The arbitrary-curve
approximation/separation argument and final assembly are also complete. See [History.md](History.md) for costs.

The arc branch has completed milestones **2.1–2.14**. `arc-neighborhood-chain`
constructs the finite family graph and common grid from any arc and two outside
points, proving connectivity, overlap, non-neighbor separation, exteriority and
filled coverage. Fresh, continuation, reuse and independent checking pass.
The common avoiding exterior, complement path-joining and complement
connectedness are now checked. Ordinary and wrapped subarc constructors have
proved endpoints, images and simplicity, with an endpoint-deletion interface.
An arbitrary selected boundary arc now has an actual complementary arc with
exact union, intersection and reversed endpoints. First-contact restriction
against an arbitrary closed target is also checked, including positive first
parameter and strict earlier avoidance. Reference accessibility is checked: the
constructed arc reaches the selected point and stays on the boundary after its
first contact. Steps 3–5 now complete the full Jordan theorem.
See [Current.md](Current.md) and [ArcMilestones.md](ArcMilestones.md).

## Dependency route

“Implemented support” below means existing lemma builders and recorded targeted
checks, not a claim that the entire current suite passed. Historical checks and
measurements are archived in [History.md](History.md). New evidence belongs in
`tools/proof-dev.py` reports with the exact input-state hash.

| Obligation | Status / interface |
|---|---|
| 1. Plane metric, open sets, relative openness | Implemented support in `prover/topology/` |
| 2. Connected intervals and continuous images | Implemented support |
| 3. Compactness, uniform continuity, positive separation | Implemented support |
| 4. Paths, reversal, concatenation and components | Implemented support |
| 5. Open connected subsets admit rectilinear paths | Implemented support |
| 6. Finite grid refinement and simple grid walks | Implemented support |
| 7. Cyclic polygon edges, traces and local isolation | Implemented support |
| 8. Finite cell catalog and unique unbounded component | Implemented support; not an exactly-two-components theorem |
| 9. Finite crossing sets and parity; horizontal-motion invariance | Implemented support |
| 10. Vertical edge changes as endpoint XOR differences | `ray-crossing-endpoint-change` implemented |
| 11. Finite-sequence parity telescoping and cyclic cancellation | Proved, including the polygon crossing-index correspondence |
| 12. Vertical-motion and rectilinear-path parity invariance | Proved, including continuous paths and path components |
| 13. Polygon complement has exactly two components | Proved: global upper bound and exact grid target independently checked |
| 14. Arc nonseparation, finite graph approximation and the K3,3 obstruction | Grid K3,3, arc nonseparation and reference accessibility proved; continuous graph approximation remains |
| 15. Both complementary components are connected and nonempty | Global arbitrary-curve obligation remains |
| 16. Assemble and independently check `jordan-curve` | Not proved |

## Grid separation and upper bound completed

1. **Proved:** a nontrivial simple grid cycle cannot have constant height.
   An attained minimum horizontal coordinate has two incident edges. If all
   heights were equal, both use the same grid neighbor, contradicting simple
   cyclic-edge uniqueness and distinct endpoints.
2. **Proved:** a finite cyclic sequence with nonincreasing steps is constant.
   The generic finite-order theorem needs no graph validity assumptions; it
   compares normalized real values. Polygon heights are already real.
3. **Proved:** every grid polygon has an upward edge. Reconstruct its endpoints,
   choose a strictly interior real height, and apply the local separation
   theorems. The final results require only `gridPolygonC X Y`.
4. **Proved locally:** simple cyclic edges have unique first and last endpoints;
   every polygon vertex has exactly two incident edge indices. Any other edge
   through that vertex is omitted. For four cells around a grid vertex, omission
   of the other two radial sides preserves the unordered component pair at the
   selected sides. Both straight configurations and all four turns are checked.

### Completed grid integration

The complete argument and exact consumer contracts are in
[GridArgument.md](GridArgument.md); [grid-plan.json](grid-plan.json) tracks their
connection to the target. The [interface table](Interfaces.md#finite-to-topological-interfaces)
records the existing hypotheses, outputs, and missing conversions. Run:

```sh
python3 tools/proof-plan.py prover/jordan/grid-plan.json
```

The final builder now applies the proved `grid-polygon-at-most-two` to the
conditional consumers `two-path-components-from-bound` and
`grid-polygon-jordan-from-bound`. The exact original target is checked; no
additional framing premise remains in it.

The upper bound has two substantial geometric contracts:

1. **Common boundary pair — checked:** `framed-grid-common-boundary-pair`
   defines the midpoint-based label and supplies one unordered pair for all
   indices in ordSucc(length), including the closing edge. Its proof uses the
   two-cell characterizations, framed vertex stars, six local transitions, and
   finite-sequence constancy. Fresh/continuation/reuse and independent checking:
   `build/proof-dev/grid-contract-a-final/report.json`.
2. **Boundary reachability — checked:** `framed-grid-boundary-reachability`
   proves every complementary component belongs to a polygon edge label. It
   preserves the original exterior witness, inclusion and cell cover. The new
   `framed-grid-exterior-boundary-label` walks from the left frame toward any
   upward polygon edge; the first occupied side labels that same exterior
   component. No extreme-edge construction is needed.
   Fresh/continuation/reuse and independent checking:
   `build/proof-dev/exterior-reachability-final/report.json`.

**Contract C — checked:** `component-pair-upper-bound` handles the generic
component argument, and one shared nested-frame adapter prepares A+B.
`grid-polygon-at-most-two` discharges framing, completing `grid-polygon-jordan`.
The arbitrary-curve challenge remains later work.

`open-separated-components` supplies nonemptiness, openness, connectedness,
disjointness, and inequality of the two path components. In an open ambient set,
the existing `connected-subset-component` theorem also gives their connected
maximality. `open-separated-disconnected` packages the contradiction with ambient
connectedness. Together with the upper bound, these now give the grid
complement a covering pair of components.

The segment-to-path assembly is complete in `path-parity.c`: the first two
layers handle aligned edges and finite walks; the reachability and component
wrappers use existing topology interfaces. The zero-edge case is included by
the finite-sequence theorem without another case split.

The completed vertical argument permits passing vertex heights, including
horizontal runs: their two endpoint contributions agree when the motion avoids
the edge. The endpoint gap is `(old,new]`. It does not rely on a claim that each
individual vertex flips two vertical crossing indicators.

## Remaining route to the full JCT

Use the conversational numbering consistently: **step 0 is grid Jordan;
steps 1 and 2 are grid K3,3 and arcs/accessibility. These are complete.**
Step 3 is now complete. Steps 4–5 remain. This replaces the older six-package
numbering (old packages 4–6 are now steps 3–5).

| Step | Required mathematical output | Status |
|---|---|---|
| 0. Grid Jordan | Exactly two components for a simple grid polygon. | Complete; unchanged target independently checked. |
| 1. Grid K3,3 obstruction | Grid theta/K3,3 cannot have the specified disjoint attachments. | Complete, including the original six-cycle/chords adapter. |
| 2. Simple arcs and accessibility | Arc complement connected; access to a selected boundary subarc, allowing boundary-following after first contact. | Complete through 2.14. See [ArcMilestones.md](ArcMilestones.md). |
| 3. Continuous K3,3 obstruction | Construct a grid realization of a continuous K3,3 embedding, preserving labelled incidence and disjointness; contradict step 1. | **Complete through 3.11; continuous nonplanarity independently checked.** Detailed stretches 3.1–3.11 in [EmbeddingMilestones.md](EmbeddingMilestones.md). |
| 4. Arbitrary-curve separation | From either a connected complement or at least three components construct a continuous K3,3 embedding, then apply step 3. | **Complete through 4.16: upper bound, disconnectedness, and exact two-path-component witness checked.** See [SeparationMilestones.md](SeparationMilestones.md). |
| 5. Exact Jordan challenge | Apply `jordan-from-path-components` to the exact witness supplied by 4.16 and check `jordan-curve`. | **Complete: unchanged `jordan-curve` independently checked from fresh axioms, continuation and saved reuse.** |

The route follows Thomassen/Hales; see [Research.md](Research.md) and the
[reference source](https://github.com/jrh13/hol-light/blob/master/Jordan/jordan_curve_theorem.ml).
Step 3 uses square collars and a local three-arm replacement, then disjoint
compact middle neighborhoods, existing rectilinear joining, common-grid
refinement and loop removal. It transfers nonplanarity; it does not claim that
uniform approximation preserves complementary components or faces.

The labelled embedding interfaces and grid-family obstruction (**3.1**) and
vertex collars (**3.2**) and their nine trimmed middles (**3.3**) are checked.
Square-boundary coordinates (**3.4**) and ordered annulus connectors (**3.5**)
and the labelled local three-arm replacement (**3.6**) are checked. The six
fans and nine trimmed middles now form a simultaneous straight-ended network
(**3.7**), including every intersection and avoidance invariant. Simultaneous
disjoint open corridors (**3.8**) now contain the middles and exclude all
vertices and all other edges' spokes. The complete labelled rectilinear
realization (**3.9**) is now checked, retaining the original six vertices. The
checked **3.10** refinement places all nine simple walks on one common
finite grid. Applying the grid-family obstruction closes **3.11: continuous
nonplanarity**. Step 4 now excludes both failure cases of arbitrary-curve
separation and supplies the exact two-component witness. Step 5 applies the
consumer and completes the original challenge.

```sh
python3 tools/proof-plan.py prover/jordan/embedding-plan.json
```

Step 4 follows the reference's two branches. Milestones 4.1–4.4 prepare closed
arc restriction and disjoint-star extraction; 4.5–4.9 exclude three complementary
components using accessibility. Milestones 4.10–4.15 construct the five-arc
obstruction to connected complement. Milestone 4.16 supplies the exact
`twoPathComponentsC` witness for step 5. All sixteen milestones are checked;
step 5 applies the existing component consumer to the unchanged original challenge.
See [the detailed contracts](SeparationMilestones.md).

```sh
python3 tools/proof-plan.py prover/jordan/separation-plan.json
```

The older `crossing-plan.json` records an alternative local-sector route.
`polygon-crossing-obstruction` is not required for this plan. Reuse the stronger
checked `three-arcs-grid-connected-obstruction` directly, avoiding an unnecessary
six-cycle/attachment-index conversion for the new family representation.

Completion still means the original `jordan-curve` statement independently checks
from the intended axioms, with fresh, continuation and saved-result reuse runs.
Measure each completed consumer; a helper count or milestone count is not a
percentage estimate of the remaining work.

## Development gates

### Completed grid K3,3 argument: three paths, without a face theory

The checked grid implementation follows the user's A1/A2/A3, B1/B2/B3
argument. Here “theta” only abbreviates three simple paths P1, P2, P3 from
A1 to A2, pairwise intersecting exactly at those endpoints, with Bi in the
interior of Pi. It does not call for a graph datatype or a library of grid
faces. Keep the existing `grid-k33-obstruction` statement unchanged.

The useful intermediate theorem is **three-path separating-cycle**:

> For every z outside P1 union P2 union P3, some cycle Cjk = Pj union Pk
> separates z from Bi, where {i,j,k} = {1,2,3}.

“Separates” means that the two points belong to different components of the
cycle complement. There is no need to define the three faces of the whole
configuration, prove their exact boundaries, or classify all embeddings.
This statement is now checked as `three-arcs-grid-separation`, retaining the
three cycle witnesses and their trace/edge equations.

The proof work, in dependency order:

1. **Form the three cycles using the existing bridge.** Use walks for path
   concatenation and marked points; use edge families for unions and crossing
   parity. Reuse grid Jordan for each cycle. In the current six-cycle/chords
   challenge, label A1=a, A2=c, A3=e and B1=b, B2=d, B3=f. Construct the
   three paths through b, d, f from boundary pieces and the a-d and c-f
   chords. Check the wrapped boundary piece explicitly. Keep this adapter
   local to the K3,3 proof unless another consumer actually needs it.
   The path-level construction is now implemented: `three-arcs-grid-polygons`
   takes three vertex-simple grid arcs of at least two edges, with common
   endpoints and endpoint-only trace intersections. It constructs all three
   cycles with exact trace and edge-family equations. The stronger
   `three-arcs-grid-separators` additionally proves finiteness, disjoint edge
   families, the third arc's crosscut property and the two trace containments.
   These are consequences of path assumptions, not additional geometric
   hypotheses. The six-cycle/chord-to-three-arcs adapter is now checked.
2. **Compare the cycles relative to z, without an inner/outer classification.**
   The reference uses `trap_odd_cell` and `outer_segment_even`; the present
   route instead assumes all three paths are on z's respective sides and
   derives a contradiction. Choose q with opposite parity to z for C12.
   Its component V avoids the third path, using
   `grid-crosscut-opposite-component`. Hence V also avoids C13 and C23.
   An edge midpoint on each of the first two paths adheres to V and is on
   z's side of the appropriate other cycle. `polygon-component-trap` then
   places V in z's components of BOTH other cycle complements. This uses
   `polygon-edge-component-closure` and the general `closure-component`
   theorem. It works for actual points, including grid-line points.
3. **Finish the comparison by parity cancellation.** At every point the
   three cycle parities xor to zero: each path's edge contribution occurs
   twice. This is proved for geometric edge families by
   `edge-parity-three-paths`; `polygon-edge-parity` proves equality with
   the already established traversal parity. At q the first parity differs
   from z's, while the two component containments force the others to agree:
   contradiction. The combined theorem `three-cycle-crosscut-obstruction`
   is checked. It has explicit hypotheses for the edge-family equations,
   trace containments, crosscut side and two midpoint memberships. These
   are now established by `three-arcs-grid-separation` for arbitrary qualifying
   arms. The checked `grid-k33-three-arcs` supplies those arms from the original six-cycle assumptions.
4. **Close K3,3 immediately.** Set z=A3. The edge from A3 to the selected Bi
   is a connected path disjoint from Cjk, contradicting separation. Its
   interior avoids the three-path configuration and its endpoint Bi avoids
   Cjk by the original embedding assumptions. Use the existing connected-set
   component law; no new graph API is needed for this application.

The geometric consumer is now checked: `three-arcs-grid-separation` discharges
all side/midpoint assumptions of the comparison, and
`three-arcs-grid-connected-obstruction` supplies the final contradiction from
three connected attachments. See Current.md for fresh and continuation costs.

The integration is complete. `grid-k33-three-arcs` proves all properties of
its explicit slices, concatenations, reversed chord and closing edge. Ordered
prefix/slice intersection and slice-vertex bounds handle the boundary contacts;
`one-edge-grid-walk` handles the closing edge. The cases a=0 and f=n are retained,
so zero-length prefix or suffix slices do not introduce hidden assumptions.
The unchanged `grid-k33-obstruction` applies this adapter and the connected
three-arm obstruction. It passed fresh construction, continuation, saved-result
reuse and independent checking in `build/proof-dev/k33-verified`.
See Current.md for the statement scope, costs and retained checkpoint.

The active obligation ledger is `theta-plan.json`. Endpoint-closure lemmas
are not dependencies of this route.
The earlier `crossing-plan.json` describes the previous
alternating-crosscut/local-sector route. Do not treat both
routes as mandatory prerequisites or implement both in parallel. Existing
checked results remain available, but there is no reason to finish an unused
local-sector interface merely because work was previously spent on it.

The persistent library outputs should be the separating-cycle theorem and
the component/parity lemmas actually required by its proof. K3,3-specific
relabeling and term rearrangements can remain local proof recipes. Defer
exact face counts, cyclic face boundaries, Euler's formula, general graph
embeddings, and arbitrary continuous theta separation until a real consumer
requires them.

For the later continuous proof, transfer **nonplanarity** through the finite
embedding-to-grid construction. The reference's `planar_graph_rectagonal`
preserves graph isomorphism, not the complement of a prescribed drawing;
it does not lift grid face statements automatically. Continuous three-path
separation can later be proved from continuous JCT, but cannot be used
circularly to establish that JCT here. See the
[reference source](https://github.com/jrh13/hol-light/blob/master/Jordan/jordan_curve_theorem.ml).

Measure the completed separating-cycle and K3,3 consumers, separating loaded
library preparation from new work. Fresh, continuation, reuse and independent
checks remain required. A list of new helpers is not a completed milestone.

Before opening another large branch, write its whole mathematical argument and
identify its input and output theorem statements. Check that the downstream
argument uses exactly those interfaces; do not add milestones just to increase
the challenge count. In particular, validate the polygon-to-curve argument
before treating it as a routine consequence of polygon parity.

For each completed branch:

- Run checked continuation while debugging; then fresh, saved, and reuse checks.
- Record prerequisite state, generated/exported steps, bytes, wall/CPU time.
- Attribute shared library preparation separately from applications where it is
  measured; otherwise label the number inclusive of preparation.
- Inspect the costly phases with `--profile`; optimize structural detours before
  broadening caches or adding alternate representations.
- Keep this plan current. Put numerical run records in JSON, not duplicate logs
  in both README and plan. An implemented catalog entry is not a verification gate.

The latest list/finiteness consolidation passed the cardinal regression and
the fresh accessibility chain; see [Consolidation.md](../lists/Consolidation.md)
for measured abstraction costs and the exact checks. Historical failures do not
replace those recorded results.
