# Grid Jordan: argument and integration contract

This document specifies the grid argument and its integration contracts.
Contracts A, B and C are checked, including the unchanged final grid target. The executable
integration spine is [grid-integration.c](grid-integration.c); the status ledger
is [grid-plan.json](grid-plan.json). Only kernel certificates checked against the
actual challenges discharge mathematical obligations.

## Exact final boundary

Write `S = cpxComplement(polygonTraceC(w))` and `J(a,b) = pathJoinedC((a,b),S)`.
The existing target is unchanged:

```
gridPolygonC(w,G) => exists (A,B). twoComponentsC(S,(A,B)).
```

The **upper-bound theorem used by that target's implementation** is
`grid-polygon-at-most-two`:

```
gridPolygonC(w,G) => atMostTwoPathComponentsC(S)

atMostTwoPathComponentsC(S) :=
  all ((a,b),z).
    ((a in S && b in S) && z in S) =>
      (J(a,b) || (J(a,z) || J(b,z))).
```

The quantified triple is one paired argument, not nested quantifiers. There is
no openness, connectedness, or nonemptiness hidden in the upper-bound predicate.
In particular it holds for an empty set and does not establish Jordan by itself.

The integration has two proved consumers:

1. `two-path-components-from-bound`: the upper bound plus a,b in S and
   `!J(a,b)` gives `twoPathComponentsC(S,(a,b))`. Instantiate the triple at
   `((a,b),z)` and eliminate the first alternative. This proves the universal
   coverage required by `twoPathComponentsC`.
2. `grid-polygon-jordan-from-bound`: polygon validity plus the upper bound gives
   the exact Jordan conclusion. `grid-polygon-distinct-components` supplies a,b;
   `grid-polygon-complement-open` supplies openness; the previous consumer and
   `two-path-components` supply the two nonempty connected open pieces.

The final `grid-polygon-jordan` builder composes the proved upper-bound theorem
with consumer 2. Its availability is gated on that theorem. It cannot export a
solution while the dependency is absent. Neither the ledger nor a C placeholder
can supply a theorem. Conditional consumers retain their upper-bound premise;
they are not proofs of the unconditional target.

## Common geometric data and labels

The following mathematical contracts specify the geometry. Contract A is the
registered and checked `framed-grid-common-boundary-pair` statement. Contracts B
and C are checked as well; evidence is recorded in the continuation record.

Use `grid-polygon-framed` to replace the original grid by the polygon's own
finite coordinate grid padded by a strict rectangular frame. Work with finite
real coordinate sets H,V, containing outer endpoints l,r and b,t, all their
coordinates in the corresponding closed intervals, and

```
gridPolygonC(w,(H,V)),
polygonTraceC(w) subset openRectangleC((l,r),(b,t)).
```

The trace and S depend only on w, so changing grids needs no component transport.
The coordinate bounds follow because the own-grid coordinates come from polygon
vertices in the trace; the two added frame endpoints are the extrema. Derive
these bounds explicitly when opening the framed-grid witness.
Let n be the walk length, D = ordSucc(n), and e_i = polygonEdgeC(w,i) for i in D.
This includes the closing edge e_n. Let Cells(H,V) be the existing finite set of
cell descriptors `((h0,h1),(v0,v1))`, with consecutive coordinates on both axes.
For a cell c write O(c), C(c) for its open and closed rectangles, p(c) for
`gridCellPointC(c)`, and K(c) for `pathComponentC(p(c),S)`.

For an edge e=(u,v), let m(e) be its coordinatewise arithmetic midpoint. Define
its label mathematically by

```
L(e) = { K(c) : c in Cells(H,V) and m(e) in C(c) }.
```

This is a set of components, not an ordered pair of sides. The midpoint is not
`gridCellPointC` applied to a degenerate rectangle: that operation selects an
open-cell point and gives no such guarantee. Use the actual arithmetic midpoint.
The defining midpoint formula is symmetric, so edge reversal preserves L without
having to decide a global orientation. `gridPointComponentsC` uses select and
image; `gridEdgeComponentsC` applies it to `edgeMidpointC`. Consumers use the
checked label characterizations rather than unfolding that encoding.

## Contract A: one common pair along the boundary

**Checked:** `framed-grid-common-boundary-pair`, with fresh, continuation, reuse,
and independent checking in `build/proof-dev/grid-contract-a-final/report.json`.
Its statement is the equivalent single conclusion
`exists (U,V). all i in D. L(e_i) = upair(U,V)`.
It needs finite real coordinate sets containing the frame endpoints and strict
trace enclosure, but no bound on all other grid coordinates.

Under the framed hypotheses, prove that there exist sets U,V such that

```
L(e_0) = upair(U,V),
all i in D. L(e_i) = L(e_0).
```

No distinctness of U,V is needed here. The contract is sufficient even if the
pair collapses to a singleton; the already proved lower bound later excludes it.
The complete route is:

1. A strict interior grid coordinate has a predecessor and successor. This is
   now supplied by `finite-coordinate-neighbors`: the predecessor uses the last
   step of the existing finite coordinate walk, and the successor reuses the
   least-larger-coordinate theorem. `framed-grid-vertex-neighborhood` packages
   both axes into the local star layout. Apply it at each polygon vertex using
   its grid membership and the strict trace enclosure.
2. An interior grid edge has exactly two adjacent cells. For a vertical edge,
   its imaginary endpoints are consecutive; its midpoint has imaginary
   coordinate strictly between them. Its real coordinate is a grid coordinate
   with a predecessor and successor. Consecutive-interval uniqueness forces any
   closed cell containing the midpoint to be one of the two specified cells.
   Conversely both cells contain it. These two directions are now the shared
   `vertical-edge-cell-classification` / `horizontal-edge-cell-classification`
   proof, valid for any strictly interior real coordinate. It classifies
   `cellRecordC(c)`, not an arbitrary c by pair eta. Use the record-geometry
   theorem and canonical catalogue membership when forming the label image.
   `real-midpoint-bounds` supplies the midpoint bounds; the point/edge component
   theorems perform the image characterization once.
   Cell interiors avoid every polygon edge, so p(c) lies in S and K(c) is a
   genuine complementary component. This gives L(e) as the upair of the two
   cell components and shows the choice of interior point along e is immaterial.
3. At vertex i+1, identify e_i and e_(i+1) with two of its four radial sides,
   using `grid-vertex-neighbors` and the cyclic endpoint formulas. If the directions agree,
   label equality is immediate. For distinct directions, any other radial side is omitted by
   `polygon-vertex-unused-edge`. The six checked straight/turn laws identify
   their unordered pairs of components. Apply the characterization in step 2
   to get L(e_i)=L(e_(i+1)). This includes the join to e_n at vertex n.
4. Build the finite label graph on D. `finite-sequence-constant-at` identifies
   every label with L(e_0). A separate e_n-to-e_0 step is unnecessary for this
   induction, although the polygon is cyclic geometrically.

Consumer B uses L at arbitrary edges, so this contract must quantify every
index, not merely show equality of the first and last labels.

## Contract B: every component reaches a boundary label

Under the same framed hypotheses prove

```
all z in S. exists i in D. pathComponentC(z,S) in L(e_i).
```

Use `framed-grid-exterior-component-cover`. It retains both the exterior
inclusion and the cell cover for the same witness p. Thus an arbitrary z reduces
to K(c) for some cell c or to the exterior component E. The older, weaker
`framed-grid-component-cover` deliberately omits the inclusion and is not the
interface for this step. Mere finiteness of the catalogue does not prove the
contract. The checked argument is as follows:

Steps 1–3 are now checked as `framed-grid-boundary-or-exterior`, retaining
the original cover and its exterior witness. Step 4 is now checked as
`framed-grid-exterior-boundary-label`; `framed-grid-boundary-reachability` combines
them, with exactly the original framed hypotheses.

1. In each fixed row, list the finitely many consecutive horizontal cell
   intervals from c toward the right frame. The coordinate-walk/finite-order
   library supplies this chain. Cross each shared vertical side at a height
   strictly inside the row; no polygon vertex lies at that height.
2. Until a side occupied by a polygon edge is reached, each side is omitted.
   The existing unused-side crossing laws identify successive cell components.
   If an occupied side is reached, it equals some e_i unoriented; the adjacent
   cell's component is in L(e_i) by the cell-to-label theorem and label
   invariance under reversing an edge.
   Use a finite prefix-predicate/first-event argument: the existing predicate
   crossing theorem alone does not promise the first transition. Do not argue that a
   discrete minimum automatically supplies a continuous avoiding path.
3. If no polygon side is crossed, the chain reaches the outer frame. The polygon
   is strictly inside that frame, so crossing it connects to E. Handle a frame
   corner using a point strictly inside the row, not the corner itself.
4. Show E itself meets a boundary label. Choose any upward polygon edge and
   use its vertical span to form a row from the left outer frame to that edge.
   The last side is occupied (`polygon-indexed-edge-occupied`), so the shared
   first-event argument must stop at an occupied side before the terminal
   sentinel (`grid-row-boundary-label`). The first cell's left-side midpoint
   lies on the frame and outside the inner rectangle, hence in the supplied E.
   Cell-boundary joining identifies its component with E. Transport the row's
   boundary-label conclusion through this equality. The supplied E is never
   replaced by an independently chosen exterior component.

Paths and component equalities are assembled using the established crossing
lemmas. The arbitrary selector p(c) need not have the chosen crossing height:
open-cell path connectedness connects it to the crossing construction.

## Contract C: obtain the formal upper-bound predicate

Combine A and B. Every complementary component belongs to the same upair(U,V).
For three points in S, two component sets are equal: this is a two-case set-pair
argument, not a new finite-cardinality theorem. Equality of components containing
their representatives yields path joinedness through component self-membership
and the component membership characterization. Therefore the triple disjunction
in `atMostTwoPathComponentsC(S)` holds. Introduce the single quantified triple,
then discharge the shared nested-frame witness. The frame adapter uses
`bounded-nested-squares` and `grid-polygon-frame`, as the existing component-cover
proof does; `grid-polygon-framed` alone supplies only one enclosure.

This proves exactly `grid-polygon-at-most-two`, the final dependency of the
integration spine. It uses no parity claim to infer coverage and no claim that a
pair of distinct components exhausts the complement without A and B.

## Development and completion gates

Contracts A, B and C and the full grid target passed fresh/continuation/reuse
and independent checking in `build/proof-dev/grid-jordan-verified/report.json`.
The following verification discipline continues to apply to later work.

- Inspect `python3 tools/proof-plan.py prover/jordan/grid-plan.json` before work.
- A new support lemma must identify which contract it discharges and how its
  hypotheses will be obtained. Changes to a contract require checking consumers.
- Check fresh construction early when an interface is first consumed.
- At a milestone, run fresh/continuation/reuse and independent checking, then
  attach the report to the ledger command. A callback alone is not proof evidence.
- The grid task is complete only when the unchanged `grid-polygon-jordan`
  challenge passes those checks. The arbitrary-curve theorem is a later project.
