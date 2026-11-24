# Step 2: bounded proof milestones

Step 2 means simple-arc nonseparation and the reference accessibility theorem
`jordan-curve-access`. These are the remaining milestones after the checked
nonempty-arm theta and closed-real-minimum repairs. The mathematical arguments
and endpoint conventions are in [ArcAudit.md](ArcAudit.md); checked status is
in [Current.md](Current.md).

The units below are intended as single development stretches, not guaranteed
runtime estimates. Completion means the stated output has a kernel proof,
fresh/continuation/reuse and independent checks, and a measured incremental
certificate cost. Merely preparing some of its helpers does not complete a
milestone. No milestone may leave its advertised conclusion conditional on
the construction it was meant to supply.

## 2.1 — Cut and reroute on a cycle

**Complete and independently checked (2026-11-16).** The consumer theorems
are `grid-polygon-cut-vertices` and `grid-polygon-avoiding-vertex`, supported
by `grid-polygon-cut-arms`, `grid-polygon-avoiding-indices`, and
`grid-walk-avoiding`. All five passed fresh, continuation, and saved-result
reuse checks. Incremental total: 78,766 exported steps / 117,872 generated
calls / 1,014,605 bytes. See [consumer layouts](Interfaces.md#cycle-cuts-and-vertex-avoidance)
and `build/proof-dev/arc-cycle-cuts-final/report.json`.

Prove that two distinct cycle vertices split the cycle into complementary
nonempty simple paths, with exact edge unions and endpoint-only intersection.
Prove that any two cycle vertices different from a forbidden vertex can be
joined along the cycle avoiding that vertex. Include wraparound, adjacent
vertices, and equal endpoints for the avoiding-path conclusion.

Output: the cycle-cut and cycle-minus-one-vertex interfaces used by pruning
and marked-edge crosscut selection.

## 2.2 — Extract an ear

**Complete and independently checked (2026-11-16).**
`grid-two-connected-ear` constructs the required witness, using the checked
`walk-first-hit-index`, `grid-edge-external-contact`, and
`grid-walk-first-contact` interfaces. All four passed fresh, continuation, and
saved-result reuse checks. Incremental total from the 2.1 state: 80,527 exported
steps / 124,594 generated calls / 1,039,581 bytes. See
[consumer layouts](Interfaces.md#ear-extraction-and-first-contact) and
`build/proof-dev/arc-ears-final/report.json`.

For a proper two-connected subfamily H of a two-connected E, construct a
nonempty simple E-path with distinct endpoints in H and no other contact with
H. Use first-hit prefixes and the existing simple-splicing theorem; handle
the single extra edge case explicitly.

Output: an actual ear witness, including trace and edge exclusions, rather
than a path conditional on first-contact choices.

## 2.3 — Delete interior edges safely

**Complete and independently checked (2026-11-16).**
`grid-interior-pruning` proves all three invariants with only the stated
cycle-containment and two-connectivity premises. Thirteen new laws passed
fresh, continuation, and saved-result reuse checks. Incremental library total:
**97,055 exported steps / 137,545 generated calls / 1,236,580 bytes**.
See [pruning interfaces](Interfaces.md#interior-edge-pruning) and
`build/proof-dev/arc-pruning-verified/report.json`.

The checked construction uses two first-contact prefixes and a cycle joining
path, rather than first/last contacts of one path. A general complementary
component argument proves preservation of trapping without a far-point witness.

For a cycle R contained in E, delete precisely the edges whose open interiors
lie inside R. Show that R remains, two-connectivity remains, and every point
trapped by E is still trapped. Use 2.1 to reroute avoiding paths; prove the
edge-side and first/last-contact facts needed for the rerouting.

Output: one pruning theorem containing all three preserved invariants.

## 2.4 — Finish surrounding-cycle extraction

**Complete and independently checked (2026-11-16).**
`grid-two-connected-surrounding` now constructs a polygon preserving every
originally trapped point, with only two-connectivity as its premise. Five
newly available topology laws passed fresh, continuation, and saved-result
reuse checks. The strict finite-cardinality lemma also passed independently
from finitary axioms. Incremental library cost from 2.3: **77,165 exported
steps / 106,454 generated calls / 990,521 bytes**. A direct build of the final
consumer exports **60,821 steps / 791,639 bytes**.
See [surrounding-cycle interfaces](Interfaces.md#surrounding-cycles) and
`build/proof-dev/arc-surrounding-final/report.json`.

The proof uses a trapped point on the original support as its strictness
witness: pruning leaves support disjoint from the cycle's trapped region.
It therefore does not need to choose an interior edge a second time.

Minimize edge cardinality among two-connected subfamilies preserving all
original trapped points. If the minimum is not a cycle, 2.2 and nonempty-arm
theta separation exhibit a cycle with an interior edge, and 2.3 strictly
decreases the cardinality.

Output: the unconditional constructor behind `grid-two-connected-surrounding`.
Dependencies: 2.1–2.3.

## 2.5 — Select a crosscut separating two marked edges

**Complete and independently checked (2026-11-16).**
`grid-marked-edge-crosscut` constructs a proper crosscut and two replacement
polygons, with exact edge unions, three disjoint finite edge families, and
proofs that the replacements omit different marked edges. Input separation is
non-joining in the boundary edge family after deleting the two marks; it does
not assume a crosscut or a decomposition witness. Zero-edge joining includes
the isolated component when the marks are adjacent.

The implementation uses a shortest bridge between retained components rather
than an explicit first/last contact list. An internal boundary vertex splits
the bridge into two strictly shorter walks. At least one still joins different
components, contradicting minimality. The rest uses the checked cycle-cut and
theta constructors. This proves the same selection contract below.

All ten laws passed fresh, continuation, reuse, and independent checks.
Incremental library cost: **105,664 exported steps / 151,911 generated calls /
1,358,876 bytes**. A direct consumer build from 2.4 exports **82,754 steps /
1,081,423 bytes**. See [interfaces](Interfaces.md#marked-edge-crosscuts) and
`build/proof-dev/arc-marked-verified/report.json`.

Cut a cycle at two distinct marked edges. Given a path avoiding those edges
whose endpoints are in opposite remaining vertex components, select successive
contacts with different component labels. Prove its intervening subpath is a
proper crosscut. Construct both replacement cycles and their exact edge sets,
each omitting one marked edge. Retain adjacent-edge/isolated-vertex cases.

Output: the complete marked-edge crosscut theorem. Dependency: 2.1.

## 2.6 — Finish finite chain non-trapping

**Complete and independently checked (2026-11-16).** The original
`grid-chain-nontrapping` challenge now has a proof callback. Twelve new checked
results complete the bridge construction, three-family gluing, and finite
prefix induction. See [Current.md](Current.md) for costs and retained state.

For L,B,R with disjoint outer supports, minimize edges outside B in a trapping
cycle. Removing exclusive marked edges gives reachability labels. Cyclic parity
forces a contact of each label in B; B supplies a path, and the checked 2.5
crosscut/surgery produces a smaller trapping cycle. Induction then carries
connectivity and exteriority of the accumulated prefix together. An empty left
prefix is permitted by the gluing theorem. Span minimization and maximal cyclic
runs are unnecessary.

Output: chain non-trapping without any supplied crosscut or decrease assumption.
The one-family case is included. All twelve results passed fresh, continuation,
reuse, and independent checking in `build/proof-dev/arc-chain-verified`.

## 2.7 — Build the finite uniform coordinate grid

**Complete and independently checked (2026-11-16).** Twelve named laws provide
an actual selected natural axis length, finite affine axes, half-open coverage,
neighbor identities, close-bracket index bounds, and four-step padding around
the requested interval. The interior-index theorem gives `3∈k` and
`succ⁴(k)∈n`, so the later sample blocks cannot run off the axis.
All laws passed fresh, continuation, saved-result reuse, and independent checks.
Incremental package: **40,990 exported steps / 72,318 generated calls /
519,234 bytes**, including arithmetic preparation beyond the 2.6 state.
See [interfaces](Interfaces.md#finite-uniform-grids) and
`build/proof-dev/arc-uniform-grid-final/report.json`.

Given a positive mesh and a bounded region, construct finite coordinate axes
with the required margin. Prove interval coverage, neighboring-coordinate
identities, and that coordinates less than one mesh apart have bracket indices
differing by at most one. Include points exactly on mesh lines.

Output: a reusable finite-grid constructor with its geometric bounds.

## 2.8 — Build the thick sample blocks (complete)

On the grid from 2.7, construct the full 3-by-3 cell block at a sample point.
Prove two-connectivity, filled-square coverage of its mesh-radius neighborhood,
the two-mesh support bound, and shared-edge overlap for sufficiently close
samples. Coverage refers to the filled block, not merely its edge support.

Output: one block interface providing all properties used in the arc sampling.

Checked public consumers: `sample-grid-block` and `sample-grid-overlap`.
The bracket choices are constructed from the positive mesh and bounding
rectangle, including samples exactly on mesh lines. All 31 results added for
2.8 passed fresh, continuation, reuse and independent checking. The incremental
package after 2.7 is 129,432 exported steps; see [Current.md](Current.md) for
reports and the complete cost accounting.


## 2.9 — Construct the complete neighborhood chain for an arc

**Complete (2026-11-18).** `arc-neighborhood-chain` constructs the actual
finite family graph and common grid from the arc and the two outside points.
All required geometry and filled coverage are proved. Continuation, fresh
construction, saved-result reuse and independent checking pass; see
[Current.md](Current.md) for measurements and the retained state.

Choose coarse and fine subdivisions using clearance, uniform continuity and
non-neighbor subarc separation. Union the sample blocks in each coarse piece.
Prove two-connectivity, adjacent overlap, non-neighbor support disjointness,
filled coverage, and that both supplied outside points are exterior to every
neighboring pair.

Output: all hypotheses of 2.6, plus coverage, for an actual constructed chain.
Dependency: 2.8.

## 2.10 — Finish simple-arc nonseparation

**Complete and independently checked (2026-11-18).** All three consumer
theorems below pass continuation, fresh construction and saved-result reuse.
The compactness helpers pass the same checks. See [Current.md](Current.md)
for measured costs and [the interface](Interfaces.md#arc-nonseparation-210).

Apply 2.6 to 2.9 for both outside points. Prove exterior monotonicity and use
filled coverage to show that the full family's open connected exterior avoids
the entire arc. Invoke the existing path-joining/connectedness consumers.

Output: checked `arc-exterior-witness`, `arc-complement-path-joined`, and
`arc-complement-connected` without neighborhood hypotheses.

## 2.11 — Restrict and reparametrize simple arcs

**Complete and independently checked (2026-11-18).** Ten results cover
ordinary oriented subarcs, exact endpoint-deleted images, parameter collisions
of simple closed curves, and the seam-crossing wrapped arc (including a=0).
See [the interfaces](Interfaces.md#subarcs-211) and [Current.md](Current.md)
for checks and costs. This constructs both parameter directions; identifying
an arbitrarily supplied boundary subarc is handled by 2.12 below.

Construct the subarc between two distinct parameter values, allowing reversed
orientation. Prove its endpoints, exact image, simplicity, and interior image.
Supply the wrapped parameter-arc construction needed for a closed curve.

Output: reusable subarc constructors with the image equations needed below.

## 2.12 — Construct the complementary boundary arc

**Complete and independently checked (2026-11-18).**
`complementary-boundary-subarc` constructs the other arc for any supplied
simple arc contained in the closed curve. Its image union is the whole curve,
its intersection is exactly the common endpoints, and its orientation is reversed.
Five reusable results identify the selected arc by connectedness and a closed
cover, without constructing an inverse graph. See
[the contracts](Interfaces.md#complementary-boundary-arcs-212) and [Current.md](Current.md).

Output: a complementary-arc witness, not an assumed decomposition.
Dependency: 2.11.

## 2.13 — Restrict at the first contact

**Complete and independently checked (2026-11-18).** Four results construct
the compact contact parameter set and its positive attained minimum, then
prove the actual restriction's simplicity, start, image containment, exact
singleton intersection, and avoidance at every half-open parameter. The target
may be any closed set and the original arc need only meet it somewhere. See
[the interfaces](Interfaces.md#first-contact-restriction-213) and [Current.md](Current.md).

For a simple arc starting outside a closed target and meeting it, form its
contact parameter set. Prove compactness and nonemptiness, apply the checked
compact-interval minimum, and prove the minimum is positive. Restrict using
2.11 so the resulting incoming arc meets the target only at its endpoint.

Output: the actual first-contact restriction theorem, with its avoidance and
endpoint conclusions. No finiteness assumption on contact parameters.

## 2.14 — Finish reference accessibility (checked)

Use 2.10 to join the supplied points outside the complementary arc from 2.12.
Use 2.13 to stop at the first contact with the selected boundary arc, then
follow its subarc to the prescribed point. Prove the intersection conditions
for concatenation and the requested prefix condition, including the case that
first contact already equals the prescribed point.

All four helpers and the unchanged `jordan-curve-access` now pass continuation,
fresh construction, saved-result reuse and independent checking. See
[Accessibility.md](Accessibility.md) and [Current.md](Current.md) for the
argument and measurements. This allows following the boundary after
first contact; it does not assert the deferred stronger single-contact theorem
at an arbitrary prescribed boundary point.

The finite-geometry chain is 2.1–2.6; neighborhood construction is 2.7–2.9;
2.10 finishes nonseparation. The independent subarc/contact work is 2.11–2.13;
2.14 finishes accessibility. The largest and least predictable milestones are
2.3, 2.6 and 2.9. If one cannot be completed in a stretch, report its precise
remaining obligation rather than changing the meaning of its completion gate.
