# Simple arcs do not separate the plane

The target is `arc-complement-connected`. For the existing `arcC(f)` convention
(continuous R -> C, injective on [0,1]), it says that the complement of
`curveImage(f)` is connected. `arc-complement-path-joined` retains the useful
stronger pairwise conclusion, including the case p=q. Neither target has an
additional enclosure premise.

The [implementation audit](ArcAudit.md) now spells out the remaining constructions,
their decreasing measures, and the actual library gaps. The summary below is
not evidence that those constructions have proof builders.

Milestones **2.1–2.14 are checked**: cycle surgery, finite chain non-trapping,
finite uniform grids, thick sample blocks and the full `arc-neighborhood-chain`
construction are available. The common exterior, complement path-joining and
complement connectedness are now proved. Oriented restrictions and wrapped
parameter arcs and the complementary arc of any supplied boundary subarc are
checked, with exact image and endpoint laws. First-contact restriction is
proved for arbitrary closed targets, with strict earlier avoidance. Reference
accessibility is proved as well. See [Current.md](Current.md) for the checked state and measurements.

## Consumer contract

The active target uses a common exterior, rather than requiring an explicit
outer-boundary polygon. `openAvoidingSetC((A,(p,q)), E)` records that E is open
and connected, E is a subset of the complement of A, and p,q belong to E.
`open-avoiding-set-path` is independently checked and converts these properties
into a path avoiding A. `arc-exterior-witness` now proves existence, using
finite-chain nontrapping, compactness of the grid support, uniqueness of its
unbounded component and filled coverage. The final arc consumers are checked.

The older `gridEnclosesAwayC` definition and its checked conditional consumers
remain available, but `arc-grid-enclosure` is no longer a prerequisite of arc
nonseparation. Neither conditional consumer constitutes a proof that the
required set exists.

The active accessibility target is `jordan-curve-access`, following the
reference's theorem of that name. It is **proved**, with fresh, continuation and reuse checks. The older
`arc-point-accessible` remains a separate, stronger, unavailable challenge; it
is not a dependency of the JCT plan. Its assertion that the access arc meets the
boundary only at the prescribed point must not be confused with the reference
statement below.

## Accessibility contract and finite construction

Let C be a simple closed curve, A a simple subarc of C, x an interior point
of A, and p outside C. Assume there is another outside point q which cannot
be joined to p by an arc avoiding C. Produce an arc E from p to x such that:

- E intersects C only within A;
- every prefix ending outside C avoids C entirely.

Thus E may follow A after first contact. It cannot leave C again afterward.
In the parametrized challenge, X=(f,a) carries the closed curve and chosen
subarc, and Y=(t,p) selects x=a(t) with 0<t<1. Separation is stated with
`arcJoinedC`. For the output parametrization h, the prefix condition quantifies
a single pair (s,t) in [0,1]^2: s<=t and h(t) outside C imply h(s) outside C.
No prior Jordan separation theorem is assumed; the separated point q is an
explicit hypothesis, just as in the reference.

The construction is finite:

1. Split C into A and its complementary simple arc B, meeting only at their
   endpoints. Those endpoints differ from x.
2. Arc nonseparation and `open-connected-arc-joined` supply an arc p→q
   avoiding B (its complement is open by compactness). The separation hypothesis
   forces this arc to meet A.
3. Restrict to its first contact r with A. Compactness of the parameter contact
   set supplies the first contact. The incoming subarc meets C only at r;
   since it avoids B, r is not an endpoint of A.
4. If r=x, use this incoming subarc. Otherwise concatenate it with the subarc
   of A from r to x. Their only intersection is r, so concatenation is simple.
   The new arc has both required properties.

The ordinary and wrapped parameter-arc constructors are proved (2.11).
The arbitrarily supplied boundary subarc is now identified and its complement
constructed (2.12). First-contact restriction (2.13) is also proved: the
incoming arc has exactly one contact, at its final parameter. The checked
[accessibility assembly](Accessibility.md) reuses these and the existing
concatenation and compactness results. No shrinking sequence of neighborhoods or limit of access arcs is
required for this target.

## Checked finite surgery tools

- `walk-simple-splice`: two matching rectilinear walks, possibly overlapping,
  admit a vertex-simple walk with the first start, second end, trace contained
  in the union of the two traces, and the same arbitrary edge predicate.
  Concatenation followed by the existing loop-erasure theorem proves this;
  it is the walk analogue of the reference's `segment_end_trans`. Choose the
  edge predicate to require membership in an edge family and avoidance of a
  vertex. Equal outer endpoints and zero-length input walks remain allowed;
  nonzero length is a separate consequence when the outer endpoints differ.

- `polygon-parity-components`: for two points outside a grid polygon, path
  joining is equivalent to equality of their crossing parities. The reverse
  implication uses the established two-component bound and an opposite-parity
  witness; it does not assume a new Jordan theorem.
- `three-cycle-joining`: if three polygons have edge families A+B, A+C, B+C
  for finite pairwise-disjoint A,B,C, joining p,q outside the last two polygons
  implies joining them outside the first (p,q must be outside that first
  boundary). This proves the point-separation step of cycle surgery by XOR
  cancellation and the preceding classification theorem. Constructing the
  three cycles with those edge equations remains a separate obligation.
- `grid-edge-no-leaves-cycle`: every nonempty finite elementary edge family
  with at least two incident edges at each incident grid vertex contains a
  simple polygon. It allows branching and does not require connectedness.
  The proof shares the maximal-path/suffix-closure implementation with the
  old degree-two case. `grid-edge-degree-two-no-leaves` relates the predicates;
  the new star/endpoint laws supply the second neighbor.

The last result gives a cycle **somewhere in the family**. It does not assert
that the cycle surrounds a specified point. That missing distinction is the
next geometric obligation, not something the cycle traversal bridge supplies.

## Two-vertex connectivity

`gridTwoConnectedC(E,G)` is now a defined, walk-based invariant: E is finite
and elementary on G, has three distinct incident grid vertices, and any two
of its vertices can be joined after forbidding a third vertex. Equal joining
endpoints are allowed, with a zero-edge walk. `gridAvoidingEdgeC` checks the
edge's grid, membership in E, and inequality of both endpoints to the forbidden
vertex; `gridAvoidingJoinedC` additionally excludes that vertex as either path
endpoint. For an elementary grid edge and a grid vertex this is vertex deletion.
No cycle or separation conclusion is built into the definition.

The following are independently checked, including fresh construction:

- Avoiding joining is reflexive on complex points other than the forbidden
  vertex, transitive by simple walk splicing, and monotone in the edge family.
- Incident vertices distribute over edge-family union.
- `grid-two-connected-union`: two such families sharing two distinct vertices
  have a two-vertex-connected union. Select a shared connector different from
  the forbidden vertex once, then splice paths in the two families.
- `grid-avoiding-joined-first`: distinct endpoints supply a first edge of the
  avoiding path.
- `grid-two-connected-no-leaves`: orient an incident edge from v to u; choose
  a third vertex different from both. The path from v to that vertex avoiding
  u starts with another incident edge.
- `grid-two-connected-cycle`: the preceding law supplies the existing general
  no-leaves cycle theorem's hypotheses. The three-vertex witness also proves
  that the edge family is nonempty.

The next theorem is now encoded as **`grid-two-connected-surrounding`**, but
has no proof builder. Following `rectagon_surround_conn2`, it asks for one
contained polygon that traps every point trapped by E, simultaneously. Here
trapped means outside the support with bounded complementary path component.
It is strictly more than `grid-two-connected-cycle`.

Its construction, now checked in milestones 2.2–2.4, is:

1. Use the checked `grid-two-connected-ear` when a contained cycle does not exhaust the graph: a path
   with distinct endpoints on that cycle and no other intersection with it.
2. Use the three-path geometry to find a cycle with a nonempty family of
   graph edges on its bounded side.
3. Remove those interior edges. Reroute paths along the retained cycle while
   avoiding the forbidden vertex, preserving two-vertex connectivity. Prove
   that all previously trapped points stay trapped: points inside the cycle
   remain inside it; paths from outside cannot enter it without meeting the
   retained boundary.
4. Minimize edge cardinality among two-vertex-connected subfamilies preserving
   all trapped points. The preceding deletion contradicts minimality unless
   the selected subfamily is a cycle.

These steps and finite chain non-trapping are now checked (milestones 2.2–2.6).
The analytic neighborhood construction is also checked (2.9); the nonseparation
consumer and reference accessibility are also checked (2.10 and 2.14).
The ledger records this boundary explicitly.

## Analytic inputs

The following named proofs are implemented and independently checked:

- `arc-compact`, `arc-uniform`, `arc-inverse-continuous` specialize the existing
  compactness/continuity library; these are not alternative analytic proofs.
- `arc-compact-avoidance`: any compact obstacle contained in the arc complement
  has a common positive distance from the entire arc.
- `injective-curve-disjoint-images`: disjoint subsets of an injectivity domain
  have disjoint images; this result needs no continuity.
- `arc-compact-subsets-separated`: two disjoint compact subsets of [0,1]
  have images separated by a common positive distance.

`arc-two-point-clearance` specializes compact avoidance to {p,q}, with no
p != q assumption. `arc-separated-subintervals` specializes the separated
compact images to [0,a] and [b,1] for 0 <= a < b <= 1. The general
`interval-contained` and `separated-intervals-disjoint` proofs live in the
ordinary interval module.

The compact-subset separation theorem is the input for the finitely many nonadjacent subarc pairs.
It must not be applied to adjacent closed subarcs, which share their endpoint.
A finite positive lower bound combines their distances. Zero such pairs (one
or two subarcs) cause no minimum-of-empty-set problem: the checked
`finite-positive-lower-bound` already returns a positive bound for the empty
family as well.

## Finite construction to implement

Fix p,q outside the arc. Choose epsilon > 0 much smaller than their common
positive distance from the arc. Uniform continuity gives a finite consecutive
partition of [0,1] into subarcs of diameter < epsilon. Nonadjacent closed
parameter intervals are disjoint compact sets; the analytic interface gives a
positive common separation eta between their images. Choose a square mesh
sufficiently smaller than both epsilon and eta.

For each subarc, form a finite thick grid neighborhood by following sufficiently
fine samples with overlapping 3-by-3 blocks. Retain its two endpoint blocks,
its finite edge family, and its containment in a small neighborhood of that
subarc. Consecutive families share an edge; nonadjacent supports are disjoint.
The families must support paths avoiding any one grid vertex (the two-vertex
connectivity condition), not merely be connected.

The essential finite theorem is **chain non-trapping**: for such a sequence of
finite grid families, a point in the unbounded component of every neighboring
pair is in the unbounded component of the full union. A single family is the
base case. Each neighboring pair lies in a small box about its shared arc
endpoint; p,q are outside that box and therefore in its exterior component.
This supplies the non-trapping conclusion for both p and q.

The finite chain argument must first establish a surrounding-cycle theorem:
if a point is trapped by a finite two-vertex-connected grid family, there is
a simple polygon inside that family trapping the point. The current
`grid-edge-no-leaves-cycle` only gives an unspecified cycle. The reference
uses removal of interior edges while preserving two-vertex connectivity and
trapping to obtain a surrounding cycle.

For chain non-trapping, choose a surrounding cycle minimizing first its span
of family indices and then its number of edges outside the next family. Find
a path through that next family, extract a crosscut, and split into two
cycles. The checked `three-cycle-joining` supplies the separation implication;
the required path extraction, edge equations, and strict finite decrease must
still be proved. This is not a short application of the existing theta theorem.
In particular, the crosscut must separate the two selected exclusive edges;
an arbitrary crosscut need not decrease the measure. See the
[marked-edge argument](ArcAudit.md#2-chain-non-trapping-the-actual-decreasing-argument).

Once both outside points lie in the union's unbounded component, its openness,
connectedness and avoidance of the arc supply `arc-exterior-witness` directly.
Avoidance requires a filled-block coverage argument: the arc is not contained
in the edge support. Each arc point must instead be on that support or in a
bounded component of a sample block's complement. Exterior monotonicity then
excludes it from the full family's exterior.
No separate extraction of the union's entire outer boundary is required by the
consumer. The surrounding-cycle lemma needed *inside* the finite argument is
still required.

Partition construction, thick neighborhoods, surrounding-cycle extraction and
chain non-trapping are now checked, as are their nonseparation consumer and the
reference accessibility construction.
The accessibility construction is the closed-set first-contact/subarc argument
above, conditional on the separated-point premise. The stronger single-contact
challenge is deferred, not inferred from this construction.

## Reference audit

The relevant HOL Light source is
[Jordan/jordan_curve_theorem.ml](https://github.com/jrh13/hol-light/blob/master/Jordan/jordan_curve_theorem.ml).
The concrete dependency chain is `simple_arc_constants`,
`simple_arc_grid_properties`, `conn2_sequence`, and
`simple_arc_conn_complement` (around lines 49555, 50900, 48909 and 51614).
`jordan_curve_access` (around line 52490) is the precise accessibility target;
its supporting restriction lemma is `simple_arc_end_restriction`.
`conn2` means finite two-vertex connectivity, not degree two. The source proves
avoidance using the unbounded component of the grid union directly; requiring
an explicit enclosing polygon is a stronger intermediate interface. The active consumer now requests that common exterior component directly. No claim about preserving
faces under arbitrary curve approximation is used.

## Checks and costs

All twelve supporting theorems passed continuation, fresh and reuse checks,
including independent certificate checking, in `build/proof-dev/arc-final/report.json`.
The analytic partition/construction is not inferred from those twelve successes.

```sh
python3 tests/test-jordan-arcs.py --report build/proof-dev/arc-final
python3 tools/proof-plan.py prover/jordan/arc-plan.json --report build/proof-dev/arc-final
```

See `Current.md` and the proof-dev report for costs.
The analytic and consumer builders are independently compiled in
`arc-complement.c`. Existing graph-image membership and interval-subset proof
recipes are shared through the topology internal interface instead of copied.

The finite surgery and general exterior consumer passed fresh, continuation,
saved-result reuse and independent checks:

```sh
python3 tests/test-jordan-arcs.py --package surgery --report build/proof-dev/arc-surgery-verified
python3 tests/test-jordan-arcs.py --package finite --report build/proof-dev/arc-finite-verified
python3 tests/test-jordan-arcs.py --package consumer --report build/proof-dev/arc-consumer-final
```

The final state is `build/proof-dev/arc-consumer-final/open-avoiding-set-path-theory.umd`.
All unchecked targets above remain rejected by the proof driver. See Current.md
for incremental costs; these are preparation costs, not an arc proof certificate.

The reference-alignment/splicing report is
`build/proof-dev/arc-reference-splice/report.json`. It checks the generic
splicing lemma fresh, by continuation and by saved-result reuse; it does not
prove `jordan-curve-access`. The unavailable-target regression explicitly
rejects that new target as well as the older stronger access statement.


### Checked audit repairs

The short-arm gap is closed by `nonempty-grid-arms-polygon` and
`nonempty-three-arcs-grid-separation`: single-edge ears need no grid refinement.
Their exact edge-set outputs remain suitable for the later pruning proof.
The closed-set minimum gap is closed by `closed-real-minimum` and
`compact-interval-minimum`. The latter applies to a compact contact parameter
set once that set has actually been constructed and shown nonempty.

```sh
python3 tests/test-jordan-arcs.py --package nonempty --report build/proof-dev/arc-nonempty-verified
python3 tests/test-jordan-arcs.py --package closed-minimum --report build/proof-dev/arc-closed-minimum-verified-2
```

These are checked prerequisites, not proofs of surrounding-cycle extraction,
chain non-trapping, or accessibility. See Current.md and ArcAudit.md for the
remaining obligations and retained continuation state.
