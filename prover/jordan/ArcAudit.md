# Arc nonseparation: argument and implementation audit

Updated 2026-11-18. Milestones 2.1–2.9, including the actual neighborhood
chain, are checked. The current boundary and measurements are
in [Current.md](Current.md). Neither arc nonseparation nor accessibility has a
proof builder. The previous dependency outline understated the remaining work.

The reference is [HOL Light's Jordan development](https://github.com/jrh13/hol-light/blob/master/Jordan/jordan_curve_theorem.ml).
Use theorem names rather than line numbers: `conn2_proper`,
`conn2_rect_diff_inner`, `conn2_psegment_triple`, `rectagon_surround_conn2`,
`conn2_sequence_lemma4`, `conn2_sequence_lemma5`, `conn2_sequence`,
`simple_arc_constants`, `simple_arc_grid_properties`,
`simple_arc_conn_complement`, and `jordan_curve_access`.

## Conventions that matter

Fix one coordinate grid throughout a finite argument. An edge family contains
closed elementary segment traces, not filled squares. Write S(E) for its
support (bigunion E), V(E) for its incident grid vertices, and Ext(E) for the
unique unbounded component of the complement of S(E). A trapped point is
outside S(E) with bounded complementary component. For a polygon R write
Int(R) for its bounded component. None of these symbols is a new assumption.

The reference's `cls` is its incidence vertex operation, not the closure of
our union of closed traces. Its open edges/cells cannot be copied as closed
segments without adjusting endpoint statements. In particular, deleting an
interior edge means testing its **open edge interior**, not requiring the
whole closed edge to lie in Int(R).

All edge intersections below use elementary edges of the *same* grid. This
turns intersections of distinct edges into common endpoint vertices. It is
what makes vertex-based first-contact selections also valid geometrically.

Cycle cuts and cycle-minus-one-vertex joining (2.1), and ear extraction (2.2),
are now independently checked. See [cycle interfaces](Interfaces.md#cycle-cuts-and-vertex-avoidance)
and [ear interfaces](Interfaces.md#ear-extraction-and-first-contact).
This does not supply the marked-edge crosscut selection below.

## 1. Surrounding cycle

Target: the encoded `grid-two-connected-surrounding`, preserving every trapped
point simultaneously. An arbitrary contained cycle is insufficient.

**Checked in milestone 2.4:** the original target now has a constructor.
See [interfaces](Interfaces.md#surrounding-cycles). The proof minimizes
cardinality with `minimum-value` and the named candidate predicate, then uses
the checked ear, theta, and pruning results below.

### Ear selection

**Checked:** `grid-two-connected-ear` constructs this witness, including its
exact trace intersection and edge exclusions. The argument below describes the
construction; it is no longer an outstanding obligation.

Let H be a proper two-vertex-connected subfamily of a two-vertex-connected E.
We need a nonempty simple path P in E whose endpoints are distinct vertices of
H, whose other vertices are outside H, and whose edges are outside H.

If V(E) is contained in V(H), any edge of E minus H works. Otherwise choose
a in V(E) minus V(H), and distinct b,c in V(H). In E find a path a to b avoiding
c. Stop it at its first H vertex b'. Find a path a to c avoiding b', and stop
that at its first H vertex c'. The avoiding conditions give b' != c'. Reverse
the first prefix and splice it with the second, then erase loops using the
checked `walk-simple-splice`. Its trace remains in the two prefixes, so it
still meets H only at b',c'. Endpoint distinctness excludes a zero-edge result.

This uses a bounded first-hit selection and trace containment under slicing;
it does not need a new general graph traversal algorithm. A single-edge ear
is a valid and necessary case.

### A removable interior edge

Apply ear selection to a contained cycle R if E is not itself that cycle.
Split R at the ear's endpoints. This gives three nonempty simple arms meeting
only at those endpoints. Choose a point far outside their bounded union, and
one edge-interior point on each arm. Theta separation implies that some marked
point lies in the bounded component of the cycle made from the other two arms.
The implementation shortens this last step: `grid-prune-geometry` already
makes the retained support disjoint from the trapped region. A trapped point
on the original support therefore proves that pruning is proper, without
selecting its incident edge and redoing the edge-side proof. The strict finite
cardinality lemma then supplies the decrease. No entire-arm interior theorem
is needed.

**Interface gap fixed (2026-11-16):** the original
`three-arcs-grid-separation` requires every arm to have at least two edges.
The new checked `nonempty-three-arcs-grid-separation` and its cycle/separator
builders require only nonempty arms. Two such arms
cannot both have one edge: with the same endpoints their closed traces would
coincide, contradicting endpoint-only intersection. Hence each pair has one
arm of length at least two, as required by `two-arcs-grid-polygon-edges` after
orienting/swapping the pair. This avoids refining the entire grid merely to
meet an artificial length hypothesis. The geometric separation argument reuses
`three-cycle-crosscut-obstruction`, choosing the midpoint of edge zero so it
also works on a one-edge arm. The original K3,3 route retains its original
edge choice and certificate cost.

A concrete regression case is the perimeter of [0,2] x [0,1] on the integer
grid, with the additional edge (1,0)--(1,1). It is two-connected and the added
ear has exactly one edge. The two boundary arms each have three edges. The old
three-arm premise rejects this legitimate input.

### Delete interior edges, preserving the invariant

**Checked in milestone 2.3:** `grid-interior-pruning` supplies all three
preserved invariants. See [the exact interfaces](Interfaces.md#interior-edge-pruning).
The implementation simplifies item 3 below: connect each retained endpoint
to its own first cycle contact, join those contacts on the cycle, and reverse
the second incoming path. This avoids selecting first and last contacts of
one original a–b path. For item 4, the general `trapped-pruning` lemma compares
components directly: a new component inside a bounded C-component is bounded;
otherwise it avoids every deleted point and lies in the old bounded component.
Thus no far-point witness is needed. The remaining discussion describes the
same invariant in the reference's geometric terms.

For a cycle R contained in E, let J be the edges whose open interiors lie in
Int(R), and put E' = E minus J. Prove these facts together:

1. R is retained; in particular E' has three distinct vertices.
2. Every vertex of E' is outside Int(R). A non-R elementary edge has its open
   interior wholly on one side of R; an interior endpoint forces that same
   interior side. These are geometric facts needing proofs, not set algebra.
3. E' is two-vertex-connected. Given retained a,b and forbidden c, take the
   E-path avoiding c. If it uses no deleted edge, keep it. Otherwise its first
   and last R contacts exist. Keep the prefix before the first and suffix after
   the last, and replace the middle by a boundary path in R avoiding c. They
   only use retained edges. Splice and erase loops. If the contacts coincide,
   use a zero-edge middle. The cases a=b, c on R, c off R, and an endpoint on
   R must remain allowed. This needs the cycle-minus-one-vertex joining law.
4. Every point trapped by E remains trapped by E'. Such a point is not on R.
   If it is inside R, its new component cannot cross R and is bounded. If it
   is outside R and its new component were unbounded, join it to a point beyond
   a bounding box for E and R. That path avoids R and stays outside R, so it
   cannot meet any deleted edge. It would also escape E, a contradiction.

Now minimize natural edge cardinality over two-connected subfamilies H of E
preserving all E-trapped points. E itself is a candidate. If H is not a cycle,
the ear/theta argument supplies a cycle with a nonempty J; deletion gives a
strictly smaller candidate. Therefore H is the required cycle.
Use the existing `minimum-value` and finite-cardinality library; no enumeration
of all cycles or faces is required.

## 2. Chain non-trapping: the actual decreasing argument

**Checked in milestone 2.6.** The input is E[0] ... E[N], each finite and
two-vertex-connected, neighboring families sharing an edge, and non-neighboring
**closed supports** disjoint. The point p is exterior to every neighboring union;
N=0 has its separate exterior premise. The conclusion is exteriority of the
whole union. The original challenge has no additional supplied witness.

The implementation avoids minimizing spans or constructing maximal runs:

1. Prove three-family gluing for L,B,R. Only the whole union and B must be
two-connected; the outer closed supports are disjoint. The left family may be
empty. Assume p exterior to L∪B and B∪R but trapped by their full union.
2. Choose a contained trapping cycle C minimizing |edges(C)\B|. It cannot be
contained in either neighboring union. Thus it has an edge e exclusive to L
and an edge f exclusive to R; neither belongs to B.
3. Delete e,f. Their deletion separates the endpoints of e. Otherwise a path
between those endpoints, closed by e, would form a proper subcycle, contradicting
cycle saturation. This includes adjacent marks and zero-length joining.
4. Label a vertex by reachability from one endpoint of e in the retained edges.
All retained edges preserve that label. A cycle cannot cross a vertex partition
in exactly one edge: its cyclic Boolean changes have even parity.
5. If B had no contact of one label, restrict that label (or its complement) to
the support of L. Edges in B cannot change this restricted label; edges in R
have both ends outside L; retained L edges preserve it. Only e changes it,
contradicting the preceding parity lemma. Hence B meets both retained classes.
6. Connectivity of B gives a simple path between these contacts. Its endpoints
are not joined in the retained cycle. The 2.5 theorem constructs the crosscut;
`grid-cycle-bridge-decrease` gives a trapping polygon with fewer edges outside B,
contradicting the minimum.
7. Induct along the finite family sequence, retaining both two-connectivity and
exteriority of each prefix. A shared edge provides two common vertices for the
connectivity union theorem. For the exterior step take L as the prefix before
the last family, B as the last family, and R as the next one. Non-neighbor
support disjointness lifts to the prefix by indexed-union membership. At the
first step L is empty, requiring no special geometric case.

See [the checked contracts](Interfaces.md#chain-surgery) and the continuation,
fresh, and reuse report `build/proof-dev/arc-chain-verified/report.json`.

## 3. Analytic construction: what must actually be built

The reference uses a uniform integer grid after scaling. Our grid definitions
instead accept finite real coordinate sets. Use a finite window of a uniform
grid, with a margin, so there is no need for a global floor-function library.
The metric already used here is the max-coordinate metric (`cpxDistance`),
which makes the square bounds direct.

Milestone 2.7 is checked: `uniformAxisFrameR` supplies finite affine axes
`a+k*h`, with four mesh lengths of padding; `uniform-grid-cover` and
`uniform-grid-interior-indices` give the brackets and index margins used below.
The phase a is immaterial to adjacency or the metric estimates. See
[the exact contracts](Interfaces.md#finite-uniform-grids). Sample blocks and
arc-specific subdivision remain separate obligations.

For an arc f and outside points p,q:

1. Obtain common positive clearance rho from the checked two-point clearance
   theorem. Choose positive epsilon with 4*epsilon <= rho by two radius splits. By uniform continuity and `real-archimedean`,
   choose N >= 2 with all coarse parameter intervals [i/N,(i+1)/N] having image
   diameter < epsilon. Package the parameter-index coverage and arithmetic;
   do not unfold it anew for each block.
2. The finitely many non-neighboring closed subarcs have a common positive
   separation eta. `arc-separated-subintervals` and subset transport supply
   each separation; `finite-positive-lower-bound` combines them. The latter
   already handles an empty family, so N=2 is not an empty-minimum problem.
3. Choose h>0 with 2*h<=epsilon and 4*h<eta using a common positive
   lower bound and three radius splits. Choose finite axes of multiples of h
   containing a bounding rectangle for the arc with at least three extra mesh
   steps on every side. Bracket each coordinate in [kh,(k+1)h); use
   `finite-grid-bracket`. Prove consecutive integer multiples are neighbors.
4. At a point with bracket indices k,l, use the full 3-by-3 cell grid with
   vertex indices k-1...k+2 and l-1...l+2. Its filled square contains every
   point at distance <h from the center point; every point on its edge support
   is at distance <=2h. Prove two-connectivity once by adjoining the nine cell
   cycles in row order, each sharing an edge with the previous union.
5. Reparametrize each coarse interval [a_i,b_i] by the existing affine
   `segmentParameter`, and compose it with f. Choose a fine count M_i using
   uniform continuity of this composite curve, and sample it at j/M_i,
   j=0,...,M_i. The counts need not agree between coarse pieces. This avoids
   an integer-product indexing bridge: the existing affine endpoint laws
   identify adjacent endpoint samples. Consecutive sample blocks share edges;
   `grid-chain-connected` proves two-connectivity of their union. This is the
   implemented `curveGridFamilyC` sampler.
6. Every subarc point is in a filled sample block. The block boundary lies in
   the edge family, so that point is either on its support or in a bounded
   complementary component. This proves arc_piece[i] disjoint from Ext(E[i]).
   **It does not prove arc_piece[i] subset S(E[i]); that would be false.**
7. Non-neighbor supports are disjoint because each support lies within 2h of
   its subarc and 4h<eta. A neighboring pair lies in the open ball of radius
   r=epsilon+2h about its common arc endpoint. Since 2*r<=4*epsilon<=rho,
   both p,q are outside the doubled ball. `ball-enclosed-exterior` proves
   exteriority without unfolding path components in the arc proof.
8. Chain non-trapping puts p,q in the exterior of the full family. Its support
   is compact, so this exterior is open and connected. Exterior monotonicity
   gives Ext(union E[i]) subset Ext(E[i]); step 6 then makes it disjoint from
   the entire arc. This is precisely `arc-exterior-witness`.

**Steps 1–7 are implemented and checked as milestone 2.9.** The exact
`arc-neighborhood-chain` theorem supplies every hypothesis of the finite-chain
consumer, together with filled coverage. Its fresh proof uses the existing
one-universe axioms. Step 8 remains milestone 2.10; nonseparation and
accessibility are not yet proved. Common endpoints, the last parameter t=1,
and samples exactly on mesh lines are covered by the checked closed-cell and
sample-block interfaces.

## 4. Accessibility after nonseparation

The desired result is the reference's `jordan-curve-access`, allowing travel
along the selected boundary subarc after first contact. It is not the stronger
single-contact theorem at a prescribed point.

Let C be the closed curve and A its selected subarc with endpoints v,w.
First construct the two complementary parameter arcs of C joining v,w,
including the wrapped one. Their interiors are disjoint and relatively open
in C minus {v,w}. The connected interior of A lies in one of them. Continuous
inverse on that arm reduces the assertion that A fills the whole arm to:
a connected subset of an interval containing its endpoints contains the entire
interval. This gives the other arc B with A union B=C and A intersect B={v,w}.
These are missing restriction/uniqueness interfaces, not a consequence of
`arc-concat` alone. They do not require Jordan separation.

Join p to the supplied separated point q outside B using nonseparation and
`open-connected-arc-joined`. This joining arc must meet A. Its contact parameter
set with A is nonempty and closed in [0,1]; compactness and real completeness
give its least member t>0. Restrict at t to obtain an incoming arc meeting C
only at r. Because it avoids B, r is not v or w. If r is the prescribed x,
keep this arc; otherwise append the A-subarc from r to x. The two arcs meet
only at r, so `arc-concat` applies. The parametrization stays on C after the
join, proving the requested prefix condition.

The library's `finite-real-minimum` is **not** enough for the contact parameter
set, which need not be finite. The checked `closed-real-minimum` now proves
minimum attainment for nonempty closed lower-bounded real sets;
`compact-interval-minimum` specializes this to a nonempty compact subset of an
interval. Constructing the contact set and proving its compactness, affine
subarc restriction, and the complementary-boundary-subarc construction are
still needed. Existing real completeness, compactness, affine continuity,
`arc-inverse-continuous`, `arc-interior-connected`, and `arc-concat` are inputs.

## Implementation order and honest completion gates

| Consumer gate | Existing inputs | Missing work |
|---|---|---|
| Surrounding cycle | checked ear/cycle reduction, theta trapping, interior pruning, finite cardinal minimum | Complete (2.4) |
| Chain non-trapping | surrounding cycle, marked-edge crosscut with exact edge equations, three-cycle joining | minimal span, exclusive run and its component separation, strict cardinal decrease |
| Arc exterior | clearance, uniformity, separation, finite brackets, compact exterior | finite uniform grid, block laws, sample coverage and chain assembly |
| Accessibility | arc exterior, inverse continuity, concat, closed/compact real minima | complementary arc, closed contact-set construction, restriction and final assembly |

The next implementation should close **chain non-trapping (2.6)**.
Surrounding-cycle extraction and marked-edge crosscut selection are checked. Keep
edge sets for deletion and cardinalities, and walks for contact order and
splicing. These representations already share checked conversion interfaces.

No kernel-step estimate is justified for these missing builders yet. The
mathematical constructions and decreases above are substantially more explicit
than the previous outline, but they have not been kernel-checked. In particular,
the walk contact-label simplification and analytic block interfaces are proposed
ports; do not describe the whole proof as an implementation-ready final step.
The JSON ledger lists topology obligations; cross-library inputs such as
`minimum-value` and `real-archimedean` are documented here, since its current
availability check only consults the selected proof family's catalogue.
