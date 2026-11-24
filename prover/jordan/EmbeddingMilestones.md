# Step 3: continuous K3,3 to the grid

Status: **3.1–3.11 checked; step 3 complete** (2026-11-18). This is step 3 of the five-step
route that starts with grid K3,3; the already completed grid Jordan theorem is
step 0. Step 2, simple-arc nonseparation and reference accessibility, is complete.
After this step remain step 4 (construct K3,3 from the two possible failures of
Jordan separation) and step 5 (assemble the exact `jordan-curve` challenge).

The endpoint of this work is **continuous K3,3 nonplanarity**, with the stronger
intermediate output that a hypothetical continuous embedding supplies a grid
embedding. Do not stop at a rectilinear approximation conditional on unbuilt
vertex neighborhoods or assume that approximation preserves complementary
components.

## Argument and reference

The [HOL Light reference](https://github.com/jrh13/hol-light/blob/master/Jordan/jordan_curve_theorem.ml)
separates vertex straightening from edge replacement. Relevant source names are
`degree4_vertex_hv`, `degree_vertex_annulus`, `degree_vertex_disk_ver2`,
`graph_radius_exists`, `planar_graph_hv`, `graph_int_model`,
`planar_graph_rectagonal`, and `k33_nonplanar`. The general reference handles
finite graphs of degree at most four and finally changes coordinates to an
integer grid.

Here we need three arms per vertex and already accept finite grids with arbitrary
real coordinates. Use square collars in the existing sup metric, an explicit
three-arm construction without trigonometry, and existing finite walk refinement.
We need no integer-coordinate conversion, graph-isomorphism framework, face
classification, or ambient isotopy. Reusable local geometry stays general;
K3,3 incidence bookkeeping stays local to its adapter.

The mathematical construction is:

1. Isolate six vertices in disjoint small closed squares. Trim each original
   arc at its last departure from its starting square and first arrival at its
   ending square. The retained middle avoids all the squares except at its two
   boundary endpoints.
2. Inside each square, connect its center to the three distinct boundary
   contacts by disjoint arms with horizontal/vertical initial segments.
3. Cut off these initial segments. The nine remaining middle sets are compact,
   connected and pairwise disjoint. Each also avoids every *other* edge's
   initial segments and every vertex.
4. Give the middle sets pairwise disjoint open neighborhoods which avoid those
   protected segments and vertices. Rectilinear joining inside each neighborhood
   supplies the replacement middle walks. A replacement may meet its *own*
   initial segments again; this is harmless, because whole-edge loop removal
   occurs later. Requiring single contact with its own segment would create an
   unnecessary new accessibility problem.
5. Join the initial segments and middle walks, refine all nine on a common grid,
   and remove loops while preserving endpoints and trace containment.
6. Apply the existing three-arm grid obstruction directly. There is no reason
   to manufacture a six-cycle with six numerical attachment indices first.

## Consumer contract and representation

Use two vertex lists A,B of length three and a function graph F with domain
`3 × 3`. Its value F(i,j) is a globally continuous curve, simple on [0,1],
starting at A(i) and ending at B(j). All six vertex values are distinct complexes.
For distinct edge indices e,d require

```
image(F(e)) ∩ image(F(d)) ⊆ endpoints(e) ∩ endpoints(d).
```

Endpoint membership then gives equality of these intersections. Explicitly
package avoidance of the other four vertices, deriving it from the intersection
condition if the chosen public definition omits it. No separate object is needed
for edge interiors, orientation equivalence, or abstract graph incidence.
Quantify two edge indices with one paired quantifier. Keep the nine curves and
later walks indexed by their edge labels; a bare set of traces loses that data.

Implemented interfaces (the realization and continuous obstruction statements
are defined, but their proofs remain unavailable):

- `k33EmbeddingC(A,B,F)` — the continuous input just described.
- `rectilinearK33C(A,B,W)` — valid vertex-list walks with the same endpoints and
  intersection condition; self intersections within one walk are allowed here.
- `gridK33C(A,B,W,G)` — additionally vertex-simple and all edges belong to one
  finite real coordinate grid G.
- `k33-grid-realization`: an embedding supplies G and W satisfying `gridK33C`.
- `continuous-k33-obstruction`: `k33EmbeddingC(A,B,F) => false`.

A suggested X/Y layout is X=(A,B), Y=F; the realization returns (G,W).
Every predicate must include the needed list/function validity and exact domains.
Definitions belong in `definitions/jordan/`; no prover callbacks in builders.
Use list operations and ordinary function evaluation throughout.

The step-4 consumer can select six distinct points and nine arcs satisfying this
contract. Its arcs need not already be polygonal or have straight ends. We do
not request tangents, local monotonicity, or a uniform modulus as input.

## 3.1 — Fix the contract and close its grid consumer

**Output:** definitions above and `grid-k33-family-obstruction`.

Given `gridK33C`, set hubs u=A(0), v=A(1), external point z=A(2), marks B(j).
Form Pj by joining W(0,j) to reverse(W(1,j)). Orient P0 from u to v and reverse
P1,P2 to match the exact existing theorem. The constituent edges have distinct endpoints; the adapter uses the nonempty
version of the three-arm theorem, so it needs no count arithmetic to establish
that the concatenation has at least two edges. Prove vertex simplicity,
endpoint-only arm intersections, and that B(j) is in the interior of Pj.
Use trace(W(2,j)) as the connected attachment to mark B(j). It avoids the other
two arms. Apply `nonempty-three-arcs-grid-connected-obstruction`.

**Reuse:** `concat-walk-simple`, `concat-walk-edges`, `concat-walk-trace`,
`reverse-walk-simple`, `reverse-grid-walk-edges`, `reverse-walk-trace`, walk
endpoint/count laws, and the checked three-arm obstruction.

**Finish gate:** independently check the implication for the new grid predicate,
not a reduction with the three-arm premises still assumed. Inspect the continuous
input and final realization together. This establishes the exact downstream
interface before doing new analytic work. Update the source-search catalogue and
add a focused embedding test package. No new approximation theorem is claimed.

### 3.1 verification and cost

Implemented in [definitions/jordan/embeddings.c](../../definitions/jordan/embeddings.c)
and [prover/jordan/embeddings.c](embeddings.c). The existing connected-attachment
proof now has a shared implementation for the original and nonempty-arm laws.
No extra axiom, geometric premise, or assumption of the desired conclusion.

The public binary layouts are X=(A,B), Y=F/W, and X=(A,B), Y=(G,W) for grids.
`k33VerticesC` checks list validity, exact domain 3, complex values and all fifteen
inequalities. The edge family is a function with exact domain `3 × 3`.
Grid coordinates are finite subsets of the reals. Quantified indices are
explicitly reconstructed as pairs before evaluating the family; the definition
does **not** assume `pair(p0(b),p1(b)) = b` for arbitrary b.

The grid proof extracts and caches the nine walk records, index inequalities,
vertex inequalities and edge-contact laws. Each reversed/concatenated walk keeps
its endpoint and trace equations. Intersections reduce to the original incidence
conditions, and connectedness comes from the existing simple-grid-walk arc and
path-image lemmas. The three A(2)–B(j) attachments finish the theta contradiction.

All results pass continuation, fresh construction, reuse, and independent checking.
Measured sequentially after the consolidated accessibility theory:

| Theorem | Exported steps | Generated calls | Own calls | Named preparation | Bytes |
|---|---:|---:|---:|---:|---:|
| Nonempty connected obstruction | 10,841 | 81,140 | 8,322 | 72,812 | 138,656 |
| Grid-family obstruction | 138,238 | 195,234 | 195,228 | 0 | 1,840,719 |

Six calls per row are outside the named theorem. The first row's preparation
builds the already implemented nonempty theta separation chain. It is not new
K3,3 incidence reasoning. The adapter's generation profile is 23,202 calls for
labelled incidence, 59,267 for the arms and external point, and 112,556 for the
arm contacts, connected attachments and assembly (209 other calls).
The largest repeated work is binder instantiation and conditional incidence
rewriting; no numerical search, geometry search or analytic approximation occurs.

The final result from bare one-universe axioms exports **2,387,972 steps /
24,221,773 bytes** (4,249,597 generated calls). Saved-result reuse exports four
steps. Reports: `build/proof-dev/embedding-final/report.json`; use
`proof-dev.py latest topology` for the retained continuation.

```sh
python3 tests/test-jordan-embeddings.py --report build/proof-dev/embedding-final
python3 tools/proof-plan.py prover/jordan/embedding-plan.json \
  --report build/proof-dev/embedding-final
```

At milestone 3.1, the focused regression checked the printed contracts and
confirmed that `k33-rectilinear-realization`, `k33-grid-realization` and
`continuous-k33-obstruction` rejected proof generation as unimplemented.
These targets were subsequently completed in 3.9–3.11.
All 1,059 Jordan definitions, module-isolation and source-index tests pass.
The original `three-arcs-grid-connected-obstruction` also passes all three
verification modes after sharing its implementation with the nonempty version
(`build/proof-dev/embedding-theta-regression/report.json`). Next: **3.2**.

## 3.2 — Choose vertex collars

**Output:** `k33-vertex-collars`, returning one common positive radius for the six
vertex squares. This specializes the planned six radii without weakening any
avoidance or disjointness condition.

For an arc e from p to q, its image on [1/2,1] is compact and omits p; its image
on [0,1/2] omits q. For each vertex also exclude all nonincident edge images and
the other vertices. Compact-point separation gives a positive radius avoiding
this finite collection. Reduce radii so the six closed squares are pairwise
disjoint. Keep strict margins; use a smaller closed square than the open
neighborhood initially supplied by separation.

Return all avoidance facts with the radii. In particular the two arc tails
above stay strictly outside the appropriate closed square. This prevents late
returns to a starting collar at or after time 1/2 and early visits to an ending
collar at or before time 1/2; do not assume an arc initially exits a square only once.

**Reuse:** `arc-compact`, `arc-subarc`, compactness of images of closed parameter
intervals, `compact-point-separation`, finite positive-minimum machinery, and
metric square/rectangle membership. State one finite avoidance lemma if existing
interfaces do not already package the common radius.

**Finish gate:** the radii are constructed from only the embedding premises.
No chosen radius or separation bound remains an extra hypothesis.

### 3.2 verification and consumer interface

Implemented in [definitions/jordan/collars.c](../../definitions/jordan/collars.c)
and [embedding-collars.inc](embedding-collars.inc), sharing the labelled incidence
records from 3.1. All three new laws pass fresh, continuation, reuse and independent
checking. The hypothesis of the final theorem is just `k33EmbeddingC(X,Y)`.

`k33VertexObstaclesC(X,Y)` returns six sets in the right-nested tuple order
A0,A1,A2,B0,B1,B2. Each is a balanced union of fourteen contributions: nine arc
images (remote closed half for incident edges, full image for other edges) and
singletons of the other five vertices. `k33-vertex-avoidance` proves compactness,
exclusion of its own vertex, and membership of every other vertex. This named
interface keeps the incidence proof out of later metric arguments.

`k33VertexCollarsC(X,(Y,r))` says r is a positive real, every closed square of
radius r is contained in the corresponding obstacle's plane complement, and
all fifteen pairs of squares are disjoint. Thus all nonincident arcs, the remote
halves of incident arcs, and the other vertices are avoided. The squares are
actual `closedSquareC(vertex,r)` sets, not unspecified neighborhoods.

For each vertex, `closed-point-ball` supplies an avoiding doubled ball. Let δ
be the minimum of those six radii, and choose positive r with 2r ≤ δ. The
square/ball sandwich puts each r-square inside the δ-ball. The
`ball-complement-gap` bound separates that ball from the obstacle by at least δ;
every other center belongs to the obstacle. A point in both vertex squares would
therefore be at distance at least δ and less than 2r from the other center,
a contradiction. No extra metric or radius assumption is retained.

The midpoint replaces the planned thirds. This uses `unit-midpoint` directly
and gives the exact sufficient trimming order **0 < s < 1/2 < t < 1**. Neither
this step nor the next requires a fixed positive gap between two preselected
cut parameters. Both remote halves exclude the midpoint from their endpoint
collars, so last/first contact is strictly on the appropriate side.

Measured sequentially after the 3.1 state:

| Theorem | Exported steps | Generated calls | Own calls | Named preparation | Bytes | Generation seconds |
|---|---:|---:|---:|---:|---:|---:|
| `arc-remote-halves` | 5,292 | 9,145 | 9,139 | 0 | 67,612 | 0.52 |
| `k33-vertex-avoidance` | 137,453 | 204,858 | 204,852 | 0 | 1,830,766 | 3.48 |
| `k33-vertex-collars` | 57,438 | 79,002 | 72,209 | 6,787 | 753,925 | 0.87 |

Six calls per row lie outside named builders. Sequential total: **200,183
exported steps / 293,005 generated calls / 2,652,303 bytes**. The final fresh
certificate from one-universe axioms has **1,245,845 exported steps /
2,130,000 generated calls / 12,603,400 bytes**. Reuse exports four steps per
result. These fresh totals include their own prerequisites, not the whole
previous Jordan development.

Report and continuation: `build/proof-dev/collars-verify2/` (final state
`k33-vertex-collars-theory.umd`). All 1,062 definition checks, source-index and
module-isolation checks pass. The original grid-family adapter was also checked
fresh after sharing its input extraction with the continuous case.

```sh
python3 tests/test-jordan-embeddings.py --package collars \
  --report build/proof-dev/collars-verify2
python3 tools/proof-plan.py prover/jordan/embedding-plan.json \
  --report build/proof-dev/collars-verify2
```

Workflow: theorem cards found the existing doubled-ball gap and midpoint
interfaces; no new compactness or metric theory was needed. Fresh verification
caught a missing explicit `fol_prove_constant(unitInterval)` preparation hidden
by continuation. Local expression friction was at named obstacle/projection
boundaries: each balanced obstacle union is aligned once, and the next proof
reads the named conjunct groups rather than unfolding them repeatedly. The
incidence applications remain the largest cost (universal elimination accounts
for 37,050 inclusive calls in the obstacle proof); no optimization benefit is
claimed merely from the exported/generated difference.

## 3.3 — Trim arcs at the collars

**Output:** a general two-ended collar-trimming lemma and `k33-trimmed-middles`.

On the initial half of an edge, select the last contact with its starting
closed square. On the final half, select the first contact with its ending
closed square. Prove attained parameters 0<s<1/2<t<1 and boundary membership
at s,t. Membership in the square interior would, by continuity, contradict
lastness/firstness. The subarc on [s,t] therefore meets the union of all collars
exactly at those boundary contacts.

Use first-contact on a reversed subarc to obtain last contact rather than
building a second compact-extremum theory. Return subarc endpoint/image equations,
simplicity, compactness and connectedness. Derive distinct contacts for the three
edges at one vertex from the original intersection condition.

**Reuse:** `curve-contact-compact`, `closed-real-first-contact`,
`first-contact-restriction`, reversal, `subarc-endpoints`, `arc-subarc`,
`subarc-contained`, and the closed/open square interfaces.

**Finish gate:** actual trimmed witnesses for all nine edges, including strict
avoidance of closed collars by their open interiors. This is stronger than
merely avoiding the six center points.

### 3.3 verification and consumer interface

The four new theorems pass continuation, fresh construction, saved-result reuse
and independent checking. `k33-trimmed-middles` assumes only the original
embedding and constructs a radius and its named function family on `3 × 3`.
All nine evaluations, exact two endpoint contacts, nonincident-collar avoidance,
and eighteen distinct-contact inequalities are checked. No trimming or choice
of contacts is an extra premise.

The general proof uses first contact of the original and reversed arcs. The
existing least-contact theorem gives minimality; reversal turns one minimum
into the required last contact. Remote-half avoidance forces s<h<t. Open
neighborhood membership at the original endpoints forces 0<s and t<1.
The contact cannot lie in the open collar: the first-contact arc's
endpoint-deleted trace is dense in its whole trace, so an open neighborhood
would contain an earlier contact. This reuses the existing closure theorem
instead of developing another parameter-extremum or continuity argument.

For the retained subarc, every intersection with a collar has a parameter both
above and below its extremal contact; antisymmetry identifies it. The usual
subarc image and endpoint laws then provide the exact singleton intersection.
The adapter applies this result nine times. Each contact is on its original
edge and outside its vertex's open square. If two incident contacts coincided,
the original embedding's intersection law would force them to equal the common
vertex, which lies in that open square: contradiction.

Sequential measurements from a freshly rebuilt **3.2 collar theorem**:

| Theorem | Exported steps | Generated calls | Target calls | Named preparation | Bytes | Seconds |
|---|---:|---:|---:|---:|---:|---:|
| First contact outside open subset | 141,115 | 215,165 | 3,411 | 211,748 | 1,844,651 | 0.323 |
| Two-ended trimming | 57,346 | 79,599 | 24,639 | 54,954 | 745,030 | 0.268 |
| Square neighborhood | 28,493 | 38,355 | 1,744 | 36,605 | 369,628 | 0.223 |
| Nine labelled middles | 167,150 | 241,406 | 225,317 | 16,083 | 2,194,299 | 1.176 |

Six generated calls per row are outside named builders. Totals: **394,104
exported steps / 574,525 generated calls / 5,153,608 bytes**. This baseline
contains only the dependency closure of the collar theorem, rather than the
entire previously developed accessibility library. Thus the named preparation
column includes rebuilding previously proved first-contact/subarc/rectangle
lemmas; it is not new trimming mathematics. Target calls total 255,111.
With the broader earlier continuation, the first two certificates were 5,355
and 19,782 steps; these are different baselines, not an optimization comparison.

The final theorem from bare one-universe axioms exports **1,673,204 steps /
16,956,579 bytes**, with 2,885,263 generated calls. Reuse is four steps. The
saved continuation retains 277,040 slots and clears 17,318 disposable facts
(294,484 slots on disk). All 1,066 definition, source-index and module tests pass.

The nine-edge profile has 65,341 inclusive calls for collar applications,
46,469 for middle applications, and 108,236 for contact distinctness plus final
packaging; remaining work includes input extraction and graph preparation.
These subdivisions include their lazy prerequisites and must not be added to
the named-preparation column again.

```sh
python3 tests/test-jordan-embeddings.py --package trimming \
  --report build/proof-dev/trimming-final2
python3 tools/proof-plan.py prover/jordan/embedding-plan.json \
  --report build/proof-dev/trimming-final2
```

Definitions: `trimming.c`, `embedding-trimming.c`; general proof:
`first-contact-trimming.inc`; adapter: `embedding-trimming.inc`.
[Interfaces](Interfaces.md#two-collar-trimming-33) gives the layouts.
The retained state is `build/proof-dev/trimming-final2/k33-trimmed-middles-theory.umd`;
use `proof-dev.py latest topology` if the retention policy moves on.

Workflow: existing first-contact, closure and graph interfaces avoided new
analytic machinery. Structured mismatch diagnostics caught the expanded
function/graph views at named-operation boundaries. The main performance fault
was a missing fold for the final predicate: existential packaging expanded the
whole contract, spending about 25 million calls before failing. Registering the
named predicate with the other local operators fixed the failure and removed
that repeated expansion. No new general tool was needed. Fresh/reuse checking
passed; managed retention kept the workspace around 1.6 GB. This supplied the continuation base for 3.4.

## 3.4 — Coordinates on a square boundary

**Output:** a named square-boundary parametrization with its proved interface.

Define the four-piece affine loop B on [0,1], successively visiting
(-1,-1), (1,-1), (1,1), (-1,1), (-1,-1), with equal quarter intervals.
Extend it constantly outside [0,1] to meet the global-continuity convention.
Prove continuity, sup norm exactly one, B(0)=B(1), injectivity on [0,1),
and that every boundary point has a unique parameter in [0,1).

The side midpoints B(1/8), B(3/8), B(5/8) are the three selected axial ports.
Use half-open side ownership at corners so each corner is assigned once. Package
translation and positive scaling using existing complex arithmetic.

**Reuse:** continuous affine curves, finite path concatenation or continuous
piecewise formulas, complex coordinate reconstruction, and real interval/order
laws. Prefer the construction whose existing parameter equations require less
unfolding; do not introduce trigonometry or a general circle theory.

**Finish gate:** boundary coverage and half-open injectivity, including the seam
and all corners. A drawing of the four sides is not enough for the next step.
This is one of the more substantial local algebra milestones.

### 3.4 implementation and checked interface

**Completed.** `rectangleBoundaryLoopC((a,b),(c,d))` is the clamped,
balanced concatenation of the bottom, right, reversed top and reversed left
coordinate segments. Each side takes one quarter of the unit interval.
For `a<b` and `c<d`, `rectangle-boundary-simple` proves it is a simple closed
curve; `rectangle-boundary-image` proves its image is exactly the closed
rectangle minus the open rectangle. Adjacent sides meet only at their shared
corner and opposite sides are disjoint. The reverse image inclusion explicitly
covers the four sides, including corners; no general polygon theorem is used.

`squareBoundaryLoopC(p,r)` specializes the spans to
`(Re(p)-r, Re(p)+r)` and `(Im(p)-r, Im(p)+r)`. This is the translated,
positively scaled square family, with the same quarter-interval convention.
`square-boundary-loop` supplies simplicity and exact boundary image for every
complex center and positive real radius. Thus continuity, the seam equality,
and injectivity on `[0,1)` are available through the simple-closed-curve
interface, without proving them again for each square.

`closed-curve-half-parameter` is a reusable seam-removal lemma: replace an image
witness at parameter 1 by parameter 0. `squareBoundaryParameterC((p,r),z)`
chooses a parameter in `[0,1)` whose value is z. `square-boundary-coordinates`
proves both existence and uniqueness under boundary membership. Choice is
therefore unambiguous even at corners; an independent piecewise inverse formula
is unnecessary. In particular, the bottom-left seam belongs to parameter 0,
not 1. `square-boundary-radius` and `square-boundary-value-radius` prove exact
sup-metric radius for boundary points and all unit-interval values, respectively.
For B = `squareBoundaryLoopC(0,1)`, `square-boundary-ports` proves
B(1/8)=(0,-1), B(3/8)=(1,0), and B(5/8)=(0,1).

The general rectangle interfaces are reusable outside this construction. The
closed-ball coordinate estimate is shared with topology; the exact positive
fraction calculation is exposed from the existing rational calculator.
The local port evaluator caches at most 128 closed expressions for one theorem;
its temporary applications are not retained as named library facts.

Verification: `build/proof-dev/square-verified/report.json` and
`make check-jordan-coordinates`. All nine laws are tested in continuation,
fresh, and saved-result reuse modes, with independent checking. The full
arbitrary-curve JCT is still pending. Next is **3.5**, not the final assembly.

### 3.4 measurements and workflow

From the freshly rebuilt 3.3 theory, in the order below:

| Law | Exported steps | Generated calls | Target own | Named preparation | Bytes | Generation wall s |
|---|---:|---:|---:|---:|---:|---:|
| `simple-closed-clamped` | 8,449 | 11,513 | 3,023 | 8,484 | 108,830 | 0.265 |
| `rectangle-boundary-simple` | 100,463 | 159,474 | 16,110 | 143,358 | 1,314,663 | 0.373 |
| `rectangle-boundary-image` | 27,123 | 42,628 | 31,658 | 10,964 | 350,430 | 0.323 |
| `square-boundary-loop` | 1,588 | 2,148 | 2,142 | 0 | 20,881 | 0.319 |
| `closed-curve-half-parameter` | 4,381 | 6,614 | 6,608 | 0 | 55,941 | 0.275 |
| `square-boundary-coordinates` | 4,691 | 7,657 | 5,748 | 1,903 | 60,334 | 0.279 |
| `square-boundary-radius` | 4,199 | 6,125 | 6,119 | 0 | 53,363 | 0.278 |
| `square-boundary-value-radius` | 1,436 | 2,472 | 2,466 | 0 | 17,767 | 0.282 |
| `square-boundary-ports` | 42,170 | 77,247 | 42,634 | 34,607 | 561,454 | 0.382 |

Totals: **194,500 exported steps / 315,878 generated calls / 2,543,663 bytes**.
The generated calls partition into **116,508 target**, **199,316 named
preparation**, and **54 outside named builders**. Generation wall time summed
across the nine continuation processes is 2.731 s (including their state
loading). This is incremental library growth beyond the 3.3 state, not the size
of a standalone certificate including arithmetic and topology preparation.
Each saved-result reuse exports four steps. Every law also passes separately
from bare one-universe axioms; those overlapping full costs are in the report.

The rectangle simplicity assembly itself costs 16,110 calls; most of its
159,474 calls prepare existing arc/segment/concatenation facts. Exact boundary
coverage costs 31,658 own calls. There is no duplicate proof of simplicity for
squares. The local arithmetic cache reduced the port trial from 83,576 to
77,257 generated calls on identical input, with the same 42,168-step export.
The final sequence has slightly different sharing (77,247 / 42,170).

Scoped folding and structural mismatch diagnostics were useful at the half-open
parameter witness, which otherwise expanded into the real-set construction.
Fresh checking caught additive prerequisites being lazily built under local
folds; explicit preparation fixed it. Managed retention kept the workspace
around 1.5 GB. No kernel, axiom, or independent-checker changes were needed.

## 3.5 — Ordered connectors across a square annulus

**Output:** a reusable connector theorem for two ordered boundary parameters,
plus the single-connector endpoint and simplicity laws.

For r>0 and u,s in [0,1), define on [0,1]

```
R(t) = r(1+t)/2
H(u,s,t) = p + R(t) * B((1-t)u + t*s).
```

Outside this interval use endpoint extension. Show H starts at
p+(r/2)B(u), ends at p+rB(s), and has distance R(t) from p. Hence it is injective,
and its interior is strictly between the two square boundaries. If u<u' and
s<s', prove the traces of H(u,s) and H(u',s') disjoint: equal points force equal
distance, then equal t, then equal B-parameter; strict order of the interpolated
parameters contradicts that. Use nonnegative-scalar homogeneity of the sup
metric, proving it once if the library only exposes a weaker form.

**Dependencies:** 3.4 and real/complex algebra. No Jordan theorem is used.

**Finish gate:** exact trace disjointness for two different connectors, not only
inequality at the same parameter. The same-time reduction is the purpose of
the radial formula. Derive the two-connector law once for later specialization.

### 3.5 implementation and verification

**Completed.** `annulusConnectorC((p,r),(u,s))` uses the existing affine
segment parameter graphs for radius and boundary interpolation, the clamped
unit-square loop, and a new reusable pointwise curve-scaling combinator.
`annulus-radius-formula` proves that the affine radius is exactly r*(1+t)/2.
Endpoint formulas explicitly use r/2 and r. Radius control, injectivity,
global continuity, strict interior bounds and full trace disjointness all have
named checked laws; see [the interface](Interfaces.md#square-annulus-connectors-35).

For disjointness the two image witnesses initially have different times. Equal
points give equal distances to p; injectivity of the increasing radius segment
gives equal times. Positive homothety injectivity gives equal unit-square
values, then half-open boundary injectivity gives equal boundary parameters.
Strictly ordered interpolation contradicts that equality. No implicit
same-parameter assumption or planar separation theorem enters this proof.

The analytic preparation includes exact sup-metric homogeneity and a product
continuity bound. Continuity of a real scalar curve times a unit-bounded
complex curve is proved once with epsilon estimates; connector assembly uses
that result rather than repeating estimates or expanding function graphs.

All nineteen laws pass continuation, fresh construction from one-universe
axioms, saved-result reuse (four exported steps each), and independent checking.
Reproduce with `make check-jordan-annulus`. Report:
`build/proof-dev/embedding-test-1795019022336751399/report.json`.
The source index, module isolation and all **1,094 definition-only challenges**
also passed. At that milestone the remaining continuous-K3,3/Jordan
challenges were still unavailable.

### 3.5 costs and workflow

Starting from the rebuilt 3.4 square-boundary package, in this order:

| Law | Exported steps | Generated calls | Bytes | Generation wall s |
|---|---:|---:|---:|---:|
| `maximum-nonnegative-scale` | 2,389 | 3,358 | 31,646 | 0.173 |
| `absolute-nonnegative-scale` | 192 | 261 | 2,478 | 0.122 |
| `plane-similarity-distance` | 3,376 | 4,924 | 43,929 | 0.173 |
| `plane-similarity-radius` | 958 | 1,424 | 12,534 | 0.172 |
| `plane-similarity-injective` | 1,400 | 1,904 | 17,669 | 0.122 |
| `plane-similarity-mixed-bound` | 6,059 | 9,482 | 79,193 | 0.174 |
| `scaled-curve-value` | 714 | 838 | 9,081 | 0.126 |
| `scaled-curve-map` | 2,496 | 4,262 | 31,314 | 0.128 |
| `continuous-scaled-unit-curve` | 12,894 | 18,148 | 167,330 | 0.180 |
| `unit-square-global-radius` | 2,165 | 3,488 | 28,019 | 0.184 |
| `segment-half-range` | 2,803 | 4,680 | 34,769 | 0.184 |
| `segment-parameter-ordered` | 3,240 | 4,306 | 41,614 | 0.187 |
| `annulus-radius-formula` | 3,251 | 4,555 | 41,714 | 0.188 |
| `annulus-connector-radius` | 4,462 | 6,589 | 59,072 | 0.188 |
| `annulus-connector-endpoints` | 6,042 | 9,510 | 77,359 | 0.190 |
| `annulus-connector-injective` | 3,786 | 5,968 | 48,667 | 0.193 |
| `annulus-connector-arc` | 3,883 | 5,305 | 48,992 | 0.197 |
| `annulus-connector-interior` | 7,250 | 13,813 | 94,624 | 0.201 |
| `square-annulus-connectors` | 12,754 | 20,573 | 165,224 | 0.203 |

Total: **80,114 exported steps / 123,388 generated calls / 1,035,228 bytes**.
Generated calls partition into **121,336 target**, **1,938 named preparation**,
and **114 outside**. The nineteen continuation runs take 3.284 seconds of
summed generation wall time, including loading their states. These are
incremental costs; independently constructed fresh certificates include the
arithmetic/topology prerequisites and overlap heavily.

The largest reusable addition is pointwise curve continuity (12,894 exported
steps). Full trace disjointness costs 12,754, and arc assembly after preparation
costs 3,883. The affine-radius formula uses a kernel polynomial equality after
normalizing its two real inputs, not low-level cut arithmetic.

Cost review removed unnecessary square simplicity/radius preparation from
endpoint evaluation. On bare axioms its generated calls fell from 1,400,069 to
764,892; the certificate changed only from 444,925 to 444,663 steps. This removes
work the exporter was already dropping. Incremental endpoint cost is unchanged
because the preceding metric laws already supply those prerequisites.

Fresh/continuation/reuse checks were essential: a saved substitution recipe
exposed the graph body of the scale combinator at the clamp boundary, while a
fresh build kept its name. Explicitly aligning that one constructor fixed the
continuation failure. Another mismatch came from applying generic typed
normalization to an arithmetic expression; using its existing operation closure
equation directly avoided expansion. Structured diagnostics and narrow module
rebuilds helped; no new broad automation was necessary. Clang-format sorts
include fragments by default, so preserve the dependency order in the proof
translation unit when formatting. Managed artifact retention kept the workspace
around 1.5 GB. No kernel, axioms or independent checker were changed.

The next milestone was **3.6**, the three-arm fan and radial prefixes, with original labels
retained through ordering. This milestone does not complete step 3 or JCT.

## 3.6 — A local three-arm replacement

**Output:** `square-three-arm-fan` for any three distinct boundary contacts.

Order their parameters s0<s1<s2 using real linearity. Match them to fixed ports
u0=1/8,u1=3/8,u2=5/8, and use 3.5. Prefix each connector with the straight axial
segment from p to its inner port. Different initial segments meet only at p;
connectors avoid their interiors by the radial inequalities. Return the inverse
permutation so each arm still has its original edge label.

Prove all arm traces lie in the outer square, meet its boundary only at their
assigned contact, and meet each other only at p. Return the straight initial
segments and connector traces separately. Use one permutation argument for the
three labels; do not copy the analytic proof for six possible orders.

**Finish gate:** all three arms together, with proved intersections, supplied
for arbitrary boundary contacts including corners. No ordering assumption may
remain on the original labelled input.

### 3.6 completion and measurements

**Complete (2026-11-18).** `square-three-arm-fan` is checked for arbitrary
three distinct boundary contacts, including corners. Each returned record
`(innerParameter,outerParameter)` is in the original contact order. It supplies
an axial prefix, an arc connector with matching endpoint, containment in the
closed square, exact outer-boundary contact, and intersections only at the
center. See [the precise contracts](Interfaces.md#square-three-arm-fan-36).

The ordered fan geometry is proved once. A six-order wrapper applies that
checked theorem and permutes its records; it does not repeat the geometric
proof. Prefix/connector separation follows from radius bounds, and distinct
rays are recovered using positive homothety and half-open loop injectivity.

All sixteen new laws pass **fresh, continuation, and saved-result reuse** with
independent certificate checks. Reuse exports four steps per law. The full
1,110-challenge definition suite, source index (1,103 implemented bindings),
and module-isolation checks pass. Kernel, axioms and independent implementations
are unchanged. Run `make check-jordan-fan` to reproduce the package.

Incremental to the complete 3.4/3.5 library:

| Law | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| `plane-similarity-surjective` | 3,068 | 4,352 | 39,489 |
| `closed-square-metric` | 3,735 | 5,297 | 48,636 |
| `open-square-metric` | 501 | 757 | 6,520 |
| `scaled-square-coordinates` | 4,629 | 6,753 | 58,890 |
| `annulus-trace-radial` | 7,790 | 14,041 | 101,199 |
| `square-port-frame` | 13,433 | 26,013 | 177,181 |
| `square-spoke-value` | 1,015 | 1,345 | 13,017 |
| `square-spoke-endpoints` | 3,234 | 4,656 | 42,143 |
| `square-spoke-radius` | 2,390 | 5,215 | 31,030 |
| `square-spoke-trace-ray` | 4,601 | 7,865 | 59,247 |
| `square-spokes-meet` | 9,397 | 14,028 | 121,129 |
| `spoke-connector-contact` | 8,486 | 13,683 | 108,841 |
| `curve-image-extensionality` | 3,006 | 4,555 | 37,895 |
| `square-spoke-axes` | 24,307 | 37,005 | 316,736 |
| `ordered-square-fan` | 23,568 | 46,463 | 309,500 |
| `square-three-arm-fan` | 34,626 | 55,494 | 457,406 |

**Total: 147,786 exported steps / 247,522 generated calls / 1,928,859 bytes.**
Generation took 3.21 wall seconds / 2.34 CPU seconds across these processes.
The generated calls partition into 237,996 selected-builder work, 9,430 nested
named preparation, and 96 outside named builders. These incremental figures
exclude the earlier library construction; a fresh final theorem from axioms
exports 973,621 steps (1,794,688 generated calls / 9,832,462 bytes), including
its required set, arithmetic and topology dependencies.

Report: `build/proof-dev/embedding-test-1795021074925093309/report.json`.
Baseline: `build/proof-dev/fan-complete-baseline/report.json`, which prepares
all of 3.4 on the rebuilt 3.5 package. In particular, the older port and boundary
coordinate theorems are **not** charged to the new fan geometry. Detailed
reports are subject to the usual bounded retention policy.

**Workflow:** the typed radial contracts eliminated a second coordinate-case
proof of intersections. Trace extensionality made axial-prefix identification
a scalar polynomial calculation. The named getters allowed all six order
branches to share the geometric theorem. Fresh checking caught a lazy
order-reversal recipe being built inside client folds; its preparation now
precedes those scopes. An expression-builder test also caught a C compound
literal escaping a loop iteration; loop bodies now materialize their terms
before retaining them. The existing tools supplied useful failure locations,
independent checks, per-theorem costs and automatic artifact pruning; no new
tool layer was needed. Future assembly should consume the arm contracts while
keeping their analytic definitions folded.

## 3.7 — Assemble straight-ended middles

**Output:** `k33-straight-ended-network`, using 3.2, 3.3 and 3.6.

At all six vertices use the local fan. For each edge e, let its two protected
spokes run from its endpoint vertices to the selected inner ports. Let M(e)
be the union of the two connector traces and its retained original middle.
Return the endpoints, the two one-edge walks for the spokes, and the family M.
Prove:

- each M(e) is compact and connected and contains the two inner ports;
- M(e), M(d) are disjoint for distinct edges, including incident edges;
- M(e) avoids every vertex and every spoke belonging to another edge;
- different spokes meet exactly at their shared graph endpoint, if any;
- each M(e) meets its own spokes only at its two inner ports.

These follow from the collar exclusions and fan intersection laws. Preserve
these witnesses in one payload rather than dropping them behind separate
existential conclusions. Connected compact middle sets suffice downstream;
there is no need to prove an extra global simple-arc parametrization for their
three-part union.

**Finish gate:** the full network, with no unproved simultaneous-choice or
intersection invariant. This is assembly of earlier local geometry, not a new
planar-topology argument.

### 3.7 completion and measurements

All simultaneous obligations above are now checked. The witness is the shared
`(radius, fanTuple6)` payload; the spokes and middle family are definitions from
it, so no separate existential choices can drift apart. See
[the exact layout](Interfaces.md#straight-ended-network-37).

Measured from a state containing `square-three-arm-fan` and
`k33-trimmed-middles`, with each new result retained for the next:

| New theorem | Exported steps | Generated calls | Certificate bytes | Generation seconds |
| --- | ---: | ---: | ---: | ---: |
| `square-fan-arm-geometry` | 7,427 | 10,432 | 93,706 | 0.264 |
| `k33-fan-assignment` | 38,484 | 65,317 | 499,664 | 0.319 |
| `k33-straight-ended-network` | 769,948 | 1,163,783 | 10,157,196 | 4.229 |
| **Total** | **815,859** | **1,239,532** | **10,750,566** | **4.812** |

For final assembly, generated work partitions into 177,555 named preparation,
986,222 target work and 6 outside calls. Its instrumented phases are:

| Phase | Generated calls (including lazy preparation inside the phase) |
| --- | ---: |
| Input and spoke contracts | 200,797 |
| Indexed family | 35,975 |
| Compact connected middles | 14,543 |
| Middle disjointness | 298,447 |
| Vertex avoidance | 38,982 |
| Middle/spoke contacts | 203,586 |
| Spoke/spoke contacts | 143,719 |

These phases are disjoint but do not include all prerequisite loading and final
packaging. They are not additional to the preceding partition. Fresh assembly,
including the entire required library, exports 3,837,824 steps and generates
8,048,603 calls; saved-result reuse exports four steps. All three new laws pass
fresh, continuation and reuse checks. The report is
`build/proof-dev/embedding-test-1795022714994281340/report.json`.

**Efficiency and workflow.** Cache the finite leaf-intersection table, then
assemble unions from proved generic set recipes. Packaging the repeated
excluded-singleton argument as `set_disjoint_point` saved 36,351 exported steps
(4.5%) on a controlled same-input assembly comparison (806,063 to 769,712).
The package table uses a different, explicitly prepared baseline. The other
reusable recipes are `set_disjoint_union` and `set_singleton_upper_equal`.

Fresh verification exposed a list range-law caller expecting an unfolded
`function` premise even when the loaded recipe retained its name. The caller
now matches the actual theorem premise; `list-concat-image` also passes a
separate finitary fresh/continuation/reuse regression. Shared definition terms
removed a redundant unary application at the raw-X projection boundary.
The remaining cost is mostly the finite incidence table, not new analytic
geometry. The managed runner supplied phase measurements and retained only
bounded checkpoints. Definition-only checks caught an over-eager shared layout
builder; it now constructs just the assignment, middle-family or complete view
needed by the caller, so challenge dumps have no unused-definition warnings.
All 1,113 definition challenges and source-index/module-isolation checks pass. No new axioms or unchecked geometric assumptions were used.

## 3.8 — Disjoint open corridors

**Output:** a general finite compact-neighborhood lemma and its specialization
to the straight-ended network.

For a finite indexed family of pairwise disjoint compact sets M(e), and compact
forbidden sets K(e) disjoint from M(e), construct open U(e) containing M(e), with
U(e) pairwise disjoint and U(e) disjoint from K(e). Positive separation of each
pair and a finite positive minimum give a single small radius. Take unions of
balls of that radius around M(e); the triangle inequality proves disjointness.
For this consumer K(e) is the union of all other edges' spokes and all vertices.

**Reuse:** `compact-metric-separation`, finite minima, finite compact unions,
open unions and the sup-metric triangle inequality. Handle an empty finite
collection by a default positive radius in the generic helper if needed.

**Finish gate:** actual open neighborhoods simultaneously satisfying all the
exclusions. There is no claim that arbitrary proximity preserves an embedding.
Do not require U(e) itself to be connected: its connected subset M(e) already
puts the two ports in the same open-set component.

### 3.8 completion and measurements

The generic result is expressed as a finite set of compact disjoint **pairs**.
It provides one positive radius for which both tubes of every pair are open,
contain their respective source sets, and are disjoint. This is the finite
neighborhood contract above: put each pair of middles and each
middle/forbidden-set pair into the constraint set. It also allows forbidden
sets to be given by constituents instead of first proving a compact union.
The empty constraint family is covered by the existing positive-bound theorem.

For K3,3 the checked constraint set contains 36 middle pairs, 54 middle/vertex
singletons and 144 middle/other-spoke pairs. The result retains the 3.7 witness,
constructs the corridor function, and proves its nine evaluations and all 246
contract leaves. No additional geometric or simultaneous-choice premise is
assumed. See [the consumer interface](Interfaces.md#disjoint-open-corridors-38).

Starting from a state containing the complete 3.7 theorem, retaining each new
result for the next:

| New theorem | Exported steps | Generated calls | Certificate bytes | Generation seconds |
| --- | ---: | ---: | ---: | ---: |
| `metric-tube-open` | 2,358 | 3,408 | 29,028 | 0.617 |
| `metric-tube-contains` | 2,084 | 2,941 | 25,660 | 0.624 |
| `metric-tube-near` | 1,974 | 2,746 | 24,490 | 0.623 |
| `finite-compact-corridors` | 45,713 | 63,415 | 591,204 | 0.624 |
| `k33-disjoint-corridors` | 373,575 | 590,468 | 4,851,283 | 8.140 |
| **Total** | **425,704** | **662,978** | **5,521,665** | **10.627** |

For the general finite theorem, generated work partitions into 56,010 named
preparation, 7,399 target and 6 outside calls. For the network, the partition is
36,425 named preparation, 554,037 target and 6 outside. Its disjoint measured
phases are compact obstacles (17,409), finite constraint construction (170,939),
and simultaneous exclusions/final assembly (330,782). Prerequisite loading and
initial network unpacking also cost steps; phase costs include any preparation
inside those phases and must not be added to the preceding partition.

Fresh final construction, including the whole required library, exports
4,274,203 steps and generates 8,851,577 calls (43,496,616 bytes). All five laws
pass fresh, continuation and saved-result reuse; reuse exports four steps each.
All 1,118 definition challenges, source-index and module-isolation tests pass.
The report is `build/proof-dev/embedding-test-1795023504956036216/report.json`.

**Efficiency and workflow.** A controlled same-input comparison replaced
repeated universal introduction over singleton/union constraint sets with
`set_all_singleton` and `set_all_union` library recipes. Assembly fell from
684,051 to 373,439 exported steps (**45.4%**), 991,135 to 590,472 generated
calls, and 8,969,690 to 4,882,380 bytes; generation fell from 4.69 to 2.68 seconds.
Reports: `corridors-direct-controlled` and `corridors-shared-controlled` under
`build/proof-dev`. These use a separately prepared general-lemma state; the
package table above is the final full milestone baseline. Times are individual
observations including export and state saving, not controlled benchmarks.

The shared term view now has a corridor-specific construction mode to avoid
building unused contact/prefix-image nodes in the challenge dump. Fresh testing
caught lazy distance-zero preparation inside a local fold scope; that dependency
is now loaded before opening the scope. The tube-nearness proof similarly
prepares its order conversion first. Source discovery, finite layout reuse,
phase profiling and fresh verification sufficed; no new tooling layer was
needed. The main remaining repeated cost is finite constraint instantiation,
not the metric separation argument. No axioms or trusted code changed.

## 3.9 — Replace all middles by rectilinear walks

**Output:** `k33-rectilinear-realization`.

The two ports of M(e) lie in one component of U(e), by connectedness of M(e).
Use `connected-subset-rectilinear-joined`, obtained directly from the existing
rectilinear-component theorem, to join them inside U(e). Prefix/suffix the two protected axial spokes. Choose these witnesses
as a function on the nine edge labels and prove `rectilinearK33C`.

The corridors are disjoint and avoid other edges' spokes; the spokes already
satisfy the incidence intersection condition. Thus all distinct-edge contacts
are correct even if one replacement walk loops or re-enters its own spoke.
Do not prove unnecessary simplicity before common-grid refinement.

**Finish gate:** a complete rectilinear embedding family with the original six
vertices and no extra assumptions. Apply one parametrized joining lemma nine
times through a labelled choice graph, rather than duplicating its proof.

### 3.9 completion and measurements

**Checked.** `k33-rectilinear-realization` now derives the original
`rectilinearK33C` existential from `k33EmbeddingC`, with no additional premises.
The reusable joining lemmas live in `prover/topology/rectilinear-joining.c`;
the finite assembly is in `prover/jordan/rectilinear-realization.inc`.

The connected-middle theorem avoids an unnecessary detour through continuous
path joining. The protected-joining theorem concatenates the first spoke, an
interior walk, and the reversed second spoke, with a trace bound by their union.
Nine applications use the same corridor/network witness. Shared set recipes
reduce the 36 distinct-edge intersection bounds to the existing corridor/spoke
incidence table. A finite function graph and checked three-element index cases
supply the two universal clauses of `rectilinearK33C`. Reversed edge-pair facts
reuse the same intersection proofs. No simplicity or pair-eta assumption is used.

All three results passed fresh construction, continuation from 3.8, and saved
result reuse, with independent certificate checking. Each reuse exports four
steps. The continuation costs, excluding the existing 3.8 theory, are:

| Theorem | Exported steps | Generated calls | Certificate bytes | Generation seconds |
|---|---:|---:|---:|---:|
| `connected-subset-rectilinear-joined` | 32,405 | 44,468 | 416,002 | 0.67 |
| `protected-rectilinear-joining` | 88,430 | 142,078 | 1,147,441 | 0.77 |
| `k33-rectilinear-realization` | 279,919 | 472,024 | 3,636,969 | 4.73 |
| **Total beyond 3.8** | **400,754** | **658,570** | **5,200,412** | **6.18** |

For the two reusable joining laws, most generated work is lazy library
preparation: 43,564 and 137,505 calls respectively; their own builders use 898
and 4,567 calls. Main assembly preparation is 14,100 calls and target work
457,918 calls (six outside calls for each run). Its measured phase totals are
17,870 calls for nine joins, 65,580 for finite incidence, 66,888 for the indexed
family, and 178,786 for quantified incidence. These phase totals include any
nested preparation and omit setup/contract unpacking outside those phases.
Fresh final construction includes the preceding theory: 4,805,544 exported steps,
10,244,679 generated calls, 48,936,180 bytes.

Report: `build/proof-dev/embedding-test-1795024264946421201/report.json`.
Regression: `make check-jordan-realization`. Definition-only checks cover all
1,120 challenges; source-index and module-isolation checks also pass.

Workflow: the connected-component interface, network term view, balanced
conjunction unpacking, and phase profiles made this an assembly proof rather
than another geometry development. One failed attempt tried pointwise equality
congruence on a binder-defined intersection; transporting the pair through its
context-aware object body fixed it. The remaining sizeable cost is finite-index
quantifier packaging, not repeated analytic joining. No new tooling or axioms
were needed. Managed retention keeps only current checkpoints; workspace usage
remains about 1.6 GB.

## 3.10 — Refine and simplify on one common grid

**Output:** `k33-grid-realization` from only `k33EmbeddingC`.

Collect all vertex values of the nine finite lists. Their union is finite by
the consolidated list/function and finiteness library. Use its coordinate grid
and `walk-family-grid-refinement` to refine every walk on that same grid.
Then apply `walk-simple-reduction`, retaining the grid-edge predicate,
endpoints and trace containment.

A subset of an old trace cannot introduce a forbidden contact, and preserved
endpoints retain all required incidences. Distinct graph endpoints exclude
zero-edge results. Prove validity/finite real coordinates of the common grid
and return all nine simple walks, still indexed by their original labels.
Do not call a per-walk simplifier which silently chooses a different grid.

**Finish gate:** exactly the realization contract fixed in 3.1. Preserve the
common-grid witness. No face-preservation, integer coordinate change, or original
curve containment is claimed.

### 3.10 completion and measurements

**Checked.** `k33-grid-realization` now proves the original existential
`gridK33C` statement from only `k33EmbeddingC`. The single witness contains the
common grid and the family of nine simple walks, retaining all original labels.
No new geometric assumption or coordinate rescaling is used.

The reusable `walk-family-simple-grid-refinement` theorem first applies
`walk-family-grid-refinement` and then `walk-simple-reduction` with that same
grid's edge predicate. It works for any finite set of valid walks, including
the empty family. Each result keeps both endpoints and lies inside its original
trace. The K3,3 assembly collects the nine walks in a balanced finite set,
applies this theorem, and transports the 36 intersection bounds by intersection
monotonicity and subset transitivity. The 3.9 finite function-table machinery
now supports either rectilinear or simple grid walks; it supplies the quantified
family contract without a second implementation. Distinct original endpoints
exclude zero-edge results; the existing grid consumer derives this when needed.

The family-vertex membership proof contained one leftover projection from the
old `(length, graph)` walk representation. It now uses the whole list as the
vertex graph. Fresh checking exercises this corrected prerequisite and the
entire common-grid refinement chain.

Both new results pass fresh construction, continuation from 3.9, and saved
result reuse, independently checked. Each reuse exports four steps. Costs of
this package beyond the 3.9 theory are:

| Theorem | Exported steps | Generated calls | Certificate bytes | Generation seconds |
|---|---:|---:|---:|---:|
| `walk-family-simple-grid-refinement` | 169,473 | 262,511 | 2,209,544 | 0.92 |
| `k33-grid-realization` | 227,842 | 374,796 | 3,005,908 | 9.29 |
| **Total beyond 3.9** | **397,315** | **637,307** | **5,215,452** | **10.21** |

The reusable theorem's own builder uses 4,417 calls; 258,088 calls prepare
existing refinement/reduction dependencies. The final assembly uses 369,419
own calls, 5,371 preparation calls and six outside calls. Its measured phases
(inclusive, including any nested preparation) are:

| Phase | Generated calls |
|---|---:|
| Common finite family and coordinate grid | 9,474 |
| Nine simple refinements | 16,385 |
| Inherited intersection bounds | 67,893 |
| Indexed function family | 76,556 |
| Quantified incidence and final existential | 184,246 |

The remaining calls are setup outside these phases. Fresh final construction
includes all dependencies: 5,150,498 exported steps, 10,975,533 generated calls,
53,165,509 bytes. These times are observed runner measurements, not an isolated
benchmark. All 1,121 definition checks, source-index and module-isolation tests
pass. Fresh 3.9 was also rechecked after sharing its assembly machinery.

Report: `build/proof-dev/embedding-test-1795030245653990108/report.json`.
Regression: `make check-jordan-grid-realization`.

Workflow: exact existing refinement and reduction contracts were sufficient;
there was no new geometric proof to invent. Sharing the finite-family builder
and indexed-incidence assembly kept this stretch small. The remaining proof
cost is mostly finite indexing/quantifier transport, not loop removal. The only
mathematical-library repair was the obsolete walk projection noted above.
No new tools or axioms were needed. Managed artifact retention leaves the
workspace at about 1.6 GB.

## 3.11 — Close continuous nonplanarity

**Output:** `continuous-k33-obstruction` with only the continuous embedding
predicate as its premise.

Eliminate the witnesses from 3.10 and apply `grid-k33-family-obstruction` from
3.1. Export/check the full chain from bare one-universe axioms, from the saved
step-2 state, and by reloading the completed theorem. Check that no conditional
geometric helper was substituted for the final contradiction.

**Finish gate:** step 3 is complete only when this certificate passes. Update
Current.md to step 4, retain the new checkpoint, and retire older generated
artifacts under the normal retention policy.

### 3.11 completion and measurements

**Checked. Step 3 is complete.** The original `continuous-k33-obstruction`
statement is now proved: `k33EmbeddingC(X,F) => false`. The final builder in
`prover/jordan/embeddings.c` loads both completed dependencies, selects the
witness supplied by `k33-grid-realization`, and applies
`grid-k33-family-obstruction` to that exact witness. The predicates remain
folded; there is no geometric unfolding, additional premise, or new axiom.

Independent checking passed from bare one-universe axioms, the completed 3.10
state, a regenerated step-2 accessibility state, and saved-result reuse.
The original definition is unchanged; a regression checks its printed formula
and that the full `jordan-curve` theorem remains unavailable.

| Initial state | Exported steps | Generated calls | Certificate bytes | Generation seconds |
|---|---:|---:|---:|---:|
| Completed 3.10 | 910,081 | 1,518,330 | 11,985,694 | 46.71 |
| Completed step 2 (`jordan-curve-access`) | 2,144,336 | 3,836,562 | 28,323,900 | 28.03 |
| Bare one-universe axioms | 6,047,284 | 12,709,039 | 67,667,311 | 7.93 |
| Saved final result | 4 | 6 | 40 | 0.82 |

The certificate from 3.10 includes preparation of the existing grid obstruction;
its size is not the cost of the short final argument. Generated calls split as
1,516,603 named preparation, **1,721 final-builder calls**, and six outside calls.
From step 2 the corresponding split is 3,834,594 / 1,962 / 6; from bare axioms it
is 12,706,893 / 2,136 / 10. Unnamed lazy setup inside the builder accounts for
initial-state-dependent own costs. The observed times include state loading and
proof construction and are not an isolated comparison of the final argument.
No general per-lemma exported cost is inferred from these figures.

Verification report:
`build/proof-dev/embedding-test-1795030408185023326/report.json`.
Step-2 continuation report:
`build/proof-dev/nonplanarity-from-step2/report.json`.
Regression: `make check-jordan-nonplanarity`.

All 1,121 definition checks, source-index and module-isolation tests pass. The
source index now has 1,117 implemented builders. Workflow friction was minimal:
the exact realization contract fit the grid consumer, so the final assembly
needed no adapter or additional geometric lemma. Existing dependency loading,
fresh/reuse verification, and profiling supplied the checks and cost partition.
Managed retention leaves the workspace at about 1.6 GB.

Next is step 4, using reference accessibility to build a forbidden continuous
K3,3 embedding in each possible failure of Jordan separation. Neither that
construction nor the final `jordan-curve` theorem is claimed here.

## Work sizing, source layout and checks

Each numbered item has one consumer-level mathematical output and is intended
as one development stretch, including its directly necessary helper lemmas.
This is not a runtime guarantee. The new-geometry risk is concentrated in
3.3–3.6, especially the square boundary algebra and two-parameter disjointness.
If one of these exposes an actual missing mathematical premise, record that
specific gap; do not label the milestone complete after only adding helpers.
Later items must not become hidden new approximation arguments.

Prepare exact formulas and a small list of prerequisite theorem shapes at the
start of each item. Do not defer a witness, strict inequality, contact condition,
or matching of labelled endpoints to a later unspecified “assembly”.

Suggested implementation ownership:

- `definitions/jordan/embeddings.c` and `prover/jordan/embeddings.c`: indexed
  K3,3 contracts, grid consumer and assembly; split compilation units if needed.
- A square-boundary/fan module for 3.4–3.6, independent of K3,3.
- Existing first-contact/subarc modules for the reusable trimming result.
- Existing compactness/metric-family modules for disjoint open neighborhoods.
- Existing list, function, arithmetic and walk APIs; no parallel sequence type.

Use scoped named folds and retained named theorem interfaces. Instantiate local
geometry with arbitrary labels once; do not unfold all nine edge expressions.
Keep conjunction fields balanced, quantifiers paired, and witness payloads named.
New conditional equations should use the established rewriting path. Drop local
applications after their enclosing builder; retain the useful library laws.

For every milestone: checked continuation first, then fresh and saved-result
reuse, with independent certificate checking. Record generated calls, exported
steps/bytes and time; distinguish named preparation from the new target. Set
performance regression bounds from observed successful runs, not invented
kernel-step estimates. Inspect expensive repeated rewriting before adding caches.
Keep outputs in managed `build/proof-dev` and the workspace below 5 GB.

The machine-readable obligations are in [embedding-plan.json](embedding-plan.json).
The ledger's planned names do not register theorem builders or count as proof
facts. Check it with:

```
python3 tools/proof-plan.py prover/jordan/embedding-plan.json
```
