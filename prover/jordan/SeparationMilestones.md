# Step 4: separation of an arbitrary simple closed curve

Status: **4.1–4.16 checked; step 4 complete** (2026-11-19). Steps 0–3 are checked.
Step 5 is also complete: the unchanged `jordan-curve` challenge has passed fresh
independent checking. See [the completion record](Current.md).
This plan closes two independent obligations: at most two complementary path
components, and at least two. It does not assume either while proving the other.
Step 5 remains the final application of `jordan-from-path-components`.

The reference is [Hales's HOL Light development](https://github.com/jrh13/hol-light/blob/master/Jordan/jordan_curve_theorem.ml).
Search by theorem names below rather than unstable line numbers. The main guides
are `jordan_curve_no_inj3` and `jordan_curve_not_one_sided`. We adapt their geometry
to our existing parametrized arcs and labelled `k33EmbeddingC` interface; we do
not port their abstract graph isomorphism/enumeration infrastructure.

These are consumer-sized development stretches, not guaranteed time estimates.
Each must prove its advertised output, pass fresh/continuation/reuse and
independent checking, and report incremental exported/generated cost. Names in unfinished milestones are **proposed**, not evidence of implementation.
The [obligation DAG](separation-plan.json) distinguishes registered contracts from
contract-only tasks; independent checks are recorded below.

## Fixed final contracts

Write Q = curveImage(F), O = planeComplementC(Q), with `simpleClosedCurve(F)`.
Use the existing `pathJoinedC((p,q),O)` relation, including its reflexive case,
rather than introduce a new component or accessibility representation.

- Upper bound: `simpleClosedCurve(F) => atMostTwoPathComponentsC(O)`.
  This existing predicate says every triple in O contains a joined pair.
- Lower bound: `simpleClosedCurve(F) => exists (p,q). p,q in O &&
  not pathJoinedC((p,q),O)`.
- Step-4 output: `simpleClosedCurve(F) => exists (p,q).
  twoPathComponentsC(O,(p,q))` using the **existing** predicate. It includes the
  preceding separation and coverage of every z in O by p's or q's path component.

Keep the ambient complex plane explicit. All same-kind blocks of quantifiers
use paired arguments. Function families use the existing graph/list interfaces;
arcs remain continuous maps with unit-interval endpoint conventions.

## 4.1 — Restrict an arc between two closed targets

**Output:** `arc-between-closed-targets`, plus the two-arc joining corollary
needed by 4.2. Given an arc H meeting closed sets K,L, with
`image(H) ∩ K ∩ L = empty`, supply an oriented restriction J contained in H
that meets K exactly at J(0) and L exactly at J(1).
Global disjointness of K and L is unnecessary.

Choose preimages of one contact with each target; orient the intervening
restriction from K to L. Apply first contact with L, reverse, then first contact
with K. Reverse back. Retain the parameter interval and exact singleton contact
facts, not just existence of an unspecified path. Strictness follows from the
on-arc disjointness assumption. The corollary splices two arcs at a last/first
contact to join their distinct outer endpoints inside their union.

Reuse `first-contact-restriction`, `arc-subarc`, `subarc-contained`, reversal
and `arc-concat`; audit the exact existing names/contracts when implementing.
Reference: `simple_arc_end_restriction`.
**Finish gate:** both targets may be arbitrary closed sets and neither endpoint
of the original arc is required to lie in them.

### 4.1 completion and measurements

Checked: `arc-trim-closed-targets`, `arc-between-closed-targets`,
`arc-follow-boundary-contained`, and `two-arcs-join`. The existing
`arc-follow-boundary` statement is unchanged and is now derived by forgetting
containment from the stronger theorem, so the geometric proof is shared.

The general restriction retains a paired witness `(a,b)` of distinct original
unit parameters. Put `G = subarcC(H,(a,b))`. Its actual resulting curve is
`reverse(firstContactArc(reverse(firstContactArc(G,L)),K))`.
Both canonical first-contact parameters remain in these defined restrictions.
We do not flatten the nested affine parametrizations: the consumers need their
orientation, exact contacts and containment, all of which are proved directly.
No original-endpoint hypothesis or global disjointness of K,L was introduced.

`two-arcs-join` assumes two arcs have meeting traces and distinct outer endpoints
`F(0) != G(1)`. It returns an arc between those endpoints with trace in their
union, including the case `F(0)` already lies on the second arc. The input arcs
may overlap arbitrarily.

Incremental checked development costs (successive prerequisite-bearing states):

| Result | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| Endpoint-target trimming | 9,769 | 13,882 | 123,827 |
| Arbitrary closed targets | 11,812 | 16,771 | 151,145 |
| Boundary following with containment | 12,293 | 17,352 | 157,164 |
| Two-arc joining | 10,662 | 15,312 | 136,608 |

These are measured development runs, not hypothetical exclusive theorem costs.
The final fresh arbitrary-target certificate uses 1,155,756 exported steps,
including the real/topology/first-contact library; generation takes 1,984,558
calls, partitioned as 1,968,775 named preparation, 15,773 target, 10 outside.
Fresh two-arc joining uses 1,167,019 exported / 1,977,654 generated calls,
with 1,965,515 named preparation, 12,129 target, 10 outside. Each takes about
1.1 seconds in the measured fresh run (generation/export/state saving).

All five interfaces pass fresh one-universe construction and saved-result reuse;
the four new results were also independently checked during actual incremental
construction. Reuse exports four steps. The final package verification starts
from an already completed state, so its continuation rows measure retrieval,
not new proof construction.
Report: `build/proof-dev/closed-targets-verified/report.json`.

Profiling caught unneeded unfolding of named auxiliary operations in the joining
proof. Registering the appropriate folded views cut its export from 89,719 to
10,662 steps (88.1%) on the same input state. No new mathematical lemma was
needed for that saving. Unit-interval scalar calculations temporarily unfold
the interval; restore the constant's folded view before the final paired
existential introduction, to avoid expanding the real-set construction under
its binder.

## 4.2 — Protect one arm of a three-arm connection

**Output:** `three-arcs-protected-arm`. Input: arcs H0,H1,H2 from the same point
p to three leaves q0,q1,q2, each H_i avoiding the other two leaves. Output: arcs
with the same leaves and a possibly moved center c, all contained in the union
of the original traces, such that arm 0 meets arms 1 and 2 only at c. The other
two arms still avoid each other's leaves; they need not yet be disjoint.

Cut H0 at its last contact with H1∪H2 before q0. That tail is the protected arm.
The contact lies on H1 or H2; cut that arc there and use the two-arc joining
corollary to reach the remaining leaf without passing through the other leaf.
Handle contact at the original center separately, avoiding zero-length arcs.
Keep trace containment in the original union throughout.

Dependencies: 4.1 and existing subarc intersection/concatenation laws.
Reference: `simple_arc_sep3`. **Higher-risk stretch:** this is genuine path
surgery; merely drawing a Y or assuming paths were disjoint is insufficient.

### 4.2 completion and measurements

`three-arcs-protected-arm` is checked. The result preserves all three leaves,
all six exclusions of other leaves, and containment in the original trace
union. The first output arm meets each other output arm **exactly** at their
common center. The latter two arms may still overlap, as intended for 4.3.

The construction reverses H0, takes its first contact with the compact/closed
union of H1 and H2, and reverses that restriction back. This supplies the
protected tail and its exact contact with the whole union. When its center is
p, retain H1,H2. Otherwise the center lies on at least one of those traces and
cannot equal either leaf (it also lies on H0). Recenter that pair of arms at the
contact, and restrict the exact contact equation to their new traces.

Two reusable results support the construction:

- `arc-split-interior` explicitly uses `subarcC(H,(t,0))` and
  `subarcC(H,(t,1))`. For a unit parameter different from both endpoints, they
  are arcs from H(t) to the old endpoints, contained in H, meeting exactly at
  H(t), and each avoiding the other's outer endpoint.
- `two-arcs-recenter` takes mutually leaf-avoiding arms with common start and
  a chosen interior point of the first. Keep its outward piece and join its
  backward piece to the other arm using `two-arcs-join`. Both outputs have the
  chosen start, the old leaves, trace containment, and mutual leaf avoidance.
  This theorem is instantiated in both contact-location branches.

All branches return the same paired remaining-arm interface. Leaf transport,
three-arm validity, ambient containment, and singleton contacts are assembled
once after case elimination. On the same split-ready input, this factoring
reduced the final certificate (including recentering preparation) from
41,591 to **32,867 exported steps** and from 58,766 to **44,736 generated calls**;
bytes fell from 541,865 to 426,378. Reports:
`build/proof-dev/protected-arm-baseline/report.json` and
`build/proof-dev/protected-arm-factored/report.json`.

Measured sequential increments after the completed 4.1 theory:

| Result | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| `arc-split-interior` | 12,934 | 20,355 | 167,886 |
| `two-arcs-recenter` | 11,106 | 15,125 | 141,198 |
| `three-arcs-protected-arm` | 25,489 | 35,105 | 330,250 |

The final row has 34,140 target calls, 959 additional named preparation, and
6 outside calls. Its profile phases take 10,718 calls for first contact,
10,544 for the remaining arms, and 12,922 for final assembly; these are
inclusive phase costs, not separate exported-step counts. The remaining calls
are setup and theorem loading. Generation/export/state saving took about
0.87 seconds for this incremental run. Cost report:
`build/proof-dev/protected-arm-cost/report.json`.

All three results pass fresh one-universe construction and independent checking,
plus saved-result reuse (four exported steps each). The fresh final certificate
exports 1,279,037 steps / 12,930,049 bytes and generates 2,235,083 calls, including
2,202,198 named preparation, 32,875 target, and 10 outside calls. That run takes
about 1.32 seconds. Fresh and incremental target costs differ because their
available cached recipes and context laws differ. The final verification's
continuation starts from an already completed state and therefore measures
retrieval; the cost report above records actual incremental construction.
Verification: `build/proof-dev/protected-arm-verified/report.json`.
All 1,128 definition checks and source-index/module-isolation checks pass.

## 4.3 — Extract a disjoint three-arm star

**Completed and independently checked (2026-11-18).**

**Output:** `three-arcs-disjoint-star`, with the same input as 4.2. Supply a center
c and three nondegenerate arcs c→q_j, pairwise meeting exactly at c, contained
in the original union.

Starting with 4.2, cut arm 1 at its last contact v with arm 2. If v=c, retain the
protected arm and the appropriate tails. Otherwise split arm 2 at v and append
its v→c prefix to the protected c→q0 arm. The new arm 1 tail meets arm 2 only at
v. The old protected-intersection facts establish all remaining contacts.
Prove the moved center is different from all three leaves.

Dependencies: 4.1–4.2. Reference: `simple_arc_sep2`, `simple_arc_sep`.
**Finish gate:** arbitrary overlaps among the input arms are allowed; no finiteness
of their intersection sets and no prescribed preservation of the old center.

### 4.3 completion and measurements

The input is `threeArcArmsC((X,Y))`. The output witness J=(J0,(J1,J2))
satisfies `threeArcStarC(J)`, retains the three labelled leaves, and keeps each
trace in the original trace union. The star predicate states all three arcs,
the common start, its distinction from all three leaves, and all three exact
singleton intersections. The original center need not be preserved.

`protected-arcs-disjoint-star` performs the last-contact/split/append argument
above. `three-arcs-disjoint-star` composes it with 4.2 and transports endpoint
labels and trace containment. `arc-endpoints-distinct` is a reusable injectivity
consequence. No new axioms, finite-intersection assumption, or degenerate
subarc are used.

Measured sequentially from a freshly built 4.2 checkpoint:

| Result | Exported steps | Generated calls | Certificate bytes |
| --- | ---: | ---: | ---: |
| `arc-endpoints-distinct` | 2,514 | 3,806 | 31,469 |
| `protected-arcs-disjoint-star` | 29,427 | 43,148 | 379,559 |
| `three-arcs-disjoint-star` | 7,812 | 10,196 | 98,827 |
| **Total new development** | **39,753** | **57,150** | **509,855** |

These include preparation absent from that checkpoint. Generated named
preparation/target/outside counts are respectively 478/3,322/6, 4,098/39,044/6,
and 0/10,190/6. Fresh final construction from one-universe axioms exports
1,309,752 steps / 13,242,432 bytes (2,287,675 generated calls). All three
results also pass fresh and saved-state reuse checks; reuse takes four steps.
Report: `build/proof-dev/disjoint-star-verified/report.json`.

A measured alternative prepared the star contract from intersection bounds
as a separate theorem. Across the full chain it cost 42,068 exported steps
and 59,547 generated calls, versus 39,753 and 57,150 for direct assembly:
2,315 extra exports and 2,397 extra generated calls. Its two applications were
cheaper, but did not amortize preparation. The direct version was retained;
there is no second proof backend. Comparisons start from the same 4.2 input,
but per-result input dumps differ because the alternative adds a lemma.
Reports: `disjoint-star-baseline` and `disjoint-star-factored2`.

Source-index/module checks and all 1,131 definition checks pass. The
`disjoint-star` arc test package checks fresh/continuation/reuse evidence and
still rejects the four unimplemented final targets. The full earlier JCT
state is preserved separately in `disjoint-star-retained`; the benchmark
checkpoint intentionally contains only the dependencies of 4.2.

## 4.4 — Turn six overlapping stars into a labelled K3,3 embedding

**Completed and independently checked (2026-11-18).**

**Output:** `six-stars-k33-embedding`. Input: nine distinct junctions q_ij,
row arcs A_ij: a_i→q_ij and column arcs B_ij: b_j→q_ij, with:

- traces of different A rows disjoint;
- traces of different B columns disjoint;
- A_ij and B_kl meet only when (i,j)=(k,l), then exactly at q_ij.

Overlaps within one row or column are permitted. These conditions imply that
an arm avoids all other leaves in its own star. Apply 4.3 to the three row stars
and three column stars, keeping every new trace in its old star union. Concatenate
each new row arm with the reversed corresponding column arm. Prove that the six
new centers are distinct and that the nine resulting arcs satisfy the exact
`k33EmbeddingC` contract.

Dependencies: 4.3, `arc-concat`, shared finite function-family machinery.
Reference: `k33_planar_graph_data_expand`, `no_k33_planar_graph_data`.
**Finish gate:** an actual embedding witness, usable by
`continuous-k33-obstruction`; no new graph-minor or graph-isomorphism theory.

### 4.4 completion and measurements

`sixArcStarsC(X,Y)` stores the three row connections in X and the three column
connections in Y, each as a triple of triples. Thus A_ij is arm j of row i,
and B_ji is arm i of column j. Each triple starts together. The explicit
premises include the 18 arcs, matched endpoints, nine distinct junctions,
disjoint traces across distinct rows/columns, and the exact cross-side
contacts. Overlap inside a row or column remains unrestricted.

The proof constructs a `k33EmbeddingC` witness, not merely a contradiction.
It caches the six trace unions and their incidence, proves the leaf exclusions,
then applies 4.3 six times. `three-arc-star-arms` exposes all six other-leaf
exclusions from the star contract. Crucially, these exclusions eliminate the
wrong junctions after extraction: trace containment alone would not suffice.
The new centers form two length-three lists; concatenating the nine matching
pairs of arms gives the indexed function on `3 × 3`.

The existing rectilinear/grid finite incidence assembler now also supports
continuous arcs and an arbitrary vertex-list pair. The membership enumeration,
function-graph values and quantified incidence code are shared. Fresh independent
regression checks pass for both older realization paths.

Sequential measurements from the full retained 4.3 state:

| Result | Exported steps | Generated calls | Certificate bytes |
| --- | ---: | ---: | ---: |
| `three-arc-star-arms` | 4,407 | 6,644 | 56,679 |
| `six-stars-k33-embedding` | 328,031 | 520,856 | 4,297,013 |
| **Total new development** | **332,438** | **527,500** | **4,353,692** |

The embedding builder's generated calls split into 1,927 named preparation,
518,923 target and 6 outside. Its nonoverlapping top-level phase counts are:

| Phase | Generated calls |
| --- | ---: |
| Parse input and prove trace-union incidence | 37,804 |
| Extract the six stars | 65,723 |
| Build the vertex lists, typing and distinctness | 50,068 |
| Nine concatenations and their finite incidence | 128,227 |
| Indexed family and quantified embedding contract | 238,378 |
| Remaining setup/finish | 656 |

Fresh final construction from one-universe axioms exports 1,947,779 steps /
19,735,870 bytes and generates 3,470,119 calls, including all prerequisite
work. Both results pass fresh, continuation, independent checking and saved
reuse; reuse takes four steps. Report: `build/proof-dev/six-stars-final/report.json`.
The shared-assembler regression report is `six-stars-assembler-regression`.
Generation CPU time in this run was about 0.78 s for the leaf-exclusion lemma
and 12.40 s for the embedding from the large continuation state; fresh final
generation took 1.74 s. These timings include state handling/export and are
individual measurements, not a controlled performance comparison.

The dominant remaining cost is the finite-table-to-quantified-contract adapter,
not star extraction. It is now shared with the existing realization proofs;
further optimization should target that common interface rather than duplicate
geometric proofs. All 1,133 definition checks and source-index/module checks pass.

## 4.5 — Boundary cuts and three separated access windows

**Outputs:** `closed-curve-cut-points` and `closed-curve-three-windows`.
The first supplies complementary oriented arcs between any two distinct points
of Q. Choose half-open parameter preimages, order them, and apply the existing
`closed-curve-two-arcs`; swap the two already oppositely oriented arcs if necessary.

The second chooses three disjoint boundary subarcs S0,S1,S2 and a marked
interior point b_j of each. Use the parameter intervals [1/8,2/8], [3/8,4/8],
[5/8,6/8] and each restricted arc's midpoint. Prove trace containment in Q,
pairwise disjointness, and all accessibility hypotheses.

Dependencies: existing subarc, complementary-arc and numeral/rational laws.
Reference: `simple_closed_cut`, `jordan_curve_seg3`.
**Finish gate:** explicit parametrized witnesses, not merely three points of Q.
The arbitrary-point cut is also reused by the lower-bound branch.

### 4.5 completion and measurements

Both results are checked. `closed-curve-cut-points` returns an ordered pair
of complementary parametrized arcs, the first starting at the supplied p and
ending at q. The preimage of a seam endpoint is replaced with parameter zero;
the reverse parameter order swaps the ordinary and wrapped arcs. This avoids
an unnecessary curve reversal.

`closedCurveWindowsC(f)` is the explicit triple of restrictions to
[1/8,1/4], [3/8,1/2], [5/8,3/4]. `closed-curve-three-windows` proves
`threeBoundaryWindowsC(curveImage(f), closedCurveWindowsC(f))`. This records
three arcs contained in the boundary, three pairwise disjoint traces, marked
points at parameter 1/2 belonging to their traces, and their pairwise
distinctness. It also records that 1/2 belongs to the unit interval and differs
from both endpoints, exactly as required by `jordan-curve-access`.

The proof uses injectivity on the half-open unit interval and the existing
injective-image disjointness theorem. Fraction calculations use the checked
rational calculator and real embedding. No new continuity, compactness or
separation theorem is needed.

Sequential additions to the full 4.4 library:

| Result | Exported steps | Generated calls | Certificate bytes |
| --- | ---: | ---: | ---: |
| `closed-curve-cut-points` | 16,391 | 25,524 | 211,125 |
| `closed-curve-three-windows` | 21,536 | 39,000 | 281,859 |
| **Total** | **37,927** | **64,524** | **492,984** |

The first row is from `boundary-cut-trial/report.json`; the second is reproduced
in `boundary-windows-final/report.json`. The final verification starts with the
cut theorem already saved, so its cut continuation row is retrieval (four
steps), not its construction cost. Generated preparation/target/outside counts
for actual construction are 0/25,518/6 and 524/38,470/6. Generation CPU times,
including state handling/export, were about 0.93 s and 0.82 s.

Fresh one-universe proofs export 699,499 and 628,117 steps respectively,
including all their prerequisites. Both proofs pass continuation, fresh
construction, independent checking and saved-result reuse; reuse exports four
steps. All 1,135 definitions and the source-index/module checks pass.

The workflow needed no new diagnostic tooling: the existing half-open preimage
selector, scoped subarc interface, checked calculator, and proof runner were
sufficient. The ordered subarc-image helper is now available to sibling modules
instead of duplicating its proof. A remaining small convenience gap is a public
closed-rational comparison adapter for real arithmetic; this proof currently
keeps its short embedding/positive-difference adapter local.

## 4.6 — Build nine access arcs and classify their intersections

**Output:** `three-component-access-family`. Assume p0,p1,p2 in O are pairwise
not path-joined in O. Apply `jordan-curve-access` to each p_i and window S_j,
using a different p_k as the required inaccessible point. Obtain arcs E_ij from
p_i to b_j, the original outside-prefix property, and `image(E_ij)∩Q ⊆ S_j`.

Prove the two simultaneous intersection rules:

- A common point outside Q forces the row indices to agree. Otherwise the two
  initial prefixes give paths connecting different p_i through that point.
- A common point on Q forces the column indices to agree, by window disjointness.

Dependencies: 4.5 and checked accessibility/path-joining laws. Include the
arc-to-path conversion needed to use path nonjoining in the accessibility premise.
**Finish gate:** retain all nine witnesses together; do not strengthen access
into an unjustified single-contact-at-b_j assertion.

### 4.6 completion and measurements

`three-component-access-family` is checked. Given a simple closed curve and
three points in pairwise distinct complementary path components, it returns
one triple of triples containing all nine access arcs. The named
`threeComponentAccessC((f,points),arcs)` contract retains the closed curve,
three outside/nonjoining points, three windows, and nine `boundaryAccessC`
records. Each record contains its arc, exact start/end, boundary contact bound,
and the original outside-prefix property.

The intersection conclusions are set statements, ready for restriction:

- Different rows: `image(E_ij) intersect image(E_kl) subset Q` when i != k.
- Different columns: `disjoint(image(E_ij) intersect image(E_kl), Q)` when j != l.

These do not assert single-point boundary contact. All 27 row restrictions and
27 column restrictions hold simultaneously, including same-row/different-column
and different-row/same-column pairs.

Reusable preparation:

- `arc-joined-path-joined` forgets injectivity from an arc-joining witness.
- `curve-outside-prefix-joined` restricts a continuous curve to a prefix ending
  at any supplied outside image point. The whole prefix stays outside, so that
  point is path-joined to the start in the complement.
- `outside-prefix-separated` applies that result twice at a hypothetical common
  outside point and joins the two paths, contradicting nonjoining of the starts.
- The set library now has `set_intersection_bounds_disjoint`: disjoint bounds
  on A intersect Q and B intersect Q imply disjoint(A intersect B,Q). Its
  five-argument proof recipe is shared by the 27 column checks.

Sequential measurements from the retained full 4.5 theory:

| Result | Exported steps | Generated calls | Certificate bytes |
| --- | ---: | ---: | ---: |
| `arc-joined-path-joined` | 1,526 | 2,368 | 18,783 |
| `curve-outside-prefix-joined` | 8,398 | 11,880 | 106,690 |
| `outside-prefix-separated` | 6,028 | 8,795 | 75,920 |
| `three-component-access-family` | 50,540 | 68,569 | 661,884 |
| **Total** | **66,492** | **91,612** | **863,277** |

The family builder's generated calls divide into 11,684 named preparation,
56,879 target and 6 outside. Its disjoint profiling phases count 10,146 calls
for points/windows, 19,719 for the nine access witnesses, 21,503 for row/column
intersection proofs, and 17,090 for the final tuple assembly; remaining calls
are setup outside those phases. The phases include lazy preparation and must
not be added to the preparation/target partition. Generation CPU times,
including state handling and export, were about 0.77, 0.78, 0.79 and 0.93 seconds.

All four results pass continuation, fresh one-universe construction, independent
checking and saved-result reuse. Fresh final construction exports 3,568,748
steps / 37,006,116 bytes and generates 6,526,222 calls, including its entire
prerequisite library. Reuse exports four steps. Report:
`build/proof-dev/access-family-final/report.json`.

The source-index/module tests, all 1,139 definition checks and the access-family
package pass. No axioms or protected kernel/implementation sources changed.
Managed retention leaves the workspace at about 1.6 GB.

The main workflow friction was the distinction between a named unit interval
inside a quantified predicate and its expanded scalar-membership formula.
Scoped expansion around scalar calculations, restored before prefix-binder
elimination, avoided a large unnecessary expansion. Existing bounded mismatch
reports and local profile scopes located the issue. A few projection aliases
also needed explicit conclusion alignment before low-level operations. No new
search or replay tooling was necessary; the mathematical preparation is reused
instead of rebuilding image/preimage arguments for every pair of arcs.

## 4.7 — Isolate private terminal tails within each row

**Output:** `access-private-terminal-tails`. For each E_ij, let K be the union of
the other two arcs in its row. Reverse E_ij from b_j and stop at its first contact
with K, which exists because p_i is common to the row. Reverse back to obtain
a terminal restriction T_ij from u_ij to b_j with `T_ij∩K={u_ij}`.

Prove u_ij is outside Q using the boundary intersection rule in 4.6. Retain the
actual suffix parameter t_ij with `T_ij = subarc(E_ij,(t_ij,1))`, not just trace
containment; 4.8 needs to split the same original arc consistently.

Dependencies: 4.6, first contact, reversal, compact images and subarc laws.
**Complete:** all nine tails and their private-contact properties are retained
simultaneously in `accessPrivateTerminalTailsC`. The suffix is defined directly
as `subarc(E,(t,1))`; reversal is used to find t, avoiding a separate proof
identifying two parametrized graphs. See the [consumer layout](Interfaces.md#private-terminal-tails-47).

### 4.7 completion and measurements

Sequential additions over the complete 4.6 theory:

| Result | Exported steps | Generated calls | Bytes | Generation wall time |
|---|---:|---:|---:|---:|
| `last-contact-restriction` | 7,956 | 12,270 | 100,923 | 0.82 s |
| `access-private-terminal-tails` | 32,817 | 46,487 | 425,784 | 0.92 s |
| Total | **40,773** | **58,757** | **526,707** | **1.75 s** |

The first measurement is from `terminal-contact-fourth/report.json`; the
second is reproduced in `terminal-tails-final/report.json`. The final verify
run begins with last-contact already saved, so its first continuation is a
four-step reuse, not another measurement of that construction. Its fresh runs
from one-universe axioms independently check both builders; the final theorem
uses 1,205,553 exported steps, including its required library preparation.
Fresh totals overlap and must not be added to the incremental table.
Both saved-result reuses export four steps. All 1,141 definition challenges,
source-index/module tests and the terminal-tails package pass.

The general reflection/last-contact argument is proved once, then applied nine
times. Window membership, endpoint facts, compact images and column separation
are shared. A raw unary application retained in a definition needed an explicit
kernel alias equation; using its defining theorem avoids unfolding reversal.
No new axioms, kernel changes or broad normalization were needed.

## 4.8 — Choose private junctions and split the access arcs

**Output:** `three-component-six-stars`. On each T_ij, stop at first contact with
Q (equivalently its own window) and choose a strict interior parameter before
that contact. Its image q_ij lies outside Q and strictly after the private row
contact u_ij. Split the original E_ij at that parameter into A_ij: p_i→q_ij and
a reversed terminal part B_ij: b_j→q_ij.

Prove every premise of 4.4: A traces in different rows are disjoint; B traces in
different columns are disjoint; cross-family intersections occur only at the
corresponding q_ij; all nine q_ij are distinct. Use the outside-prefix property
for A, the private-tail property for same-row contacts, and 4.6 for different-row
contacts. Same-arc prefix/suffix intersection is exactly their common endpoint.

Dependencies: 4.6–4.7 and subarc intersection laws. Reference: the middle of
`jordan_curve_no_inj3`. **Complete:** `three-component-six-stars` proves the
existing `sixArcStarsC` contract from the access-family predicate. All 210
conjuncts, including junction inequalities and the full intersection table,
are proved. No embedding or separation premise is added.

The reusable `arc-outside-after` chooses an original parameter after an outside
point and before the final boundary endpoint. It takes a midpoint of the first
contact restriction, then recovers an original parameter from the exact subarc
image. This avoids affine graph conversion while retaining the parameter.
`private-access-split` builds the reversed outward restrictions at that parameter,
proving prefix/boundary avoidance, suffix/row-obstacle avoidance and the exact
singleton intersection. See the [consumer interfaces](Interfaces.md#private-junctions-and-six-stars-48).

### 4.8 completion and measurements

Sequential increment over the complete 4.7 theory:

| Result | Exported steps | Generated calls | Bytes | Generation wall time |
|---|---:|---:|---:|---:|
| `arc-outside-after` | 10,085 | 15,023 | 129,604 | 0.82 s |
| `private-access-split` | 16,657 | 23,672 | 213,574 | 0.82 s |
| `three-component-six-stars` | 90,955 | 122,148 | 1,182,437 | 1.72 s |
| Total | **117,697** | **160,843** | **1,525,615** | **3.36 s** |

The first two measurements are in `access-split-outside4/report.json` and
`access-split-private5/report.json`; the final verify report is
`access-splitting-final/report.json`. It starts with both helpers saved, so those
two continuations are four-step reuses. Fresh construction independently checks
all three builders from one-universe axioms. The final fresh certificate has
1,393,986 exported steps / 2,461,330 generated calls / 14,084,456 bytes,
including the required libraries. These fresh totals overlap. All saved-result
reuses export four steps. All 1,144 definition challenges, module/source-index
checks and the access-splitting test package pass.

A measured optimization packaged repeated restricted-intersection and disjoint
membership arguments as general set recipes and reused symmetric table entries.
On the same initial theory, the final assembly dropped from 133,546 to 90,955
exported steps (-31.9%), from 196,841 to 122,148 generated calls (-37.9%), and
from 4.79 to 2.03 seconds generation wall time (individual comparison runs).
It adds 1,454 own preparation calls while removing 76,147 target calls.
The final assembly's generated scopes are 26,460 for boundary/split data,
28,977 for the intersection table and 61,651 for labels and assembly;
these include local lazy preparation, and their remaining calls are outside
those phase scopes. The last phase includes deriving the named six-star
predicate's context law and existential packaging, not additional geometry.

Friction: scalar interval reasoning and quantified interval predicates need
separate fold scopes; keeping the interval's constant interface folded at
binder boundaries avoided expensive unfolding. Reusing the established
subarc image selector required only exposing it in the shared private header.
The existing diagnostics, profiler and comparison runner were sufficient.

## 4.9 — Exclude three complementary components

**Output:** `jordan-at-most-two-components`, in the existing
`atMostTwoPathComponentsC(O)` form. For a hypothetical pairwise-unjoined triple,
apply 4.5–4.8, the embedding constructor 4.4, and continuous K3,3 nonplanarity.
Then discharge the triple assumption and universally close the conclusion.

**Complete:** only `simpleClosedCurve(F)` remains as a premise. No assumption
that Q already separates the plane is used. This completes the upper bound.
The output uses the existing `atMostTwoPathComponentsC` predicate unchanged.
The proof repacks its quantified triple ((p,q),r) into the access interface's
(p,(q,r)), constructs the access family and six stars, then applies the embedding
constructor and continuous obstruction. It discharges the negated three-way
joining disjunction and closes the single paired quantifier. No geometry is
unfolded during this integration.

### 4.9 completion and measurements

Report: `build/proof-dev/jordan-upper-bound-verified/report.json`.

| Mode | Exported steps | Generated calls | Certificate bytes | Generation wall time |
|---|---:|---:|---:|---:|
| Increment over full 4.8 | **14,783** | **23,215** | **189,589** | **0.82 s** |
| Fresh from one-universe axioms | 8,063,192 | 16,501,617 | 87,171,134 | 8.89 s |
| Saved-result reuse | 4 | 6 | 40 | 0.67 s |

All three certificates pass independent checking. The incremental generated
calls have no named prerequisite builds: 23,209 target calls plus 6 outside.
Local phase scopes account for 692 calls preparing the nonjoining triple,
20,106 applying the access/star/obstruction contracts and eliminating their
witnesses, and 95 closing the quantifier. The remaining 2,322 calls are outside
those scopes. Witness elimination includes Boolean roundedness and context
transport preparation; it does not repeat the geometric proofs.

Fresh construction exposed two preparation-order endpoint-alias mismatches:
`access-private-terminal-tails` passed an unaligned endpoint membership to a
strict set rule, and `first-contact-open-boundary` compared interior endpoint
exclusion with a different definitionally equal start-point form. Both now
align the actual theorem using checked definitional conversion before the
strict rule. The integrated fresh proof exercises this formerly failing order.
Contradiction diagnostics now report guard/claim differences, with a targeted
negative test. All 1,145 definition challenges, source-index/module tests,
the upper-bound package and proof-development diagnostics tests pass.

## 4.10 — Attained coordinate bounds for compact curve images

**Output:** `closed-curve-coordinate-extrema`: finite real xmin,xmax,ymin,ymax,
attained at points of Q and bounding every point of Q.

**Checked.** `coordinateExtremaC(Q, ((p0,p1),(p2,p3)))` says Q is a
complex set, all four points belong to Q, and every point of Q lies between
the real coordinates of p0,p1 and the imaginary coordinates of p2,p3.
Thus attainment is explicit, and the four extrema are real by the coordinate
projection laws. `curve-coordinate-extrema` proves existence of this record
from continuity alone; `closed-curve-coordinate-extrema` specializes it.

The four signed coordinate graphs are real continuous. The shared
`continuous-dominated` theorem transports continuity whenever a typed target
curve's pairwise distances are bounded by the source curve's distances.
Coordinate distance bounds establish this hypothesis. Negated coordinates
reuse the same argument and convert minima into maxima by order reversal.

`compact-real-minimum` obtains a lower bound directly from `compact-bounded`:
a ball of radius r around zero gives the real lower bound -r. Closedness and
`closed-real-minimum` then give attainment. This avoids constructing an
unneeded interval enclosure. `real-curve-minimum` packages the compactness,
real-valuedness and nonemptiness of the unit-interval image once, then the
four applications supply the attaining points and universal bounds.
No separation theorem or finite-set extremum theorem is used.

Reference: `yminQ_exists`, `ymaxQ_exists`, `xminQ_exists`, `xmaxQ_exists`.
This completes the first milestone of the independent lower-bound branch.

### 4.10 completion and measurements

Sequential increments over the checked 4.9 state:

| Result | Exported steps | Generated calls | Bytes |
| --- | ---: | ---: | ---: |
| `continuous-dominated` | 5,114 | 6,894 | 65,462 |
| `continuous-real-coordinate` | 6,005 | 8,424 | 76,073 |
| `continuous-negative-real-coordinate` | 6,236 | 9,095 | 79,190 |
| `continuous-imag-coordinate` | 6,037 | 8,475 | 76,485 |
| `continuous-negative-imag-coordinate` | 6,272 | 9,173 | 79,659 |
| `compact-real-minimum` | 4,616 | 6,012 | 58,148 |
| `real-curve-minimum` | 3,693 | 5,178 | 45,965 |
| `curve-coordinate-extrema` | 14,784 | 21,704 | 191,545 |
| `closed-curve-coordinate-extrema` | 115 | 141 | 1,474 |
| **Total** | **52,872** | **75,096** | **674,001** |

The 9 incremental processes took 7.95 s wall / 7.63 s CPU, including repeated
loading/export of the large JCT continuation. Fresh final construction, which
does not load that unrelated upper-bound development, took 1.14 s wall / 1.04 s
CPU: 1,019,959 exported / 1,738,714 generated / 10,289,419 bytes.
All nine results pass continuation, fresh one-universe construction, independent
checking, and saved-result reuse (4 steps / 6 calls / 40 bytes each).
Report: `build/proof-dev/coordinate-extrema-verify/report.json`.

The first version repeated the compact-image minimum argument for each signed
coordinate: 55,526 exports / 78,544 calls / 709,870 bytes. Naming
`real-curve-minimum` saves **2,654 exports / 3,448 calls / 35,869 bytes**, including
the preparation of that new reusable theorem. These totals start from the same
4.9 state; later per-result inputs differ because the named lemma is added.
The continuation's generic extrema builder includes 2,036 calls of named
preparation, 19,662 own calls, and 6 outside calls. Fresh prerequisite cost is
reported separately; it is not the cost of coordinate geometry alone.

## 4.11 — Rule out a flat simple closed curve

**Checked:** `closed-curve-positive-span` states
`simpleClosedCurve(f) && coordinateExtremaC(curveImage(f),w)` implies
`Re(w00)<Re(w01) && Im(w10)<Im(w11)`. It applies to any supplied extrema
record; existence is supplied separately by 4.10. No Jordan separation or
existing interior is assumed.

Two reusable `connected-{real,imag}-intermediate` laws give coordinate IVT for
arbitrary connected complex sets. Their input is a real level c and points
below/above c; the conclusion gives a member of the set with coordinate c.
If the level were absent, the intersections with its two open coordinate
half-planes would be an inhabited separation. The existing metric proof of
half-plane openness is now exposed as four named, reusable theorems.

`arc-decomposition-not-horizontal` and `arc-decomposition-not-vertical` rule
out a complementary-arc decomposition lying on a coordinate line. The arc
endpoints are distinct. If one coordinate is fixed, their other coordinates
are distinct; the arithmetic midpoint is attained on each connected arc.
The two attaining points have equal coordinates and hence are equal, but
strict midpoint inequalities exclude both allowed intersection endpoints.
Both axes use the same proof builder and the same ordered-field interfaces.

The final proof uses the **fixed decomposition at 0 and 1/2**, supplied by
`closed-curve-two-arcs`. There is no need to choose extremum preimages or
reorder their parameters. Failure of either strict span, combined with its
universal bounds, makes that coordinate constant on the whole curve image;
the corresponding nonflatness theorem contradicts this.

Reference: `simple_closed_curve_nsubset_arc`, `xmin_lt_xmax`, `ymin_lt_ymax`.

### 4.11 completion and measurements

Sequential increments over the checked 4.10 continuation:

| Result | Exported steps | Generated calls | Bytes |
| --- | ---: | ---: | ---: |
| `right-halfplane-open` | 4,244 | 5,786 | 52,936 |
| `left-halfplane-open` | 4,122 | 5,653 | 51,358 |
| `upper-halfplane-open` | 4,242 | 5,784 | 52,919 |
| `lower-halfplane-open` | 4,120 | 5,651 | 51,341 |
| `connected-real-intermediate` | 11,614 | 16,252 | 148,445 |
| `connected-imag-intermediate` | 11,602 | 16,231 | 148,282 |
| `arc-decomposition-not-horizontal` | 14,260 | 20,655 | 184,541 |
| `arc-decomposition-not-vertical` | 14,084 | 20,479 | 182,147 |
| `closed-curve-positive-span` | 5,576 | 8,009 | 71,705 |
| **Total** | **73,864** | **104,500** | **943,674** |

All nine results pass continuation, fresh one-universe construction, independent
checking, and four-step saved-state reuse (6 generated calls, 40 bytes).
The nine incremental processes take 9.59 s wall / 9.24 s CPU, including loading
and saving the existing JCT theory each time. Each row has 6 outside calls;
the remaining generated calls belong to that target, with no newly built
named prerequisites in this sequential run. Unnamed helper preparation is
included in the target cost, not claimed as free.

Fresh final construction takes 0.83 s wall / 0.80 s CPU and costs
809,679 exported / 1,432,413 generated / 8,165,965 bytes. Generated attribution:
1,425,960 named preparation, 6,443 target and 10 outside calls. It neither
loads the separation upper-bound theory nor proves existence of extrema,
which is a distinct result used by the next crosscut consumer.
Report: `build/proof-dev/coordinate-span-verify/report.json`.

The mathematical shortcuts here are using a fixed complementary decomposition
and the existing midpoint and endpoint-intersection laws. No alternative
extremum-preimage proof was implemented, so no numerical saving is claimed for
that unbuilt alternative. The intermediate-value statements and nonflatness
lemmas remain available independently of the final span theorem.

## 4.12 — Construct the outer crosscut

**Checked:** `closed-curve-outer-crosscut` has only the simple-closed-curve
premise. Its paired existential witness `(w,J)` contains an attained coordinate
record w and a parametrized arc J satisfying
`outerCrosscutC((curveImage(f),w),J)`.

The contract gives:

- J is an arc, oriented from a top contact to a bottom contact;
- J(0),J(1) belong to Q, with imaginary coordinates ymax,ymin respectively;
- `curveImage(J) intersect Q = upair(J(0),J(1))` exactly;
- every point of J has imaginary coordinate ymax or ymin, or real coordinate
  strictly greater than xmax.

The general `closed-set-outer-crosscut` needs only closedness of Q, an attained
coordinate record, and positive vertical span. It does not need connectedness
or a positive horizontal span. The curve specialization obtains the record
from 4.10, the vertical inequality from 4.11, and closedness from compactness.

Choose `R=xmax+1`. At each extreme height, start at `(R,height)` and travel
horizontally toward the corresponding attaining point. The starting corner is
outside Q, and the full segment meets Q, so `first-contact-restriction` supplies
an arc touching Q exactly at its final endpoint. This is essential: the original
attaining point need not have a clear outward horizontal ray.

Reverse the top incoming arm, add the descending vertical segment at x=R,
and then the bottom incoming arm. Apply `two-arcs-join` twice, retaining the
outer endpoints and trace containment. Distinct heights ensure both required
outer-endpoint inequalities. There is no need to reprove pairwise intersection
geometry of the three segments. The contact and coordinate contracts follow
from containment in their union, the two exact first-contact laws, and the
fact that the vertical segment lies strictly right of every point of Q.
The resulting arc need not retain the original concatenation parametrization;
its endpoints, simplicity, contact set and geometric bound are all proved.

Reference: `simple_closed_curve_mk_C`. This satisfies the 4.13 consumer without
assuming complement connectivity or any Jordan separation result.

### 4.12 completion and measurements

Sequential increments over the checked 4.11 continuation:

| Result | Exported steps | Generated calls | Bytes |
| --- | ---: | ---: | ---: |
| `closed-set-outer-crosscut` | 26,840 | 35,759 | 347,348 |
| `closed-curve-outer-crosscut` | 2,153 | 2,779 | 27,094 |
| **Total** | **28,993** | **38,538** | **374,442** |

Both results pass continuation, fresh one-universe construction, independent
checking and four-step saved-state reuse (6 calls / 40 bytes). The two
continuation processes take 3.10 s wall / 3.04 s CPU, including loading and
saving the large JCT theory. General construction attribution is 2,551 generated
calls of newly named preparation, 33,202 target, and 6 outside; specialization
is 0 / 2,773 / 6. Unnamed helper work remains included in target cost.

Fresh final construction costs 1,443,692 exports / 2,522,994 calls /
14,607,235 bytes and takes 1.37 s wall / 1.33 s CPU. This includes the needed
first-contact and coordinate libraries. It does not use the upper-bound branch.
Fresh generated attribution is 2,520,878 named preparation / 2,106 target /
10 outside. Report: `build/proof-dev/outer-crosscut-verify/report.json`.

The first compiled implementation passed the complete continuation chain;
fresh verification required no fixes. The source index and existing high-level
interfaces avoided separate three-segment intersection and concatenation
proofs. No alternative direct-concatenation proof was built, so no numerical
saving is claimed against that alternative. The proof is an independently
compiled module to keep subsequent local edits inexpensive.

## 4.13 — Construct a disjoint middle crosscut

**Output:** `closed-curve-two-crosscuts`. Cut Q into complementary arcs A,B from
v_top to v_bottom using 4.5. At h=(ymin+ymax)/2 both arcs meet the horizontal
segment from xmin to xmax, by IVT. Their contact sets on this segment are compact,
nonempty and disjoint, because A∩B consists of the two extreme-height endpoints.
Use 4.1 to extract a horizontal subarc D joining w1 in A to w2 in B, meeting Q
only at w1,w2.

Prove the w endpoints are interior to A and B and that C∩D is empty from the
coordinate bounds. Retain A∪B=Q and the complete C/D endpoint and contact data.

Dependencies: 4.1, 4.5, 4.11–4.12. Reference: `simple_closed_curve_mk_ABD`.
**Finish gate:** both crosscuts exist without any complement-connectivity premise.

### 4.13 completion and measurements

**Complete, 2026-11-19.** `closed-curve-two-crosscuts` proves the full output
from simplicity alone, retaining witness `(E,((A,B),(J,D)))`. The exact
[consumer contract](Interfaces.md#two-disjoint-crosscuts-413) includes the
horizontal containment, opposite orientations of A/B, both exact contact
contracts, the interior status of D's endpoints, and disjointness of J,D.

| Scope | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| Continuation after 4.12 | 26,260 | 35,852 | 340,527 |
| Fresh one-universe construction | 1,499,278 | 2,620,409 | 15,169,406 |
| Saved-state reuse | 4 | 6 | 40 |

Continuation named preparation is 1,297 calls, target work 34,549, and outside
work 6. Fresh preparation is 2,582,362 calls, target work 38,037, and outside
work 10. Fresh totals include the foundational mathematical libraries; they are
not the cost of constructing these crosscuts on a prepared theory. Profiled
wall times were 1.67 s continuation and 1.32 s fresh (different input-state
loading costs). Report: `build/proof-dev/two-crosscuts-verify/report.json`.

All three modes passed the independent checker, along with the crosscut package,
1,166 definition tests, registry/module/build-configuration tests and the
separation DAG validation. The full DAG remains blocked at 4.14–4.16.

The existing IVT, closed-target surgery and set-lattice interfaces discharged
this milestone directly. Two failed development runs exposed API shape issues,
not missing mathematics: opaque `upair` needs binder-aware congruence; an
application-shaped truth needs `proof_equation` before `logic_from_truth`.
The bounded diagnostics identified both, and only the new proof unit rebuilt
on each correction. No additional workflow tool was necessary. Managed
retention/pruning kept workspace usage at 1.7 GB.

## 4.14 — Join the two crosscuts under a connected-complement assumption

**Output:** `connected-complement-five-arcs`. Add `connectedC(O)` to the data of
4.13. Pick interior points of D and C; the exact contact facts place them in O.
Since O is open and connected, use `open-connected-arc-joined`. Restrict that
joining arc between the closed traces D and C using 4.1.

The resulting E goes from x1 in the interior of D to x2 in the interior of C,
meets D and C only at its corresponding endpoints, and avoids Q entirely.
Keep the full five-arc data A,B,C,D,E and all six marked points together.

Dependencies: 4.1, 4.13, open connected arc joining and interior witnesses.
Reference: `simple_closed_curve_mk_E`, `jordan_curve_k33_data_exist`.
**Finish gate:** E is constructed, not assumed, and the connected-complement
hypothesis remains explicit until the contradiction in 4.15.

### 4.14 completion and measurements

**Complete, 2026-11-19.** `disjoint-crosscuts-join` provides the general joining
construction; `connected-complement-five-arcs` applies it to 4.13. The full
[consumer contract](Interfaces.md#joining-the-crosscuts-and-five-arc-data-414)
preserves all five parametrized arcs and six labelled points. The new arc is
inside the complement, has exactly one contact with each crosscut, and both
contacts are interior to those crosscuts. Complement connectedness remains an
explicit hypothesis until 4.15.

| Continuation after 4.13 | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| General crosscut joining | 11,183 | 14,905 | 142,694 |
| Five-arc assembly, after joining | 4,324 | 5,258 | 55,242 |
| Total | **15,507** | **20,163** | **197,936** |

General joining has 1,816 calls of named preparation, 13,083 target calls and
6 outside calls. The assembly has 205 preparation, 5,047 target and 6 outside.
The general proof's disjoint profiling phases use 6,238 calls for interior
witnesses/closed targets, 2,405 for the complement arc, 1,725 for endpoint
surgery, and 4,148 for interior contacts/packaging; the remaining 389 calls
are setup and work outside those phases. These phases include any preparation
triggered within them; do not add the named-preparation count again.

Fresh one-universe checks independently built each result:

| Fresh target | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| General crosscut joining | 1,643,233 | 2,940,981 | 16,625,958 |
| Five-arc assembly | 1,875,639 | 3,337,553 | 18,990,841 |

Fresh totals include the mathematical libraries and overlap; do not sum them.
The final fresh run took 1.92 s wall time, including preparation. Each saved
reuse is 4 exports / 6 calls / 40 bytes. All modes passed independent checking.
Report: `build/proof-dev/five-arcs-verify/report.json`.

The existing surgery library provided a shortcut: because the incoming arc's
endpoints already belong to the targets, `arc-trim-closed-targets` avoids
another pair of restriction parameters. The reusable lemma passed on its
first run. The initial final assembly expanded the extrema predicate during
existential introduction and failed matching after excessive work. Adding
that predicate to its fold scope fixed both the mismatch and the unnecessary
expansion. This is an operator-scope completeness issue, not a new geometric
obligation. Bounded diagnostics and independent compilation made the fix local.
The printer regression needed the actual name `cpxComplement`.

The five-arc package, 1,168 definition checks, source registry, module and build
checks, and dependency ledger pass. Full JCT remains blocked at 4.15–4.16.

## 4.15 — Convert the five arcs into K3,3 and exclude connected complement

**Outputs:** `five-arcs-k33-embedding` and `jordan-complement-disconnected`.
Use the bipartition `(v_top,v_bottom,x1)` and `(w1,w2,x2)`. The nine arcs are:

| Source | w1 | w2 | x2 |
|---|---|---|---|
| v_top | first part of A | first part of B | first part of C |
| v_bottom | reversed last part of A | reversed last part of B | reversed last part of C |
| x1 | reversed first part of D | last part of D | E |

Cut at the marked points, preserving parametrizations and exact intersections.
Prove the six labels distinct and the complete `k33EmbeddingC` contract, using
one finite-family assembler. No abstract graph enumeration is needed.
Apply continuous K3,3 nonplanarity and discharge `connectedC(O)`.

Dependencies: 4.13–4.14, existing subarc/finite-family interfaces.
Reference: `jordan_curve_k33_data_inter`, `jordan_curve_k33_plane`,
`jordan_curve_not_one_sided`.
**Finish gate:** disconnectedness follows from `simpleClosedCurve(F)` alone.

### 4.15 completion and measurements

**Complete, 2026-11-19.** `five-arcs-k33-embedding` constructs all nine arcs,
proves six distinct complex vertices and every required contact bound, and
packages the existing labelled embedding predicate. `jordan-complement-disconnected`
then discharges the connected-complement assumption using continuous K3,3
nonplanarity. See the [interface](Interfaces.md#five-arcs-to-k33-and-disconnectedness-415).

| Incremental proof beyond 4.14 | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| Five arcs to K3,3 | 243,669 | 379,005 | 3,203,945 |
| Disconnectedness, after embedding | 4,237 | 4,962 | 53,554 |
| Total | **247,906** | **383,967** | **3,257,499** |

All named prerequisites were loaded in this continuation. Target calls are
378,999 and 4,956, respectively; outside work is 6 per result. Unnamed recipe
preparation remains included in the target work. The disjoint embedding phases
use 29,858 calls for vertices/parent intersections, 22,137 for four splits and
nine oriented edges, 39,863 for 36 contacts, and 287,133 for finite-family
assembly. The latter reuses the existing list tabulation and bounded-index
quantifier assembler; it is the main remaining cost, rather than the geometry.
Profiled incremental wall times were 12.86 s and 1.07 s.

Incremental checked report: `build/proof-dev/five-arcs-k33-folded/report.json`.
The verification report `build/proof-dev/five-arcs-k33-verify/report.json` starts
from that already proved state, so its continuation rows measure retrieval.
Its fresh one-universe builds independently checked:

| Fresh target | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| Five arcs to K3,3 | 903,036 | 1,550,332 | 9,112,967 |
| Disconnectedness | 6,567,070 | 13,649,328 | 73,055,181 |

Fresh totals include overlapping foundational libraries and must not be summed.
The final fresh proof includes the continuous nonplanarity development and took
8.60 s wall time. Each saved retrieval/reuse is 4 exports / 6 calls / 40 bytes.

The final contradiction initially expanded the unused extrema record, producing
837,603 exports and 1,590,343 calls. Adding its fold reduced these to 4,237 and
4,962 with no change to the statement or mathematical proof. One earlier replay
also exposed a literal-Boolean-shape mismatch in false elimination; the checked
Boolean normalization fixed it. The geometry itself required no additional
assumptions or detours.

The shared vertex-list code was factored out, and `six-stars-k33-embedding`
was freshly rebuilt and independently checked (1,947,779 exports), with saved
reuse passing. The new package, 1,170 definition checks, registry/module/build
checks, and dependency ledger pass. Managed pruning leaves the workspace at
1.7 GB. Its two-checkpoint retention retired the older 4.14 input during that
regression; incremental measurements remain in the compact report, and fresh
verification proceeded from the latest checkpoint. Pin a specific comparison
baseline temporarily if it must survive unrelated proof runs.

## 4.16 — Supply the exact two-component witness

**Output:** `jordan-two-path-components`, with the fixed step-4 contract above.
From 4.15 obtain p,q in O that are not path-joined: otherwise the definition of
path connectedness and the checked `path-connected` theorem make O connected.
Apply 4.9 to every triple p,q,z in O. Their already-known nonjoining forces z
to join p or q. Package exactly `twoPathComponentsC(O,(p,q))`.

Dependencies: 4.9, 4.15 and existing path-component logic.
**Finish gate:** the original `jordan-from-path-components` consumer accepts the
result without any extra coverage, accessibility, or nonemptiness premise.
Step 5 then applies that consumer and checks the original `jordan-curve` challenge.

### 4.16 completion and measurements

Both `two-path-components-from-bounds` and `jordan-two-path-components` are
proved. The general lemma includes the plane-subset premise; the specialization
uses complement-as-selection to discharge it. The quantified counterexample
is converted to the pair of its projections through the pathJoined definition,
without assuming pair eta. The existing step-5 consumer needs exactly the
resulting existential and the original simplicity premise.

Beyond the 4.15 checkpoint:

| Result | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| General two-component lemma | 4,097 | 5,469 | 52,391 |
| Jordan specialization | 1,893 | 3,008 | 22,961 |
| Total | 5,990 | 8,477 | 75,352 |

Each continuation took about 0.87 s including loading the existing theory.
Incremental report: `build/proof-dev/two-components-trial3/report.json`.
Fresh/reuse verification: `build/proof-dev/two-components-verify2/report.json`.
That verification starts from an already proved checkpoint, so its continuation
rows measure retrieval. Fresh general lemma: 533,197 exports / 907,804 calls /
5,345,766 bytes. Fresh Jordan specialization: 8,040,884 exports / 16,121,185
calls / 92,677,410 bytes, 8.29 s wall. Fresh totals include overlapping libraries
and are not additive. Each saved reuse is 4 exports / 6 calls / 40 bytes.

Fresh checking exposed a previously hidden endpoint-alias mismatch in
`arc-in-decomposition`. Its endpoint subset helper now performs a checked
alignment before exact implication composition, making that use independent
of earlier alias preparation. Bounded mismatch diagnostics identified both
this issue and a local unary-alias mismatch. No new workflow tooling was needed.
The definition regression checks the exact witness shared with the step-5
consumer. Full Jordan assembly remains step 5.

## Source organization, measurements and scope

- Put general closed-target restriction and star surgery in a topology/arc
  module, not in a K3,3-specific geometry file.
- Keep the six-star and five-arc adapters in the labelled embedding library.
- Put arbitrary-curve separation statements and orchestration in new
  `definitions/jordan/separation.c` and `prover/jordan/separation.c`, splitting
  independently compiled modules if their mathematical boundaries warrant it.
- Reuse existing arcs, lists, finite function tables and intersection transport.
  Do not create an abstract graph theory or a second definition of components.
- Treat 4.2 and 4.8 as the main surgery risks. In 4.10–4.11 explicitly audit the
  coordinate-extremum and IVT interfaces before choosing their theorem shapes.
- Prepare general surgery once; apply it to the fixed three/six/nine families.
  Do not redo geometry at each entry of an intersection table. Keep predicates
  folded and use retained trace inclusions to transport external exclusions.
- Measure each milestone against its starting checkpoint. Separate named library
  preparation from the target builder. Keep current state and compact reports
  under the normal retention policy; remain below the 5 GB workspace limit.
- This plan adds no axioms, changes no existing challenge, and claims no new
  theorem. The detailed risks are recorded so that a missing hypothesis cannot
  be disguised as a later assembly task.
