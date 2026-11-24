# Archived Jordan development notes

## 2026-11-16 — Milestone 2.5: marked-edge crosscut and replacements

`grid-marked-edge-crosscut` is checked without a supplied crosscut or
replacement-cycle witness. Input separation is non-joining of the path
endpoints in the polygon edge family with the two marked edges removed.
The joining relation includes zero walks; adjacent marked edges and isolated
vertices are included. See [the exact contract](Interfaces.md#marked-edge-crosscuts).

Rather than selecting a first contact in the opposite component and a last
contact in the starting component, minimize the length of a bridge in the
available edge family. If an internal vertex hits the boundary, split there.
Both pieces are strictly shorter; transitivity of retained-edge joining
implies one is still a bridge. This contradicts minimality. A boundary edge
on the resulting walk would itself join its endpoints, while any other grid
edge meets the boundary only at grid endpoints. Thus the resulting geometric
trace has exactly the desired endpoint contact.

The existing cycle-cut and nonempty three-arm constructors produce two
replacement polygons. Neither complementary arm can avoid both marks,
because then it would join the crosscut endpoints in the retained family.
The disjoint arm-edge families therefore contain different marks; each
replacement omits the mark on the other arm. No new face decomposition or
cyclic contact-list infrastructure is needed.

Sequential continuation from the 2.4 checkpoint:

| Result | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| grid-family-joined-reflexive | 1,957 | 2,659 | 24,447 |
| grid-family-joined-transitive | 4,751 | 6,185 | 60,932 |
| grid-family-joined-symmetric | 6,290 | 8,378 | 80,113 |
| simple-walk-split | 6,192 | 9,009 | 78,848 |
| grid-component-shortest-bridge | 12,968 | 18,116 | 167,321 |
| walk-boundary-vertices | 3,869 | 5,732 | 49,121 |
| grid-family-edge-joined | 8,209 | 13,850 | 104,347 |
| grid-component-crosscut | 24,768 | 38,028 | 319,695 |
| grid-walk-family-edges | 4,388 | 6,237 | 54,645 |
| grid-marked-edge-crosscut | 32,272 | 43,717 | 419,407 |
| **Total** | **105,664** | **151,911** | **1,358,876** |

Report: `build/proof-dev/arc-marked-verified/report.json`.
All ten results passed fresh construction, continuation, saved-result reuse,
and independent checking. Reuse exports four steps per result. Generation
CPU time across these ten invocations: 4.737s, including state loading/export.

The direct final-consumer build from 2.4 exports **82,754 steps / 1,081,423
bytes**, generates 125,474 calls, and uses 1.586 CPU seconds. Named prerequisite
preparation accounts for 89,841 generated calls; the final builder owns 35,627;
six are outside named builders. This is smaller than separately exporting
and saving every reusable result. Report:
`build/proof-dev/arc-marked-consumer/report.json`.
Fresh final construction including all previous prerequisites exports
**1,614,335 steps / 16,327,315 bytes** and generates 2,867,441 calls.
The geometric theorem does not load the surrounding-cycle theorem as a
prerequisite, although the chosen continuation state contains it.

Workflow: shortest-bridge minimization reused the set-theory minimum interface;
cycle cuts, external-edge intersection, and theta construction reused the
existing library. Bounded matching kept graphs and walks opaque. The remaining
friction was raw projection aliases at strict helper boundaries: local explicit
alignment resolved it. An initial attempted raw-X symmetry application was
corrected to use an explicit endpoint pair, without assuming pair eta. No
kernel/axiom changes, global normalization, or matching-budget increase.

The module/source index, all 932 definition builds, and the marked-cut package
regressions check the universal statement, exact edge unions, distinct omitted
marks, zero-edge reflexivity, and absence of disjoint-endpoint or supplied-cut
premises. Trial states are pruned. Next is chain non-trapping (2.6), including
its exclusive-run and component-separation hypotheses; arc nonseparation and
accessibility remain unproved.

## 2026-11-16 — Milestone 2.4: surrounding-cycle extraction

The original `grid-two-connected-surrounding` is proved: one polygon preserves
all points trapped by the given two-connected grid family. No additional
premises were introduced. The proof minimizes cardinality among two-connected
subfamilies preserving trapping. Ear extraction and the cycle-cut interface
reduce a non-cycle minimum to three arms; theta separation produces a cycle
trapping a point of the original support. Pruning leaves support disjoint from
that trapped region, giving a proper subfamily. Strict finite cardinality
contradicts the minimum. This avoids repeating the edge-interior side argument.

Sequential library construction from the 2.3 checkpoint:

| Result | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| simple-grid-walk-geometry | 1,698 | 2,326 | 21,175 |
| compact-separated-trapped | 9,809 | 13,159 | 124,663 |
| grid-theta-trapped-cycle | 25,591 | 38,102 | 330,848 |
| grid-two-connected-cycle-reduction | 20,726 | 27,649 | 265,025 |
| grid-two-connected-surrounding | 19,341 | 25,218 | 248,810 |
| **Total** | **77,165** | **106,454** | **990,521** |

Report: `build/proof-dev/arc-surrounding-final/report.json`.
All five results passed fresh construction, continuation, saved-result reuse,
and independent checking. Reuse exports four steps each. Total generation
CPU time across the five invocations was 2.631s (including state loading and
export; not an isolated theorem benchmark).

The final row includes preparing strict finite cardinality and its prerequisites:
14,795 generated calls of named preparation, 10,417 owned by the surrounding
builder, and six outside named builders. These are generated-call categories,
not separate exported certificate sizes.

A single direct build of the final consumer from the 2.3 state exports
**60,821 steps / 791,639 bytes**, generates 86,652 calls, and uses 1.854 CPU
seconds. Of those calls, 76,459 are named preparation, 10,187 the target, and
six outside. This is smaller than separately exporting/saving every general
helper. Report: `build/proof-dev/arc-surrounding-consumer/report.json`.
Full fresh construction, including all older prerequisites, exports
**2,638,834 steps / 26,750,135 bytes** and generates 4,766,332 calls.

The reusable `finite-proper-subset-cardinality` was additionally checked
from **finitary axioms**, including fresh/reuse modes. Its full certificate is
387,451 steps / 3,848,615 bytes; this includes the cardinality library, not
just the new strictness argument. Report:
`build/proof-dev/finite-proper-cardinality-final/report.json`.

Workflow: the existing bounded-match, fold and witness APIs were sufficient.
Fresh tests caught the new cardinality builder preparing its dependencies
inside active folds; preparation now occurs before the cardinal library's
fold scopes. An existing raw-unary mismatch in `compact-unbounded-component`
was repaired with `fol_rewrite`. No matcher-budget increase or global
normalization was needed. The source index, module-isolation test, all 922
Jordan definition builds, all 67 cardinal definition builds, arc-package
regressions, and the obligation ledger passed. New general results live in
the cardinal/topology libraries; the geometric adapter stays in Jordan.

Only the final surrounding continuation state and small reports/logs are
retained from this milestone's topology trials. No kernel, axiom, checker,
implementations/, or Mathematics.md changes. Next is 2.5 (marked-edge
crosscut selection), not yet arc nonseparation or accessibility.

## 2026-11-16 — Milestone 2.3: interior-edge pruning

`grid-interior-pruning` is proved without extra side/contact/rerouting
assumptions. It preserves the cycle, two-connectivity and all trapped points
when deleting precisely the open-edge interiors inside a contained cycle.
The final statement and helper layouts are in [Interfaces.md](Interfaces.md#interior-edge-pruning).

All thirteen laws passed fresh, continuation, reuse and independent checks.
The table is sequential incremental library construction from the checked 2.2
state; preparation already saved by an earlier row is not counted twice.

| Result | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| path-component-monotone | 2,487 | 3,892 | 30,293 |
| dense-connected-trapped | 4,940 | 7,118 | 62,480 |
| trapped-pruning | 7,298 | 10,022 | 92,571 |
| dense-core-sides | 6,402 | 8,978 | 80,994 |
| grid-edge-core | 5,298 | 7,559 | 65,802 |
| grid-edge-barrier-sides | 7,258 | 9,996 | 93,516 |
| grid-prune-edge | 5,445 | 7,852 | 69,116 |
| grid-prune-geometry | 9,134 | 12,299 | 116,264 |
| grid-polygon-two-connected | 8,560 | 14,180 | 108,111 |
| grid-avoiding-joined-symmetric | 6,186 | 8,253 | 78,641 |
| grid-walk-first-contact-exterior | 5,674 | 7,768 | 71,656 |
| grid-prune-access | 20,985 | 29,259 | 271,455 |
| grid-interior-pruning | 7,388 | 10,369 | 95,681 |
| **Total** | **97,055** | **137,545** | **1,236,580** |

Generation CPU time summed across the thirteen invocations: 5.085s.
This includes process/state preparation overhead; it is not thirteen isolated
mathematical application timings. Each saved-result reuse exports four steps.
A single direct final-target build from the 2.2 state exports **67,580 steps /
881,930 bytes**, generates 96,005 calls, and takes 0.916 CPU seconds. This
certificate includes the newly built prerequisites needed by the target. It
is smaller than the sequential sum, which separately exports and saves every
new general lemma. Report: `build/proof-dev/arc-pruning-consumer/report.json`.

Full fresh construction of the final target (all prior dependencies included)
exports 1,871,880 steps / 18,941,838 bytes and generates 3,330,022 calls.
Report: `build/proof-dev/arc-pruning-verified/report.json`.

The proof improves on the planned literal first/last-contact rerouting:
join each retained endpoint to its first cycle contact, then join on the
cycle and reverse the second incoming path. Equal endpoints and contacts use
the existing zero-walk cases. The trapped-region proof is a general component
comparison: a new component either lies in a bounded retained-barrier component,
or avoids the deleted region and is contained in its old bounded component.
This avoids building an extra far-away point and escape path.

Measured optimization: `grid-prune-access` initially used `third_vertex` with
the same forbidden point twice. Selecting from two distinct vertices instead
reduced its certificate from 22,974 to 20,985 steps (298,124 to 271,455 bytes),
and generation from 33,000 to 29,259 calls. An unused component-membership
application was also removed from `trapped-pruning` (127 generated calls).

Workflow: incremental compilation, first-contact adapters, scoped folding,
and compact proof-dev reports worked. The principal representation friction
was a raw unary/projection alias at X matching its instantiated definition;
two explicit local unfold scopes resolved those boundaries. Missing folds
for component/boundedness operators initially exposed too much structure;
adding the intended folds avoided that work. No new matcher, unchecked
conversion, or increased normalization budget was needed. Costs above are
successful proof construction, not the failed development attempts. Token
usage is unmeasured.

Validation: 918 definition-only challenges (axiom preservation, idempotence,
streams and printer checks), all 909 registered callbacks through source-index
checks, module recompilation checks, and the pruning package's three-mode
report assertions. Surrounding-cycle extraction and arc/accessibility targets
still reject with “not implemented”; milestone 2.4 is next.


Historical records, not the current status. Counts and timings describe their
own checkpoints and may contradict later entries. The former documents are
preserved below; new run measurements belong in runner JSON reports.

## 2026-11-16: milestone 2.2, external-ear extraction

Milestone 2.2 is complete. `grid-two-connected-ear` takes two finite
two-connected elementary edge families E,H on one grid, with H a proper
subfamily of E. It constructs a nonempty vertex-simple walk with distinct
endpoints, exactly those endpoints in contact with bigunion(H), and edges
in E and outside H. The conclusion also packages edge-set inclusion and
disjointness. It does not assume an ear, first-contact points, or polygon
traversals. One-edge ears are admitted.

All four new theorems passed continuation, fresh-from-axioms, saved-result
reuse, and independent checking. The sequential continuation starts from
`arc-cycle-cuts-final/grid-polygon-cut-vertices-theory.umd`. Report:
`build/proof-dev/arc-ears-final/report.json`.

| Theorem | Exported steps | Generated calls | Certificate bytes | Generation CPU seconds |
|---|---:|---:|---:|---:|
| walk-first-hit-index | 4,683 | 6,986 | 59,010 | 0.421 |
| grid-edge-external-contact | 5,074 | 7,208 | 64,293 | 0.418 |
| grid-walk-first-contact | 25,517 | 39,607 | 328,252 | 0.764 |
| grid-two-connected-ear | 45,253 | 70,793 | 588,026 | 0.886 |
| Total | **80,527** | **124,594** | **1,039,581** | **2.488** |

Continuation generation partitions into 124,570 target / 0 nested named
preparation / 24 outside calls. Unnamed lazy preparation remains attributed
to its enclosing target. Fresh ear construction exports 929,607 steps and
9,367,736 bytes, generating 1,640,264 calls: 1,572,470 named preparation,
67,784 target, and 10 outside. Each saved-result reuse exports four steps
(6 generated calls, 40 bytes). Tokens are unmeasured.

The four nonoverlapping first-contact construction scopes generate 6,549 calls
for prefix selection, 8,223 for excluding old edges, 18,112 for geometric
contact, and 6,709 for the final-edge/witness interface. The ear assembly
scopes generate 5,519 calls selecting an extra edge, 22,872 for the single-edge
case, and 42,388 for the outside-vertex case. These are generated inclusive
scope costs with nested operations included, not exported per-lemma costs.
The named preparation is already loaded for these continuation measurements.

Construction:

1. Choose an edge of E outside H using subset extensionality. If both endpoints
   belong to bigunion(H), that edge is the ear.
2. Otherwise select one endpoint outside H. Select two distinct vertices b,c
   in H. Two-connectivity gives a path from the outside point to b avoiding c.
3. Choose its first H vertex by membership minimum of the bounded index
   predicate. The sliced prefix has no edge in H. Elementary grid-edge
   intersection classification shows its trace meets H only at its end b'.
4. Join the outside point to c while avoiding b', and take another first-contact
   prefix. Its end c' differs from b'. Reverse the first prefix and apply the
   existing `walk-simple-splice`. Its trace remains in the two prefix traces,
   and loop deletion preserves the external-edge predicate. This yields the ear.

The first-hit index interface uses the existing membership-minimum theorem
directly; it avoids building an auxiliary function graph of Boolean events.
The proof selects the outside endpoint before the main construction, so the
two endpoint alternatives do not duplicate the two-path argument. Exact
edge-image facts are packaged by a common helper rather than rederived in
each mathematical branch. Reversal and simple splicing reuse existing laws.

Validation includes all 905 statement builds with definition-only checks,
reuse and streams; all 896 registered callbacks; source-search/module/plan
tests; and the `ears` arc package (which also checks the final arc targets
remain unavailable). Fresh verification passed without a new initialization
repair. No kernel, axioms, checker, or implementations changes were made.

Workflow: the named first-contact interface, bounded matching, scope profiles,
and previous slice/reversal/splicing laws helped keep this to one complete
consumer milestone. Friction was mostly explicit endpoint transport, natural
index totalization, and keeping disjointness folded under existential binders.
`topology_application` now reports the offending term on a shape mismatch.
Projection repacking was proved through the grid-edge definition, never by
assuming arbitrary-object pair eta. Trial artifacts were removed; reports
and the final continuation state remain. Next is 2.3, interior-edge pruning.

## 2026-11-16: milestone 2.1, cycle cuts and vertex avoidance

All five results passed continuation, fresh-from-axioms, saved-result reuse,
and independent checking. Sequential continuation starts from
`arc-closed-minimum-verified-2/compact-interval-minimum-theory.umd`.
Authoritative report: `build/proof-dev/arc-cycle-cuts-final/report.json`.

| Theorem | Exported steps | Generated calls | Certificate bytes | Generation CPU seconds |
|---|---:|---:|---:|---:|
| grid-polygon-cut-arms | 38,697 | 60,905 | 501,246 | 0.938 |
| grid-walk-avoiding | 8,194 | 13,068 | 104,126 | 0.404 |
| grid-polygon-avoiding-indices | 16,234 | 22,087 | 209,286 | 0.392 |
| grid-polygon-avoiding-vertex | 2,753 | 3,998 | 34,517 | 0.390 |
| grid-polygon-cut-vertices | 12,888 | 17,814 | 165,430 | 0.417 |
| Total | **78,766** | **117,872** | **1,014,605** | **2.540** |

Continuation generated calls partition into 117,842 target / 0 nested named
preparation / 30 outside. Unnamed lazy preparation remains attributed to its
builder; this is not a claim that all calls are mathematical applications.
All saved-result reuses cost 4 exported / 6 generated / 40 bytes.
Fresh cut-vertices costs 1,472,670 exported / 2,614,409 generated, including
2,599,363 named prerequisite calls. Fresh avoidance at arbitrary vertices
costs 1,506,272 exported / 2,682,274 generated, including 2,679,588 prerequisite
calls. Do not add these inclusive fresh totals together. Tokens were unmeasured.

The ordered construction reuses K3,3's slice/contact helpers with four slots
0<=i<j<=n. The return arm includes the closing edge; the old nonempty-arm
polygon constructor plus cycle saturation establishes exact edge coverage.
If the forbidden point is in one arm, endpoint-only intersection excludes it
from the other. Reversal gives the requested orientation, ordinal trichotomy
handles either order, and a zero walk handles equal joining endpoints.
The point-based cut theorem packages both arms in one paired existential.

Fresh verification caught a real initialization-order failure in the reversal
prerequisites. Local explicit unfolding now overrides the registered-constructor
boundary while respecting caller-supplied boundaries; projection matching can
expose a pair without expanding its fields. Stored projection aliases retain
their kernel equality when transported through context composition. The reversal
builders finish matching within their constructor scopes. Every conversion is
proved by kernel equality; no pair eta, assumptions, or validation bypasses
were added.

Focused validation: 190 FOL checks; 17 negative FOL modes; 36 planning checks
with independent replay and linear deep-DAG/environment regressions; all 901
Jordan statement builds, 892 source callbacks, proof-search/plan tests, and the
cycle-cuts arc package. The package also checks that the final arc targets remain
unavailable. K3,3 passed continuation/fresh/reuse in `cycle-cuts-k33-regression`:
fresh 2,398,309 exported / 4,314,317 generated / 24,306,765 bytes, compared with
2,404,409 / 4,339,764 / 24,367,678 before the matcher repair.

The shared slice/contact library avoided a duplicate path theory. Fresh checking
was essential: continuation alone hid the reversal issue. Scoped unfolding,
source-endpoint diagnostics, and the bounded matcher tests resolved it without
broad normalization. The main friction was a stored projection alias differing
from the canonical application node; the infrastructure repair now covers that
case. Trial dumps/certificates were pruned, retaining reports and the final state.
Milestone 2.2 (ear extraction) remains next; arc nonseparation is not proved.

## Former README

# Jordan curve theorem

The metric and open-set laws, connectedness of intervals, continuous images, the
real axis and the complex plane are proved. Constant and coordinate curves are
continuous. Closed intervals and continuous images of compact sets are compact.
Balls are path connected. Path components of open plane sets are open and
relatively closed; every open connected plane set is path connected.
Finite rectilinear walks support zero and single edges, vertex append,
endpoint preservation and the append trace-union identity. Two points of a
ball admit a finite rectilinear joining walk. Rectilinear reachability regions
and their relative complements are open in open ambient sets. Open connected
sets admit finite rectilinear joining, and paths in open sets admit finite
rectilinear replacements. Grid-edge intersections are classified, and nonempty
finite sets of reals have an attained minimum. A finite real coordinate set
also has a next coordinate above any member with a nonempty upper tail.
Any two ordered members admit a finite walk of consecutive coordinates.
Its horizontal and vertical embeddings have grid edges, preserve endpoints,
and stay inside the corresponding coarse segment. Finite ordered coordinate
segments have packaged grid-refinement witnesses with these properties.
Whole valid walks can also be refined in any finite coordinate grid containing
their vertices, preserving endpoints and remaining in the original trace.
Endpoint ordering is no longer required: an aligned pair of finite-grid
vertices admits a finite grid-edge walk contained in its axis trace.
Walk reversal preserves validity, and coordinate-segment traces are unchanged
by exchanging their endpoints. Whole-walk trace preservation and arbitrary ambient-set containment under
reversal are proved. Concatenation preserves arbitrary edge predicates,
geometric validity and common ambient-set containment; its trace is exactly
the union of the two input traces. Bounded slices preserve geometry, and
repeated-vertex loops can be deleted while preserving arbitrary edge predicates.
Minimum length supplies a vertex-simple reduction; in particular, every valid
walk has a vertex-simple refinement in its own coordinate grid, with the same
endpoints and trace containment. Every nonzero simple grid walk now has an
injective continuous parametrization with exactly its trace and endpoints.
Consequently, distinct rectilinearly joined points admit an injective path
in the same ambient set. Distinct points in an open connected plane set
therefore admit an arc, and paths between distinct points in open sets can
be replaced by arcs. Arc joining is symmetric and persists in larger sets.
Two arcs meeting only at their oppositely paired endpoints now concatenate
to a simple closed curve. A simple grid walk of at least two edges meets
a grid edge closing its endpoints only at those endpoints. Every such grid
polygon has an exact simple closed curve parametrization; its trace is
compact and its complement is open. Grid-edge traces lie on the grid
coordinate lines and avoid the interiors of consecutive grid cells. The same
holds for complete grid walks and polygon traces. Coordinate rectangles
are open and path connected, hence connected, including degenerate or empty rectangles.
Strictly ordered bounds give nonempty rectangles. Every consecutive grid-cell
interior lies in a single component of a polygon complement on that grid.
Adjacent cells across an omitted polygon side lie in one complement component,
with the shared boundary point constructed from the consecutive coordinates.
Jordan itself is not yet proved. See [Plan.md](Plan.md) for the exact statement, researched proof
routes, prerequisites, and implementation milestones.

```sh
make build-axioms print-dump definitions/build-jordan-challenge
mkdir -p build/jordan
./build-axioms --universes 1 build/jordan/axioms.umd
./definitions/build-jordan-challenge jordan-curve \
  build/jordan/axioms.umd build/jordan/challenge.umd
./print-dump --math build/jordan/challenge.umd
```

Use `--list` to see the initial metric/topology challenges, or `--all` in place
of a challenge name to load their definitions without choosing a challenge.
`make check-jordan-definitions` checks the definition-only setup.

## Prove the initial topology results

```sh
make prover/prove-topology check-solution
./definitions/build-jordan-challenge ball-open \
  build/jordan/axioms.umd build/jordan/ball.umd
./prover/prove-topology build/jordan/ball.umd build/jordan/ball.ump \
  --save-state build/jordan/topology.umd
./check-solution build/jordan/ball.umd build/jordan/ball.ump

./prover/prove-topology --list
make check-topology
```

The prover fetches already established algebra and topology from a saved theory,
or proves the required dependencies when starting from bare axioms. Reusing a saved
challenge theorem exports four steps. `jordan-curve` remains statement-only and
is rejected by the prover.

## Topology milestone costs

Measured by `tests/test-topology.py`, in the order below, after separately preparing
the named real/complex prerequisites listed in that test. Each row includes new
helper lemmas needed at that point; subsequent rows reuse them. These are not costs
of applying an already proved metric theorem.

| Challenge | Exported steps | Generated steps | Proof bytes |
|---|---:|---:|---:|
| Distance symmetry | 5,653 | 7,599 | 72,539 |
| Zero distance iff normalized equality | 16,535 | 27,057 | 212,802 |
| Triangle inequality | 5,211 | 7,492 | 66,411 |
| Nonnegativity | 146 | 178 | 1,832 |
| Open balls are open | 6,917 | 9,736 | 86,887 |
| Empty set is open | 1,663 | 2,422 | 20,208 |
| Plane is open | 5,124 | 8,207 | 64,500 |
| Binary union is open | 7,252 | 9,937 | 91,294 |
| Binary intersection is open | 9,507 | 12,857 | 122,155 |
| Arbitrary union is open | 5,628 | 7,412 | 70,752 |
| Constant curve is continuous | 17,669 | 26,265 | 226,659 |
| Open subset is relatively open | 2,686 | 4,047 | 32,710 |
| Relatively open in open ambient set is open | 1,178 | 1,738 | 14,505 |
| Plane subset is open in itself | 3,153 | 5,201 | 38,895 |
| Empty set is relatively open | 2,662 | 4,090 | 32,469 |
| Empty set is connected | 3,826 | 5,228 | 47,673 |
| Singleton complex set is connected | 6,091 | 8,393 | 77,129 |
| Relative openness restricts to smaller subsets | 4,756 | 6,729 | 59,902 |
| Relative openness is transitive | 3,998 | 5,731 | 49,792 |
| Relative binary union is open | 7,608 | 10,464 | 95,700 |
| Connected union with nonempty intersection | 14,920 | 20,745 | 191,727 |
| Nonexpansive maps are continuous | 3,895 | 4,998 | 49,698 |
| Real-axis distance equals absolute difference | 634 | 1,238 | 8,302 |
| Real-axis curve is nonexpansive | 4,707 | 6,598 | 59,713 |
| Real-axis curve is continuous | 66 | 81 | 808 |
| Closed interval membership | 1,384 | 2,359 | 16,764 |
| Closed interval endpoints | 455 | 607 | 5,970 |
| Closed interval nonemptiness | 1,868 | 3,055 | 22,944 |
| Supremum stays in the closed interval | 3,979 | 5,546 | 49,630 |
| Relative openness supplies a ball neighborhood | 4,907 | 6,592 | 61,100 |
| Strict absolute-value bound | 1,384 | 1,772 | 17,951 |
| Real-axis ball membership | 152 | 179 | 1,966 |
| One-sided ball proximity from the left | 1,220 | 1,672 | 16,105 |
| One-sided ball proximity from the right | 339 | 404 | 4,422 |
| Larger nearby real below a strict bound | 4,725 | 6,153 | 60,466 |
| Closed intervals are connected | 20,991 | 28,587 | 271,139 |
| Local characterization of relative openness | 8,053 | 10,669 | 102,726 |
| Continuous preimage of an open set | 10,054 | 13,606 | 128,764 |
| Continuous images preserve connectedness | 17,328 | 24,730 | 222,811 |
| Continuous closed-interval images are connected | 181 | 226 | 2,348 |
| The unit-interval curve image is connected | 159 | 227 | 1,963 |
| Pairwise connected-subset criterion | 8,113 | 11,026 | 103,283 |
| The real axis is connected | 4,027 | 5,914 | 51,333 |
| Horizontal curves are nonexpansive | 5,462 | 8,523 | 69,822 |
| Vertical curves are nonexpansive | 5,406 | 8,450 | 69,005 |
| Horizontal curves are continuous | 66 | 81 | 817 |
| Vertical curves are continuous | 66 | 81 | 817 |
| The complex plane is connected | 7,147 | 10,204 | 90,189 |
| The empty set is compact | 3,733 | 5,326 | 46,581 |
| Singletons are compact | 3,882 | 5,448 | 48,913 |
| Finite subcovers restrict to smaller subsets | 2,452 | 3,463 | 30,189 |
| Combining finite subcovers | 6,180 | 8,505 | 77,573 |
| Binary unions of compact sets | 4,854 | 6,945 | 60,611 |
| A cover member supplies a finite subcover | 2,030 | 3,188 | 24,792 |
| Adjoining one cover member | 283 | 357 | 3,591 |
| Degenerate interval is a singleton | 1,941 | 3,123 | 24,006 |
| Closed intervals are compact | 17,895 | 24,004 | 231,288 |
| Finite original indices of a subcover | 4,560 | 6,547 | 58,199 |
| Ambient open envelope | 1,991 | 3,158 | 24,357 |
| Envelope preserves the relative-open trace | 4,035 | 5,790 | 50,361 |
| Relative-open cover compactness | 7,806 | 10,967 | 99,491 |
| Continuous images preserve compactness | 11,519 | 15,983 | 147,792 |
| Distinct points have positive distance | 356 | 419 | 4,543 |
| Disjoint balls from the radius sum | 1,977 | 2,758 | 24,757 |
| Disjoint open neighborhoods of distinct points | 4,146 | 5,724 | 52,463 |
| A neighborhood avoids the empty set | 1,674 | 2,503 | 20,780 |
| A neighborhood avoids smaller sets | 2,775 | 3,935 | 34,902 |
| Avoiding neighborhoods combine for binary union | 5,649 | 7,905 | 71,213 |
| A finite family has a common avoiding neighborhood | 3,559 | 5,032 | 44,567 |
| A point outside a compact set has an avoiding neighborhood | 6,220 | 8,576 | 79,178 |
| Compact plane subsets are closed | 5,580 | 7,801 | 70,322 |
| The empty plane subset is bounded | 2,523 | 4,069 | 30,969 |
| Subsets of bounded sets are bounded | 3,005 | 4,139 | 36,925 |
| Binary unions of bounded sets are bounded | 4,307 | 5,557 | 53,954 |
| Metric balls are bounded | 2,772 | 3,667 | 34,306 |
| Finite unions of bounded sets are bounded | 3,349 | 4,745 | 41,778 |
| Compact plane subsets are bounded | 4,797 | 6,755 | 60,649 |
| Positive tolerance splitting | 4,424 | 5,770 | 56,630 |
| Nonexpansive maps are uniformly continuous | 4,274 | 5,494 | 54,235 |
| Finite positive families have a positive lower bound | 13,971 | 18,824 | 179,085 |
| Local doubled-ball oscillation estimate | 8,437 | 11,703 | 109,768 |
| Shared finite ball cover and radius bound | 7,987 | 10,396 | 102,032 |
| Uniform continuity on compact real subsets | 15,271 | 21,430 | 197,217 |
| Uniform continuity on closed real intervals | 1,001 | 1,124 | 13,332 |
| Uniform continuity on the unit interval | 128 | 197 | 1,533 |
| Avoiding doubled ball outside a closed set | 4,107 | 5,384 | 51,196 |
| Metric gap from an avoiding doubled ball | 3,303 | 4,840 | 41,394 |
| Compact versus closed positive separation | 11,917 | 16,360 | 152,681 |
| Compact versus compact positive separation | 219 | 270 | 2,806 |
| Compactness after removing an ambient open set | 10,423 | 14,086 | 132,778 |
| Compactness of a relative-open complement | 4,307 | 6,329 | 54,262 |
| Inverse continuity of an injective compact restriction | 11,075 | 15,481 | 142,562 |
| Maximum is nonexpansive | 1,298 | 1,581 | 16,729 |
| Minimum is nonexpansive (duality) | 667 | 863 | 8,890 |
| Clamping returns a real | 151 | 223 | 2,128 |
| Reversal returns a real | 15 | 29 | 193 |
| Clamping scalar distance bound | 353 | 427 | 4,684 |
| Reversal preserves scalar distance | 1,054 | 2,251 | 13,882 |
| Shared real-valued graph typing | 3,799 | 5,186 | 47,392 |
| Shared real-domain graph evaluation | 167 | 212 | 2,089 |
| Shared real-valued nonexpansive graph theorem | 4,392 | 6,136 | 56,013 |
| Clamp graph is nonexpansive | 2,813 | 3,811 | 35,311 |
| Reversal graph is nonexpansive | 2,764 | 3,698 | 34,595 |
| Clamp graph is continuous | 65 | 80 | 805 |
| Reversal graph is continuous | 65 | 80 | 805 |
| Clamping lands in the unit interval | 768 | 1,652 | 9,817 |
| Clamping fixes the unit interval | 857 | 1,172 | 10,865 |
| Reversing twice normalizes the parameter | 564 | 1,274 | 7,327 |
| Reparametrized graph evaluation | 251 | 312 | 3,126 |
| Shared typing of real-valued reparametrization | 5,606 | 7,953 | 70,932 |
| Shared nonexpansive reparametrization theorem | 6,806 | 9,559 | 87,925 |
| Clamping a continuous curve | 176 | 243 | 2,352 |
| Reversing a continuous curve | 176 | 243 | 2,352 |
| Reversal preserves the unit interval | 868 | 1,582 | 11,132 |
| Clamping fixes curve values on the unit interval | 546 | 672 | 6,884 |
| Reversed curve evaluation | 133 | 162 | 1,689 |
| Reversal swaps endpoints | 602 | 1,506 | 7,762 |
| Clamping preserves the curve image | 3,097 | 4,970 | 39,032 |
| Reversal preserves the curve image | 3,814 | 5,627 | 48,349 |
| Positive radius under a positive scale (with ordered-product interfaces) | 5,154 | 7,111 | 65,425 |
| Positive Lipschitz bound implies continuity | 4,671 | 6,041 | 59,911 |
| Absolute-product bound | 1,514 | 2,541 | 19,498 |
| Affine parameter evaluation | 294 | 374 | 3,727 |
| Affine positive Lipschitz bound | 6,048 | 8,165 | 77,717 |
| Affine continuity | 224 | 257 | 3,220 |
| Composed curve evaluation | 239 | 352 | 3,028 |
| General continuous composition | 8,280 | 11,355 | 107,746 |
| Affine parameters are real-valued and continuous | 2,658 | 3,648 | 32,654 |
| Continuous affine reparametrization | 420 | 668 | 5,695 |
| Pasted curve evaluation | 444 | 581 | 5,626 |
| Pasted curve graph typing | 6,658 | 10,024 | 85,157 |
| Continuity at an agreeing joining point | 9,638 | 14,092 | 125,637 |
| Continuity of pasted curves | 15,586 | 22,441 | 204,668 |
| Unit midpoint facts | 973 | 2,666 | 12,328 |
| Continuity of concatenation | 2,217 | 3,065 | 28,526 |
| Concatenation evaluation | 2,168 | 3,833 | 27,195 |
| Concatenation endpoints | 1,317 | 2,267 | 16,676 |
| Concatenation parameter ranges | 2,383 | 4,249 | 31,064 |
| Left-half parameter preimages | 1,318 | 1,958 | 16,802 |
| Right-half parameter preimages | 3,186 | 5,051 | 40,819 |
| Concatenation image union | 10,143 | 13,946 | 130,368 |
| Paths in larger sets | 1,732 | 2,511 | 20,960 |
| Path reversal | 416 | 523 | 5,168 |
| Path concatenation | 778 | 970 | 9,981 |
| Connected image of a path | 66 | 93 | 813 |
| Symmetry of path joining | 3,595 | 5,031 | 45,593 |
| Transitivity of path joining | 2,511 | 3,478 | 31,779 |
| Constant curve evaluation | 189 | 233 | 2,401 |
| Constant paths | 2,337 | 3,562 | 28,967 |
| Reflexivity of path joining | 1,659 | 2,712 | 20,702 |
| Curve endpoints belong to its image | 1,776 | 3,227 | 22,303 |
| Path endpoints belong to its ambient set | 1,293 | 1,970 | 15,604 |
| Joined points belong to the ambient set | 1,697 | 2,743 | 20,911 |
| Path joining in larger sets | 1,533 | 2,377 | 19,059 |
| Component containment | 1,677 | 2,747 | 20,144 |
| Base point belongs to its component | 1,735 | 2,791 | 20,997 |
| Joined points have equal components | 2,759 | 4,194 | 34,467 |
| Path connected implies connected | 3,373 | 5,142 | 42,737 |
| Unit-interval product closure | 1,046 | 1,370 | 13,229 |
| Prefix continuity | 18 | 45 | 231 |
| Prefix evaluation | 565 | 684 | 7,097 |
| Prefix endpoints | 762 | 1,393 | 9,756 |
| Prefix image containment | 2,494 | 3,800 | 31,018 |
| Prefix of a path | 1,810 | 2,604 | 22,052 |
| Image points are joined to the start | 2,047 | 2,901 | 25,620 |
| Path image lies in the start component | 2,239 | 3,467 | 27,111 |
| Components are path connected | 4,993 | 7,461 | 62,787 |
| Components are connected | 42 | 67 | 520 |
| Segment continuity | 8 | 22 | 99 |
| Segment evaluation | 117 | 141 | 1,490 |
| Segment endpoints | 721 | 1,274 | 9,242 |
| Segment interval bound | 6,036 | 9,366 | 77,248 |
| Real-valued continuity elimination | 1,918 | 2,642 | 23,444 |
| Horizontal curve evaluation | 210 | 273 | 2,622 |
| Vertical curve evaluation | 210 | 273 | 2,622 |
| Horizontal segment continuity | 111 | 146 | 1,360 |
| Vertical segment continuity | 109 | 144 | 1,332 |
| Horizontal segment evaluation | 282 | 341 | 3,629 |
| Vertical segment evaluation | 270 | 329 | 3,457 |
| Horizontal segment endpoints | 986 | 1,630 | 12,564 |
| Vertical segment endpoints | 973 | 1,610 | 12,391 |
| Maximum strict upper bound | 8 | 36 | 99 |
| Interval strict bounds | 1,379 | 1,832 | 17,867 |
| Interval distance bound | 512 | 694 | 6,587 |
| Ball coordinate characterization | 593 | 720 | 7,793 |
| Horizontal segment containment in ball | 2,538 | 3,845 | 31,633 |
| Vertical segment containment in ball | 2,531 | 3,838 | 31,548 |
| Horizontal path in ball | 66 | 90 | 818 |
| Vertical path in ball | 66 | 90 | 818 |
| Ball point coordinate bounds | 148 | 162 | 1,970 |
| Mixed-coordinate corner in ball | 302 | 375 | 3,951 |
| Joining points in a ball | 2,704 | 4,062 | 33,998 |
| Ball path connectedness | 2,181 | 3,453 | 26,623 |
| Ball connectedness | 66 | 81 | 817 |
| Path components of open sets are open | 5,342 | 7,528 | 67,179 |
| Components of outside points avoid a component | 2,702 | 4,165 | 33,536 |
| Component relative complements are open | 5,150 | 7,041 | 64,424 |
| Connected subsets lie in a component | 8,415 | 11,438 | 105,527 |
| Open connected sets are path connected | 3,109 | 4,561 | 38,668 |
| Unjoined points have disjoint components | 3,658 | 5,474 | 45,933 |
| Two path components give two connected pieces | 5,835 | 8,301 | 73,023 |
| Continuous curve image compactness | 249 | 340 | 3,160 |
| Continuous curve complement openness | 96 | 123 | 1,227 |
| Conditional Jordan reduction to path components | 3,031 | 3,823 | 38,261 |
| Axis curve continuity | 2,261 | 3,213 | 28,075 |
| Axis curve endpoints | 2,281 | 3,279 | 29,328 |
| Axis trace endpoints | 734 | 1,062 | 8,969 |
| Axis trace connectedness | 66 | 83 | 821 |
| Axis trace compactness | 65 | 82 | 809 |
| Axis trace path joining | 1,254 | 1,905 | 15,208 |
| Zero-edge walk singleton trace | 3,651 | 5,373 | 45,446 |
| Zero-edge walk validity | 3,275 | 4,648 | 41,322 |
| Zero-walk endpoints | 305 | 432 | 3,790 |
| Walk start belongs to trace | 2,193 | 3,463 | 26,715 |
| Contained walk start belongs to ambient set | 1,186 | 1,809 | 14,246 |
| Reflexive rectilinear joining | 6,656 | 9,805 | 83,610 |
| Single-edge walk endpoints | 2,962 | 4,504 | 36,480 |
| Single-edge walk validity | 7,086 | 10,420 | 89,818 |
| Single-edge walk trace | 5,852 | 8,183 | 73,384 |
| Finite walk joining along an axis segment | 2,202 | 3,019 | 27,256 |
| Walk ambient-set enlargement | 1,778 | 2,577 | 21,553 |
| Rectilinear joining ambient-set enlargement | 1,659 | 2,475 | 20,635 |
| Append preserves graph functionality (including graph insertion preparation) | 10,533 | 16,157 | 134,670 |
| Append preserves old vertex values | 3,585 | 5,241 | 44,339 |
| Appended vertex is the new endpoint | 4,720 | 7,251 | 59,008 |
| Append walk domain | 4,636 | 6,370 | 57,148 |
| Append walk range | 2,074 | 3,221 | 25,627 |
| Appending an aligned edge preserves validity | 9,734 | 14,698 | 123,972 |
| Append preserves the starting vertex | 468 | 590 | 6,012 |
| Append trace union (including indexed-union preparation) | 16,056 | 23,511 | 204,079 |
| Append within an ambient set | 626 | 836 | 7,880 |
| Extend a rectilinear joining witness | 2,668 | 3,608 | 33,716 |
| Aligned segment stays in a ball | 3,679 | 5,084 | 47,316 |
| Shared ball-corner geometry | 734 | 944 | 9,751 |
| Finite rectilinear joining in a ball | 3,025 | 4,401 | 37,976 |
| Extend a route through an ambient ball | 4,220 | 6,039 | 52,951 |
| Rectilinear region ambient inclusion | 1,677 | 2,747 | 20,144 |
| Rectilinear region contains its starting point | 2,098 | 3,529 | 25,580 |
| Rectilinear region is open | 5,344 | 7,474 | 67,245 |
| Relative complement of a rectilinear region is open | 6,000 | 8,317 | 75,982 |
| Connected subset stays in a rectilinear region | 5,588 | 8,174 | 69,763 |
| Open connected sets admit finite rectilinear joining | 2,511 | 3,801 | 30,737 |
| Replace a path in an open set by a rectilinear walk | 3,162 | 4,598 | 39,018 |
| Grid adjacency symmetry | 67 | 100 | 838 |
| No intervening grid coordinate | 3,113 | 4,567 | 39,881 |
| Grid edges are axis aligned | 944 | 1,166 | 12,217 |
| Grid neighbors are real coordinate members | 586 | 742 | 7,470 |
| Undirected adjacency endpoint property | 819 | 1,060 | 10,619 |
| Grid-edge endpoints are grid vertices | 1,806 | 2,696 | 23,274 |
| Vertical segment coordinate bounds | 1,999 | 3,237 | 25,022 |
| Horizontal segment coordinate bounds | 1,997 | 3,231 | 24,979 |
| Unoriented adjacent span endpoint property | 2,761 | 4,042 | 35,643 |
| Adjacent coordinates are distinct | 1,380 | 1,636 | 17,579 |
| Equal complex coordinates imply equal points | 821 | 1,109 | 10,298 |
| A grid vertex on an edge is an endpoint | 4,937 | 7,109 | 64,933 |
| Axis traces consist of complex points | 104 | 120 | 1,365 |
| Grid edges have exactly one orientation | 551 | 673 | 6,925 |
| Grid traces preserve their fixed coordinate | 3,973 | 5,886 | 51,603 |
| Transverse grid edges meet at common endpoints | 2,823 | 4,156 | 35,543 |
| Next coordinate bounds every later coordinate | 1,892 | 2,804 | 23,675 |
| Uniqueness of the next coordinate | 908 | 1,215 | 11,554 |
| Ordered adjacent intervals coincide or meet at endpoints | 5,773 | 7,966 | 75,025 |
| Min and max orient adjacent coordinates | 2,238 | 3,192 | 28,274 |
| Equal adjacent spans have equal unordered endpoints | 3,712 | 5,092 | 47,849 |
| Unoriented adjacent spans coincide or meet at endpoints | 2,241 | 2,983 | 29,028 |
| Vertical grid-edge trace coordinates | 1,878 | 2,436 | 23,859 |
| Horizontal grid-edge trace coordinates | 2,097 | 2,685 | 26,493 |
| Vertical grid-edge intersections | 5,880 | 8,710 | 76,853 |
| Horizontal grid-edge intersections | 5,773 | 8,604 | 75,355 |
| General grid-edge intersection | 2,295 | 3,227 | 30,548 |
| Singleton least element | 1,508 | 2,260 | 18,555 |
| Least-element uniqueness | 1,788 | 2,721 | 22,026 |
| Least element under insertion | 5,280 | 7,633 | 66,775 |
| Finite real minimum existence | 10,311 | 13,498 | 130,205 |
| Choice of a least real element | 1,697 | 2,338 | 20,719 |
| Finite real minimum | 29 | 52 | 354 |
| Upper-coordinate membership | 1,371 | 2,345 | 16,479 |
| Least larger coordinate is adjacent | 2,224 | 3,291 | 27,905 |
| Next coordinate in a finite real set | 2,692 | 4,361 | 32,943 |
| Next coordinate stays below a larger member | 1,023 | 1,502 | 12,679 |
| Exact removal of the next coordinate | 5,624 | 7,924 | 71,069 |
| Finiteness of upper-coordinate tails | 1,741 | 2,840 | 20,997 |
| Next-coordinate cardinality decrement | 539 | 684 | 6,843 |
| Interval splitting at an intermediate point | 4,416 | 6,345 | 55,531 |
| Zero walk satisfies every edge predicate | 1,515 | 2,234 | 18,642 |
| Append preserves a universal edge predicate | 9,989 | 15,627 | 126,770 |
| Start a zero-edge coordinate walk | 2,837 | 4,268 | 35,254 |
| Append the next coordinate to a coordinate walk | 5,160 | 7,206 | 64,931 |
| Walk endpoints lie in the vertex image | 7,285 | 10,801 | 91,152 |
| Coordinate-walk endpoints belong to the coordinate set | 1,414 | 2,148 | 17,134 |
| Advance a coordinate walk and decrease its tail count | 3,047 | 6,558 | 38,001 |
| Complete a coordinate walk by natural induction | 9,404 | 12,768 | 122,265 |
| Finite consecutive-coordinate walk existence | 3,743 | 5,531 | 46,670 |
| Consecutive coordinate values strictly increase | 2,720 | 3,531 | 33,656 |
| Coordinate-walk vertex monotonicity | 8,400 | 11,486 | 108,472 |
| Walk values belong to the vertex image | 6,030 | 8,817 | 74,999 |
| Individual vertices lie between the endpoints | 4,372 | 6,238 | 54,896 |
| Vertex image lies between the endpoints | 6,008 | 8,824 | 76,293 |
| Intervals between members stay in the containing interval | 1,832 | 2,595 | 22,656 |
| Spans between coordinate-walk vertices stay between endpoints | 295 | 392 | 3,778 |
| Explicit affine inverse parameter | 2,095 | 4,148 | 26,919 |
| Affine traversal covers its endpoint interval | 2,123 | 3,078 | 26,791 |
| Horizontal segment covers intermediate coordinates | 1,951 | 3,106 | 24,345 |
| Vertical segment covers intermediate coordinates | 1,884 | 3,038 | 23,446 |
| Mapped walk length, function and domain | 355 | 497 | 4,750 |
| Mapped walk vertex evaluation | 499 | 593 | 6,179 |
| Mapped walk endpoint transport | 1,316 | 3,589 | 16,200 |
| Mapped vertex image containment | 2,287 | 6,074 | 28,122 |
| Transport arbitrary mapped endpoint-pair predicates | 5,268 | 8,133 | 66,703 |
| Rectilinear validity of a vertex map | 4,157 | 6,164 | 52,581 |
| Horizontal vertex embedding is a rectilinear walk | 2,568 | 3,445 | 32,348 |
| Vertical vertex embedding is a rectilinear walk | 2,562 | 3,446 | 32,307 |
| Horizontal embedding of a coordinate neighbor | 2,045 | 3,245 | 25,747 |
| Vertical embedding of a coordinate neighbor | 1,866 | 3,040 | 23,448 |
| Horizontal coordinate walks follow the grid | 4,717 | 6,060 | 59,853 |
| Vertical coordinate walks follow the grid | 4,082 | 5,355 | 51,450 |
| Combine start and edge-trace containment | 5,120 | 7,087 | 63,658 |
| Endpoints of horizontal vertex embeddings | 375 | 526 | 4,618 |
| Endpoints of vertical vertex embeddings | 371 | 522 | 4,579 |
| Coordinate criterion for horizontal segment membership | 1,125 | 1,535 | 13,942 |
| Coordinate criterion for vertical segment membership | 1,101 | 1,515 | 13,637 |
| Horizontal grid-edge trace inside a coarse segment | 3,266 | 4,499 | 41,194 |
| Vertical grid-edge trace inside a coarse segment | 2,984 | 4,160 | 37,549 |
| Horizontal embedded coordinate-walk trace containment | 7,353 | 11,834 | 94,174 |
| Vertical embedded coordinate-walk trace containment | 7,300 | 11,774 | 93,476 |
| Finite horizontal grid refinement witness | 3,894 | 5,332 | 49,564 |
| Finite vertical grid refinement witness | 3,763 | 5,197 | 47,760 |
| Reversed walk graph and domain | 357 | 424 | 4,758 |
| Reversed walk vertex evaluation | 316 | 397 | 3,893 |
| Reversed walk endpoint exchange | 3,254 | 5,258 | 40,588 |
| Reflected finite-index bounds | 5,635 | 9,216 | 72,495 |
| Reflected finite-index involution | 1,523 | 2,377 | 18,714 |
| Reflected finite-index adjacency | 4,972 | 7,879 | 63,189 |
| Reversal transports edge predicates | 5,259 | 8,341 | 66,451 |
| Reversed vertex range containment | 2,530 | 3,847 | 31,536 |
| Reversal preserves walk validity | 4,785 | 6,606 | 60,694 |
| Segment parameter reversal | 888 | 1,210 | 11,381 |
| Horizontal trace reversal | 4,294 | 6,066 | 54,548 |
| Vertical trace reversal | 4,297 | 6,065 | 54,582 |
| Aligned axis-trace symmetry | 2,409 | 3,389 | 31,159 |
| Individual edge trace inclusion | 3,012 | 4,599 | 36,862 |
| Final vertex belongs to trace | 4,781 | 6,950 | 60,343 |
| Reversed trace inclusion | 4,065 | 6,442 | 50,970 |
| Reflected edge endpoints | 3,924 | 7,478 | 49,682 |
| Whole-walk trace reversal | 4,112 | 6,214 | 52,022 |
| Reversal preserves ambient containment | 407 | 525 | 5,035 |
| Grid-edge symmetry | 1,478 | 2,174 | 18,699 |
| Reversal preserves grid edges | 3,361 | 4,467 | 42,021 |
| Horizontal refinement, arbitrary order | 3,893 | 5,220 | 50,300 |
| Vertical refinement, arbitrary order | 3,779 | 5,106 | 48,714 |
| Aligned finite-grid edge refinement | 7,821 | 10,998 | 101,423 |
| Concatenated vertex graph and domain | 356 | 512 | 4,774 |
| Concatenation length is natural | 1,566 | 2,343 | 19,043 |
| General concatenated vertex evaluation | 480 | 580 | 6,094 |
| Closed concatenation-index partition | 797 | 1,028 | 10,233 |
| Prefix index inclusion | 2,483 | 3,812 | 30,315 |
| Suffix index translation and cancellation | 5,341 | 7,894 | 67,128 |
| Strict prefix evaluation | 1,674 | 2,687 | 20,889 |
| Translated suffix evaluation | 2,131 | 3,295 | 26,593 |
| Concatenation final endpoint | 1,688 | 3,890 | 21,049 |
| Inclusive prefix evaluation at matching join | 2,583 | 3,708 | 32,691 |
| Concatenation initial endpoint | 260 | 500 | 3,304 |
| Concatenation vertex-carrier preservation | 10,713 | 15,884 | 136,476 |
| Successor under index translation | 1,707 | 2,469 | 21,289 |
| Concatenation preserves edge predicates | 10,804 | 16,539 | 138,049 |
| Concatenation geometric validity | 6,488 | 8,683 | 83,120 |
| Trace containment implies edge containment | 3,104 | 4,447 | 38,414 |
| Concatenation stays in its ambient set | 1,381 | 1,874 | 17,579 |
| Source traces lie in concatenation | 11,515 | 17,291 | 147,268 |
| Concatenation trace-union identity | 3,194 | 4,713 | 39,219 |
| Whole-walk finite grid refinement | 15,195 | 22,197 | 197,427 |
| Finite point sets span finite grids | 64 | 195 | 844 |
| Grid coordinates are real | 2,504 | 3,697 | 31,156 |
| Source complex points are grid vertices | 1,262 | 2,037 | 15,686 |
| Walk vertex image is finite | 4,750 | 6,782 | 59,822 |
| Walk vertices supply a finite real grid | 2,806 | 4,158 | 34,891 |
| Automatic grid refinement of a walk | 212 | 325 | 2,788 |
| Finite vertex union for a finite walk family | 6,897 | 9,874 | 87,328 |
| Member vertex images lie in family union | 1,405 | 2,093 | 17,044 |
| Common-grid refinement for finite walk families | 4,698 | 6,400 | 59,964 |
| slice-walk-graph | 356 | 511 | 4,774 |
| slice-walk-length-natural | 101 | 120 | 1,251 |
| slice-walk-value | 367 | 451 | 4,620 |
| slice-walk-endpoints | 2,926 | 4,771 | 36,530 |
| sum-index-strict | 2,779 | 4,249 | 34,179 |
| natural-interval-inclusion | 6,281 | 8,726 | 78,463 |
| slice-walk-edges | 5,817 | 9,258 | 73,861 |
| slice-walk-range | 3,798 | 5,558 | 48,142 |
| slice-walk-valid | 3,754 | 5,008 | 47,216 |
| walk-vertex-in-trace | 3,670 | 5,509 | 46,081 |
| slice-walk-trace-subset | 3,029 | 4,471 | 37,581 |
| slice-walk-in | 1,884 | 2,730 | 23,043 |
| walk-gap-indices | 3,010 | 4,436 | 37,569 |
| erase-walk-loop | 8,136 | 12,775 | 103,764 |
| erase-walk-loop-edges | 4,736 | 8,560 | 60,040 |
| walk-simple-reduction | 8,921 | 12,798 | 115,132 |
| walk-simple-grid-refinement | 4,513 | 6,191 | 57,177 |
| vertex-simple-injective | 3,123 | 4,508 | 40,050 |
| grid-edges-disjoint-endpoints | 3,312 | 4,598 | 42,334 |
| simple-grid-disjoint-edges | 9,686 | 16,030 | 125,158 |
| grid-edge-endpoints | 990 | 1,356 | 12,308 |
| grid-edges-shared-endpoint | 4,306 | 5,990 | 54,584 |
| separated-successor-pairs | 4,199 | 5,903 | 53,211 |
| simple-grid-nonadjacent-edges | 4,149 | 5,867 | 51,636 |
| simple-grid-adjacent-edges | 6,735 | 9,715 | 85,151 |
| concat-parameter-recovery | 869 | 1,293 | 11,061 |
| curve-join-parameters | 4,651 | 7,399 | 58,626 |
| concat-injective | 9,065 | 15,493 | 119,442 |
| arc-concat | 393 | 537 | 5,004 |
| segment-parameter-recovery | 1,295 | 1,843 | 16,512 |
| segment-parameter-injective | 2,120 | 3,357 | 26,643 |
| horizontal-segment-arc | 3,162 | 4,816 | 40,274 |
| vertical-segment-arc | 3,146 | 4,800 | 40,056 |
| arc-reversed | 2,970 | 4,150 | 37,869 |
| segment-parameter-injective-any-order | 2,833 | 3,966 | 36,030 |
| horizontal-segment-arc-any-order | 2,957 | 4,607 | 37,456 |
| vertical-segment-arc-any-order | 2,952 | 4,602 | 37,392 |
| grid-neighbor-separated | 486 | 560 | 6,161 |
| grid-edge-arc | 3,994 | 5,419 | 50,478 |
| grid-edges-excluded-endpoint | 3,875 | 5,605 | 49,183 |
| simple-grid-earlier-edge | 6,950 | 10,506 | 87,888 |
| simple-grid-prefix-intersection | 9,059 | 12,189 | 114,444 |
| prefix-trace-zero | 2,800 | 4,297 | 34,356 |
| prefix-trace-successor | 4,441 | 6,300 | 55,370 |
| grid-edge-prefix-arc | 4,576 | 6,633 | 57,208 |
| simple-grid-prefix-arc-step | 7,086 | 9,307 | 89,871 |
| simple-grid-walk-arc | 10,053 | 15,297 | 129,560 |
| walk-arc-path | 585 | 701 | 7,366 |
| walk-distinct-endpoints-nonzero | 629 | 808 | 7,762 |
| rectilinear-joined-arc | 5,106 | 7,005 | 64,705 |
| open-connected-arc-joined | 136 | 186 | 1,713 |
| open-path-joined-arc | 119 | 171 | 1,494 |
| arc-joined-subset | 1,696 | 2,592 | 21,166 |
| arc-joined-symmetric | 2,199 | 3,052 | 27,711 |
| curve-cycle-parameters | 6,291 | 9,992 | 80,911 |
| half-unit-bounds | 2,184 | 3,526 | 26,976 |
| concat-cycle-injective | 10,821 | 18,242 | 142,551 |
| arc-cycle | 839 | 1,160 | 10,598 |
| grid-edges-distinct-intersection | 2,858 | 4,186 | 35,676 |
| simple-grid-closing-edge-intersection | 5,921 | 9,261 | 75,152 |
| simple-grid-closing-intersection | 5,460 | 7,572 | 68,068 |
| grid-polygon-intersection | 4,908 | 6,558 | 60,844 |
| grid-polygon-curve | 6,100 | 8,529 | 77,308 |
| grid-polygon-compact | 1,980 | 2,820 | 24,492 |
| grid-polygon-complement-open | 1,962 | 2,804 | 24,263 |
| grid-lines-membership | 1,532 | 2,668 | 18,559 |
| open-rectangle-membership | 1,671 | 2,722 | 20,444 |
| grid-edge-trace-lines | 2,741 | 4,165 | 34,109 |
| grid-cell-lines-disjoint | 3,315 | 4,388 | 42,388 |
| grid-cell-edge-disjoint | 2,206 | 3,173 | 27,470 |
| grid-vertex-lines | 157 | 208 | 1,997 |
| grid-walk-trace-lines | 8,629 | 11,660 | 106,911 |
| grid-polygon-lines | 454 | 579 | 5,819 |
| grid-cell-polygon-disjoint | 183 | 243 | 2,318 |
| open-rectangle-open | 9,501 | 13,357 | 122,429 |
| rectangle-coordinates | 603 | 691 | 7,860 |
| horizontal-segment-rectangle | 2,623 | 3,974 | 32,700 |
| vertical-segment-rectangle | 2,611 | 3,964 | 32,543 |
| horizontal-path-rectangle | 65 | 89 | 802 |
| vertical-path-rectangle | 65 | 89 | 802 |
| rectangle-corner | 340 | 399 | 4,433 |
| rectangle-path-joined | 1,640 | 2,266 | 20,817 |
| rectangle-path-connected | 2,181 | 3,453 | 26,623 |
| rectangle-connected | 66 | 81 | 817 |
| path-connected-subset-component | 2,990 | 4,510 | 36,921 |
| grid-cell-polygon-complement | 2,366 | 3,714 | 29,151 |
| grid-cell-polygon-component | 216 | 275 | 2,736 |
| rectangle-nonempty | 2,432 | 3,504 | 30,162 |
| grid-cell-nonempty | 408 | 470 | 5,197 |
| closure-contains | 4,037 | 5,480 | 50,136 |
| closure-monotone | 3,708 | 4,939 | 46,243 |
| closure-component | 3,843 | 5,091 | 48,378 |
| interval-interior-approximation | 5,235 | 6,778 | 67,204 |
| rectangle-closure-point | 4,139 | 5,385 | 52,640 |
| rectangle-closed-closure | 2,223 | 3,461 | 27,315 |
| grid-cell-closed-closure | 748 | 904 | 9,697 |
| grid-cell-boundary-component | 1,528 | 2,281 | 18,625 |
| grid-cells-common-boundary-component | 498 | 748 | 6,416 |
| edge-interior-membership | 1,357 | 2,360 | 16,258 |
| grid-edge-interior-vertex | 333 | 458 | 4,179 |
| grid-edge-interior-disjoint | 2,688 | 4,066 | 33,332 |
| disjoint-complement-subset | 2,504 | 3,948 | 30,497 |
| grid-polygon-omitted-edge | 5,664 | 7,749 | 71,644 |
| omitted-edge-polygon-complement | 2,845 | 4,171 | 35,087 |
| grid-cells-unused-edge-component | 1,465 | 2,194 | 17,872 |
| horizontal-edge-interior-point | 4,608 | 7,345 | 58,939 |
| vertical-edge-interior-point | 3,596 | 5,669 | 46,211 |
| closed-rectangle-coordinates | 515 | 599 | 6,660 |
| horizontal-common-side-witness | 4,128 | 5,416 | 51,373 |
| vertical-common-side-witness | 2,729 | 3,687 | 34,060 |
| horizontal-grid-cell-crossing | 3,158 | 4,356 | 39,913 |
| vertical-grid-cell-crossing | 3,131 | 4,329 | 39,544 |
| path-component-common-point | 1,659 | 2,721 | 20,267 |
| path-component-common-subset | 1,850 | 2,625 | 22,429 |
| finite-sequence-constant | 4,388 | 6,505 | 56,216 |
| finite-path-component-chain | 4,157 | 5,927 | 52,780 |
| path-component-members-joined | 1,693 | 2,768 | 20,749 |
| grid-cell-point-member | 1,527 | 2,249 | 18,544 |
| horizontal-cell-points-joined | 3,363 | 4,946 | 41,360 |
| vertical-cell-points-joined | 3,363 | 4,946 | 41,360 |
| adjacent-cell-points-joined | 8,300 | 11,606 | 106,564 |
| finite-cell-component-chain | 6,261 | 8,889 | 80,117 |
| right-halfplane-path-joined | 4,015 | 5,981 | 50,812 |
| right-halfplane-path-connected | 2,264 | 3,521 | 27,741 |
| left-halfplane-path-joined | 2,876 | 4,599 | 35,914 |
| left-halfplane-path-connected | 2,264 | 3,521 | 27,741 |
| upper-halfplane-path-joined | 2,879 | 4,601 | 35,962 |
| upper-halfplane-path-connected | 2,264 | 3,521 | 27,741 |
| lower-halfplane-path-joined | 2,870 | 4,596 | 35,844 |
| lower-halfplane-path-connected | 2,264 | 3,521 | 27,741 |
| rectangle-exterior-halfplanes | 7,076 | 9,693 | 91,437 |
| rectangle-exterior-connected | 7,038 | 9,977 | 88,921 |
| rectangle-exterior-nonempty | 3,593 | 5,180 | 44,189 |
| plane-complement-antitone | 2,629 | 3,928 | 32,247 |
| rectangle-exterior-component | 2,155 | 3,027 | 26,453 |
| rectangle-other-components-inside | 2,926 | 4,629 | 36,181 |
| closed-rectangle-bounded | 4,667 | 6,528 | 59,373 |
| rectangle-exterior-unbounded | 5,393 | 7,329 | 66,936 |
| rectangle-unbounded-component | 2,520 | 3,642 | 32,149 |
| origin-ball-closed-square | 2,180 | 3,013 | 27,365 |
| bounded-square-enclosure | 3,517 | 4,625 | 43,617 |
| bounded-unbounded-component | 2,134 | 2,843 | 26,414 |
| compact-unbounded-component | 99 | 136 | 1,265 |
| grid-polygon-unbounded-component | 92 | 139 | 1,274 |
| grid-cell-boundary-joined | 2,007 | 3,168 | 24,301 |
| grid-closed-cell-component | 2,202 | 3,372 | 26,866 |
| grid-cells-common-boundary-equal | 543 | 808 | 6,935 |
| finite-predicate-chain | 4,890 | 7,398 | 62,532 |
| finite-predicate-crossing | 2,244 | 3,471 | 28,199 |
| finite-real-crossing | 5,550 | 8,524 | 70,453 |
| coordinate-walk-crossing | 3,838 | 5,137 | 48,193 |
| finite-grid-bracket | 2,329 | 3,252 | 29,118 |
| finite-grid-cell-cover | 4,007 | 5,351 | 50,539 |
| finite-grid-component-cover | 2,697 | 3,657 | 33,605 |
| grid-cells-membership | 2,420 | 3,542 | 29,448 |
| grid-cells-finite | 27,146 | 38,458 | 350,173 |
| grid-cells-valid | 144 | 164 | 1,916 |
| grid-cell-record-geometry | 214 | 308 | 2,861 |
| grid-cell-record-validity | 607 | 953 | 8,285 |
| grid-cell-record-member | 3,563 | 5,694 | 44,508 |
| finite-grid-set-cover | 2,922 | 4,193 | 36,225 |
| finite-grid-set-component-cover | 2,782 | 3,651 | 34,654 |
| next-coordinate-union | 4,149 | 6,074 | 51,960 |
| next-coordinate-padding | 2,648 | 3,776 | 33,626 |
| grid-neighbor-padding | 861 | 1,127 | 11,311 |
| grid-vertex-padding | 2,362 | 3,690 | 28,902 |
| grid-edge-padding | 3,605 | 5,301 | 45,395 |
| grid-polygon-padding | 6,518 | 8,932 | 81,636 |
| padded-grid-finite | 3,263 | 5,890 | 40,396 |
| padded-grid-frame | 4,482 | 6,572 | 55,702 |
| origin-ball-open-square | 2,037 | 2,846 | 25,521 |
| bounded-open-square-enclosure | 2,994 | 4,013 | 36,868 |
| grid-polygon-enclosure | 95 | 149 | 1,245 |
| rectangle-open-in-closed | 1,605 | 2,376 | 19,648 |
| next-coordinate-restrict | 2,281 | 3,365 | 28,450 |
| grid-neighbor-restrict | 819 | 1,182 | 10,766 |
| grid-edge-restrict | 1,546 | 2,104 | 20,358 |
| coordinate-grid-contained | 3,118 | 4,641 | 39,180 |
| grid-walk-vertices | 4,780 | 6,758 | 60,221 |
| grid-polygon-vertex-image | 3,406 | 5,199 | 43,213 |
| grid-polygon-coordinate-contained | 99 | 133 | 1,271 |
| grid-polygon-finite-grid | 6,191 | 8,902 | 78,859 |
| grid-polygon-framed | 6,604 | 8,542 | 83,366 |
| closed-rectangle-open-square-enclosure | 73 | 89 | 937 |
| plane-subset-complement-cover | 3,979 | 5,754 | 48,772 |
| bounded-nested-squares | 2,889 | 3,827 | 36,345 |
| grid-polygon-frame | 680 | 929 | 8,902 |
| component-enclosure-cover | 4,007 | 5,892 | 49,902 |
| framed-grid-component-cover | 6,725 | 8,921 | 85,032 |
| grid-polygon-component-cover | 6,306 | 8,437 | 80,633 |
| ray-crossing-symmetric | 667 | 1,048 | 8,780 |
| polygon-crossings-finite | 2,135 | 3,354 | 25,968 |
| polygon-parity-rounded | 10 | 26 | 131 |
| **Incremental total** | **1,921,817** | **2,789,031** | **24,334,614** |

Separate algebra/real-analysis/finite-set preparation: 1,002,928 exported / 1,605,829 generated steps. This is
shared pre-existing mathematics, not the cost of proving the topology facts.
The test prepares supremum validity/upper-bound/leastness separately immediately
before interval-supremum, and rational density before real-right-neighbor.
It independently checks those preparation certificates. The
JSON report at `build/jordan/proofs/costs.json` lists preparation individually and
also records fresh-from-axioms costs. Per-challenge profiles are beside it.

Reusable new recipes include coordinate distance, absolute-value negation,
nonnegativity and triangle bounds, maximum bounds, strict translation, mixed
weak/strict transitivity, and ball membership. In particular, zero distance first
prepares absolute-value nonnegativity and its existing real-order/context
prerequisites. These are reused by the later proofs. Ball openness uses the radius
`r - d(x,z)` and needs no division or square root.

The real polynomial prover now requests arithmetic laws lazily. Previously even
an additive identity prepared multiplication associativity and distributivity;
for distance symmetry this reduced generated work from 124,513 to 7,585 steps,
with the same 5,641 exported steps. Six existing complex polynomial challenges
(including distributivity, multiplication associativity and multiplicative inverse)
also passed fresh independent replay after this change.

Open-set proofs share radius-witness introduction and enlargement. Intersections
use the minimum of the two positive radii; arbitrary unions choose a member set
containing the point and reuse its open neighborhood. Constant curves use
`functionGraph(reals, b. toCpx(X))`, the existing graph evaluation law, and zero
self-distance, with delta equal to one. Its cost includes newly needed graph,
complex-set membership, and continuity context lemmas, not just the final
zero-distance argument.

Relative-openness proofs keep a single ambient-open witness and reuse the set
lattice laws. Singleton connectedness uses the fact that every nonempty subset
of a singleton contains its sole element, contradicting disjointness of two
nonempty separation halves. These proofs do not use metric arguments.

Relative openness also restricts to smaller ambient subsets, is transitive,
and is closed under binary unions. These proofs use shared set-lattice equations;
right distributivity has been added to `prover/sets/algebra` for later separation
arguments.

The connected-union proof restricts a proposed separation to each connected
set. The common point rules out opposite sides; if both sets occupy the same
side, distributivity shows that the other side is empty. Separation restriction
is a saved four-parameter recipe, and disjointness of intersections is a shared
set-algebra lemma. No metric argument or new axiom is needed.

The nonexpansive-map theorem packages the epsilon–delta argument with
`delta = epsilon`. The real-axis curve `functionGraph(reals, b. toReal(b))`
satisfies its hypothesis using the exact distance/absolute-difference equation.
Its final continuity proof applies the general theorem in 66 exported steps.
The graph-domain/range proof and the nonexpansive bound are counted separately.

Closed intervals use totalized endpoints and contain only real points. The
nonempty-subset supremum lemma uses the existing upper-bound and leastness
interfaces, without inspecting Dedekind cuts. Its 3,961-step incremental proof
is measured after separately saving the real-analysis prerequisites.
Interval connectedness now follows by restricting a separation to two endpoints
and applying the supremum argument to one half. Its main endpoint lemma is saved
and reused for both possible endpoint orders.

The real axis and the complex plane are now proved connected, as described below.
Compactness and finite-path tools remain to be developed before Jordan.

For the interval separation argument, relative openness now supplies a positive
radius with `ball(point,radius) intersect ambient` contained in the open subset.
The real-axis ball equation and strict absolute-value bounds connect this to
ordered real inequalities. Maximum input normalization is now a saved recipe;
it works for the raw kernel projections as well as compound arguments.

The one-sided proximity lemmas use cached ring cancellations and strict-order
translation. The nearby-point lemma applies density below the minimum of the
right endpoint and center plus radius. The density witness's rational predicate
stays folded: unfolding a predicate that was then discarded had inflated this
proof to 25,010 exported steps. Preserving it reduced the combined proof to 8,530;
the table separates density preparation from the remaining topology argument.

Relative openness now has a local ball characterization, including both subset
conditions needed when the ambient set is arbitrary. The converse constructs the
union of all ambient open neighborhoods whose intersections with the ambient set
stay inside the subset. This family is a subset of the power set of complexes;
it needs no new choice axiom or additional universe.

`curvePreimage(f,A)` selects real inputs whose graph value lies in `A`. Continuity
pulls ambient open sets back to relatively open real sets. The proof applies the
local characterization directly to the epsilon–delta bound, using the existing
real-axis distance theorem and map typing for the output. These are the reusable
interfaces used by the continuous-image connectedness proof.

Continuous images of connected real subsets are connected. The proof shares one
relative-open pullback recipe between the two separation halves, then proves the
pullbacks are disjoint, cover the domain, and reflect emptiness back to the image.
`curveImageOn(f,S)` names the image of an arbitrary domain subset. Closed-interval
images and the existing unit-interval `curveImage` follow as corollaries.

The general interval-subset-of-reals lemma is now saved once. Without that shared
lemma, the interval-image corollary spent 1,843 exported steps mostly re-establishing
the subset fact through selection; its cost is now shown above.

The pairwise connected-subset criterion reduces connectedness to finding one
connected subset containing any two given points. Closed intervals prove this
for the real axis. Horizontal and vertical coordinate curves are nonexpansive,
hence continuous; their full images are connected. A horizontal line through one
plane point and a vertical line through another intersect at the mixed coordinate
pair. Their connected union proves the criterion for the plane.

Coordinate-line membership is cached as two general lemmas. This reduced the
incremental plane proof from 13,153 to 11,828 exported steps. Fresh-state tests also
ensure the required real-order lemmas are prepared before metric folding scopes.

Compactness uses set-sized families of ambient open sets. `openCoverC(S,F)` says
that their union covers S; `finiteSubcoverC(S,F)` requires a finite subfamily of F
whose union still covers S. `compactC` quantifies over these families and includes
membership in the plane. Empty and singleton compactness and restriction of a
finite subcover to a smaller subset are proved. Interval compactness is now proved
too; continuous compact images remain a defined challenge without a proof.

Finite-set preparation is separate: `finite-empty` adds 63,559 exported steps and
`finite-singleton` another 112,468 in the measured order. Their cardinal/recursion
dependencies are library preparation, not work attributed to singleton compactness.
The latter uses a singleton family containing one covering open set and costs
3,882 exported steps after preparation.

Finite unions are now proved in the cardinal library, using the disjoint union
`A union (B minus A)`. Its reusable set-algebra helpers prove disjointness of
those pieces and equality with `A union B`. After finite-subset and finite-disjoint-
union preparation, the new finite-union theorem costs 4,948 exported steps.
Preparing those two dependencies in this sequence costs 141,436 and 10,752 steps;
these remain in the separate library-preparation total.

The topology proof combines two finite subfamilies and uses union inclusion and
bigunion monotonicity to show that their union covers the union of the domains.
Compact binary union then restricts a given open cover to each compact subset and
applies that shared combination theorem. Both are checked from bare axioms as
well as saved theories.

A single member of a cover supplies a finite subcover of itself; adjoining it to
an existing finite subcover reuses the binary-union theorem in 283 exported steps.
The degenerate interval `[x,x]` is now proved equal to `{toReal(x)}`.

`real-sup-approximation` belongs to the real library: if `realSupDefined(S)` and
`t < realSup(S)`, then some `x in S` satisfies `t < x`. It uses only supremum upper-
bound and leastness laws, with no cut unfolding. Its 1,946 exported steps are in
the separate analysis-preparation total; fresh proof and four-step saved-theorem
reuse are checked too. Interval compactness now uses this interface.

Closed intervals are compact. The proof selects the endpoints whose initial
subintervals admit finite subcovers, takes their supremum, and extends a nearby
finite cover using one covering neighborhood at that supremum. The same saved
seven-parameter extension lemma handles both reaching the supremum and ruling
out an extension past it. Empty intervals use the previously proved empty case.
The proof uses only real order, supremum, proximity and set-cover interfaces;
there is no cut-level argument or new axiom.

Fresh-state testing also exposed two equivalent representations of an empty-subset
fact in the general nonempty-set witness helper. That helper now inserts a checked
alignment equation before applying extensionality. The bare-axiom interval proof
is independently replayed in addition to incremental and saved-theorem tests.

The cardinal prerequisite `finite-image-section` now selects a finite set of
preimage witnesses for any finite subset of an image. It requires neither a
finite source nor an injective map. On the interval-compactness state it costs
7,967 exported steps (10,962 generated; 101,687 bytes), counted separately as
library preparation. The theorem will transfer finite subcovers through image
families without repeating choice bookkeeping. It is tested fresh, incrementally,
and by four-step saved-theorem reuse.


Compactness of continuous images is now proved. The proof uses a finite family
of relative-open pullbacks, then selects finite original covering sets. This is
supported by three reusable interfaces: finite indexed subcovers, canonical open
envelopes for relatively open sets, and the relative-cover formulation of
compactness. The final image proof adds 11,519 exported steps; the five new
topology results together add 29,911 steps beyond the cardinal preparation.

All 270 implemented topology challenges are checked from bare axioms and from a
saved theory, followed by four-step reuse checks. The 271 challenge definitions
also pass the definition-only, binder-scope, stream and universe-guard checks.
Jordan remains a declared challenge without a proof; substantial
additional topology and planar-separation development is still required.


Point separation is now proved: distinct complex points have disjoint open
neighborhoods. The radii r and d-r are selected between zero and the positive
center distance, so the proof needs no division. The new metric and neighborhood
lemmas add 16,577 exported steps in total; the Hausdorff theorem itself adds 4,146
after the two metric prerequisites.

`pointSeparatedC(p,A)` records an open neighborhood of p avoiding A. Its empty,
subset and binary-union rules are available for the finite-family induction.
`closedC` is defined and `compact-closed` is now proved, using the finite-family
separation argument below.


Finite-family separation and compact closedness are now checked. The finite
induction has since moved into the general cardinal `finite-union-closure`
theorem. After that preparation, separation takes 3,559 exported steps, rather
than the previous 11,227-step specialized induction. Applying compactness to the
family of open sets avoidable near an external point costs 6,220 steps. Turning
that neighborhood into a ball inside the complement proves compact closedness
in another 5,580 steps.

`boundedC(A)` means containment in a positive-radius ball about zero. The empty,
subset, binary-union, metric-ball and finite-union rules are proved. Compact
boundedness uses the open cover by bounded sets, then bounds the finite subcover's
union. Its final cover argument takes 4,797 exported steps. Finite union closure
is shared with neighborhood separation and counted as cardinal preparation.


The shared finite-union preparation costs 12,417 exported steps in the full test
sequence, including the bigunion insertion law. It is checked both from the
finitary axioms and as a loaded theorem. All 168 topology proofs and 169 definitions
pass the regression checks. Compact plane sets are now proved both closed and
bounded. Uniform continuity is proved below; the planar-separation development remains.

## Uniform continuity

`uniformRC(f,S)` expresses uniform continuity on a real subset, using one paired
quantifier for the two input points. `uniform-nonexpansive` proves it for all
nonexpansive graphs. `positive-radius-split` supplies positive r with
r+r <= epsilon, and `finite-positive-lower-bound` supplies one positive lower
bound for a finite set of positive radii, including the empty set.

`continuous-local-oscillation` supplies a doubled ball on which all output
pairs are close. `compact-uniform` then uses an indexed finite subcover and a
positive lower bound of its radii. The interval and unit-interval corollaries
reuse this result directly. The original Jordan challenge remains unproved.

## Positive metric separation

`compact-closed-separation` proves that disjoint compact and closed plane sets
have a positive common lower bound on their cross-distances. The
`compact-metric-separation` corollary applies compact closedness to the second
set. Neither statement needs nonemptiness.

The metric argument is isolated in `ball-complement-gap`. The new
`compact-ball-cover-radius` theorem supplies a finite ball cover with a common
positive radius bound; uniform continuity now reuses it as well. Its preparation
is a separate row in the cost table.

The shared ball-cover interface adds a one-time 7,987-step theorem. With it,
the uniform-continuity application costs 15,271 steps instead of the former
17,941-step specialized proof. The combined first use is therefore 5,317 steps
larger; this is preparation of a reusable interface, not a net reduction in
that single proof. The compact-versus-closed argument reuses it and adds 11,917
steps after its local gap lemmas. All 168 proofs pass fresh-state, saved-state,
four-step theorem reuse and independent replay tests; all 169 definitions pass
scope and metadata checks.

## Inverse continuity on compact restrictions

`compact-curve-inverse` proves inverse continuity when a continuous curve is
injective on a compact real subset. The `inverseContinuousRC` definition uses
relative-open images, the inverse-continuity criterion on an injective
restriction. It includes the graph typing, domain typing and injectivity
conditions; it does not extend the inverse beyond the image.

The proof uses `compact-relative-complement`, continuous-image compactness and
compact closedness. Its ambient open witness is the complement of the image
of the omitted part of the domain. `compact-remove-open` owns the finite-cover
argument, and the relative version uses the shared set identity
A minus (B intersect A) = A minus B.

The three additions cost 25,805 exported steps in the incremental sequence.
The inverse-continuity theorem itself costs 11,075 steps after its reusable
compact-subset prerequisites. All 168 implemented challenges are checked from
bare axioms and saved states, including four-step reuse and independent replay.
The 169 challenge definitions also pass the binder-scope and metadata checks.

## Clamping and reversal parameters

`clampCurve` is the graph of `unitClamp(x) = min(1,max(0,x))` on reals;
`reverseParameter` is the graph of `unitReverse(x) = 1-x`. Both graphs are
nonexpansive and continuous. Clamping lands in the unit interval and fixes its
points. Reversing twice returns toReal(x).

`maximum-nonexpansive` is an ordered-group proof without case splits;
`minimum-nonexpansive` follows by negation duality. The shared binder theorem
`real-graph-nonexpansive` then packages graph typing and the metric conversion
once for any real-valued nonexpansive body. The concrete maps only supply their
value typing and scalar estimate. Composition with a continuous curve is
now proved below; concatenation of paths remains a future step.

The two graph proofs initially cost 27,070 exported steps together. Before
the separate graph-typing/evaluation interfaces below, sharing the general
graph theorem reduced this to 19,921 (14,344 preparation plus
2,813 and 2,764 for the applications), saving 7,149 steps. The complete parameter
milestone, including scalar laws, range/fixed-point properties and continuity,
adds 25,779 exported steps. All 168 proofs and 169 challenge definitions pass
fresh-state, saved-state, independent-replay and scope checks.


## Reparametrizing curves

`reparamCurve(f,F)` is the graph of `t -> f(F(t))` on reals, with a binder
for F. `clampedCurve(f)` and `reversedCurve(f)` use unitClamp and unitReverse.
Both preserve continuousRC(f).

The shared `continuous-reparam-nonexpansive` theorem assumes continuity of f,
real-valuedness of F on reals, and nonexpansiveness of F. Continuity at F(t)
supplies a delta that also works at t for the composition. Graph typing is
proved once in this theorem; neither function is expanded into its construction.

The general theorem originally cost 17,361 exported steps after the preceding
library. Extracting graph evaluation reduced it to 15,940 steps; with the
shared reparametrization-typing theorem below, the continuity portion now
costs 6,806 steps. The preparation is accounted for separately.
The two specializations initially cost 2,569 and 2,607 steps. Publishing the
scalar hypotheses already established for the parameter graphs reduces each
to 176 steps, saving 4,824 exported steps across these applications. The graph
proof exports stay unchanged; publishing their hypotheses adds 64 generated
steps each. These named lemmas survive saved-state loading.

The full regression checks 168 proofs and 169 challenge definitions, including
bare-axiom generation, saved-state generation, four-step saved theorem reuse,
and independent certificate replay. Jordan itself remains unproved. Next are
affine parameter maps and path gluing/concatenation.

## Path parameter values and images

The new `reparam-value` theorem evaluates a reparametrized graph at a real
input. Unlike the continuity theorem, it needs no hypothesis on the original
curve or the parameter body. `clamped-value` specializes this to show that
clamping leaves every value on [0,1] unchanged; `reversed-value` evaluates the
original curve at 1-t. `reverse-range` proves that 1-t remains in [0,1], and
`reversed-endpoints` swaps the two endpoint values.

Both `clamped-image` and `reversed-image` preserve curveImage, the image of the
unit interval. These identities also need no continuity assumption. The proof
uses the same two-inclusion argument for both constructions: clamping keeps
the image witness, while reversal changes it to 1-t and uses involution for
the reverse inclusion.

The earlier continuity proof now reuses `reparam-value` at both input points.
The table accounts for the evaluation theorem separately, before its first
use in continuity. This is reusable graph algebra; it does not prove affine
rescaling, path concatenation or the Jordan theorem.

The seven value/range/image theorems add 15,260 exported steps. Reusing graph
evaluation saves 1,421 steps in the earlier continuity theorem, so the net
library increase is 13,839 exported steps. The complete regression passes all
168 proofs and 169 definitions, including fresh and saved-state generation,
four-step saved theorem reuse, and independent replay.

## Lipschitz continuity

`lipschitzRC(f,K)` says that f is a real-to-complex map, K is a positive real,
and `distance(f(u),f(v)) <= K * abs(u-v)` for real u,v. The bound need not be
optimal, so constant maps can use a positive bound as well.

`positive-radius-scale` chooses the positive radius epsilon*inv(K), and
`continuous-lipschitz` uses it to prove continuity. The ordered multiplication
and positive reciprocal cancellation interfaces are in the real library,
not duplicated in topology. The measured preparation includes the pre-existing
multiplication and reciprocal theorems separately; the topology rows include
only the additional shared order interfaces, radius selection and continuity.

This establishes the general tool for affine rescaling. The affine scalar
bounds and graph specializations remain to be implemented, followed by path
gluing and concatenation. Jordan remains unproved.

The new radius theorem costs 5,154 exported steps, including preparation of the
shared ordered-product interfaces. The continuity theorem adds 4,671. Existing
real multiplication/reciprocal preparation adds 116,216 exported steps to the
separately reported algebra preparation in this test order. All 168 proofs and
169 definitions pass fresh-state, saved-state, four-step reuse and independent
replay checks.

## Affine parameter maps

`affineParameter(a,b)` is the graph on reals of a*t+b. The slope and intercept
use totalized real arithmetic. `affine-value` gives its value at a real input,
`affine-lipschitz` supplies the positive bound abs(a)+1, and `affine-continuous`
applies the general continuity theorem. Zero slopes are included.

`absolute-product-upper` uses one nonnegative-multiplier lemma in both sign
cases. Affine differences use a shared polynomial identity after normalizing
its four atoms. These arguments stay within the ordered-field interface.

Graph typing and evaluation are now separate named theorems, `real-graph-map`
and `real-graph-value`. The nonexpansive graph theorem uses both; reparametrization
and affine evaluation reuse the evaluation theorem. This moves work into shared
preparation instead of repeatedly proving graph facts for each map. The table
records all those preparation rows as well as the concrete applications.

Next is composition with these affine parameter maps, extending the existing
nonexpansive composition interface, then path gluing and concatenation.

In the full incremental sequence, the absolute-product estimate costs 1,501
exported steps; affine evaluation costs 294, its Lipschitz bound 6,048, and
continuity 224. The existing real distributivity theorem is prepared separately
at 25,248 steps. The new graph-typing/evaluation theorems cost 9,170 and 6,016;
they reduce the nonexpansive graph proof to 4,392 steps and reparametrization
evaluation to 251. Including all these preparation costs and savings, topology
grows by 7,351 exported steps. All 168 proofs and 169 definitions pass the full
fresh/saved-state/reuse/independent-checking regression.

## General continuous composition

`continuousRR(g)` is continuity with real-valued outputs on real inputs.
`composeCurve(f,g)` evaluates f at g(t). The `continuous-compose` theorem
requires continuousRC(f) and continuousRR(g). Its two-radius proof applies
outer continuity first and parameter continuity second, converting the latter's
plane-distance bound to real absolute difference.

`reparam-map` is a shared graph-typing theorem. It needs only mapRC(f) and a
real-valued parameter body, and is used by both the old nonexpansive and new
general composition proofs. `compose-value` independently proves evaluation
at a real parameter without continuity hypotheses.

`affine-real-continuous` establishes continuousRR for affineParameter, and
`continuous-affine-reparam` specializes general composition to it. Slope and
intercept are normalized by real arithmetic, so neither needs a separate
real-typing assumption. Next are path pasting and concatenation; Jordan remains
unproved.

Shared reparametrization typing costs 10,969 exported steps. The old
nonexpansive composition proof now costs 6,806, general composition 8,280,
composition evaluation 239, real-valued affine continuity 2,658, and the affine
composition specialization 420. Including preparation and the reduction in
the old proof, this milestone adds 13,432 exported steps. All 168 proofs and
169 definitions pass fresh/saved-state generation, four-step saved theorem
reuse, and independent replay.


## Pasting two curves

`glueCurve((f,g),c)` selects f(t) for t <= toReal(c), and g(t) otherwise,
with domain the real numbers. The value theorem assumes only that t is real;
`glue-map` separately proves mapRC for the result from mapRC of both inputs.
`continuous-glue-cut` proves continuity at toReal(c) when both inputs are
continuous there and their values there agree. It needs neither global
continuity nor graph typing. The proof uses the minimum of their two continuity
radii and the fact that an ite value equals one of its branches.

These three proofs add 22,102 exported steps in the regression order, with no
extra algebra preparation. All 168 proofs and 169 definitions pass fresh-state,
saved-state, four-step reuse and independent checking. Full pasting and concatenation are now proved as described below.


`continuous-glue` now completes pasting using local branch stability away from
the cut and the stored joining-point theorem at the cut. It costs 15,586 exported
steps beyond the previous helpers. The side arguments share strict translation,
difference-cancellation and sign-reversal recipes.

`concatCurve(f,g)` traverses f with parameter 2*t and g with parameter 2*t-1,
pasting at 1/2. `continuous-concat` assumes continuity of both curves and
f(1)=g(0). It costs 2,305 exported steps after the existing affine and pasting
interfaces. Explicit boundaries for affine, composed and pasted graphs reduce
an initial 127,261-step proof to this size, avoiding deep unfolding during
expression matching. The two new results add 17,891 exported steps, with no
additional algebra preparation in regression order. All 168 proofs and 135
definitions pass fresh/saved-state generation, four-step theorem reuse and
independent checking. Next are endpoint/image laws and paths inside a set.


## Concatenation evaluation

The shared `unit-midpoint` theorem proves that 1/2 is real, lies strictly between
0 and 1, and doubles to 1. Preparation costs 973 exported steps. The continuity
proof now reuses it and costs 2,217 exported / 3,065 generated steps.

`concat-value` gives `concatCurve(f,g)(t) = ite(t <= 1/2, f(2*t), g(2*t-1))`
for real t, without continuity or endpoint hypotheses (2,168 exported steps).
`concat-endpoints` unconditionally proves that the start is f(0) and the end
g(1), using 1,317 exported steps. Including shared preparation and the change
to continuity, this milestone adds 4,370 exported steps. All 168 proofs and
169 definitions pass the full fresh-state, saved-state, four-step reuse and
independent-checking regression.

The image-union theorem is next. Unlike the endpoint laws, it needs f(1)=g(0),
since the left branch owns the joining parameter and supplies the right start.


## Concatenation images

`concat-image` proves that curveImage(concatCurve(f,g)) is the union of
curveImage(f) and curveImage(g), assuming only f(1)=g(0). Continuity is not
required. The proof costs 10,143 exported steps after 6,887 steps preparing
scalar interval transport: ranges of the two branches and preimages in each
half. The right zero endpoint is handled at parameter 1/2 using the matching
endpoint equation. The image argument uses named evaluation and image-witness
interfaces; it does not unfold the composed or pasted graphs.

These four results add 17,030 exported steps with no extra algebra preparation
in regression order. All 168 proofs and 169 definitions pass fresh-state,
saved-state, four-step reuse and independent checking. Next are paths inside a
set and their reversal/concatenation laws, followed by path components.


## Paths inside a set

`pathInC(f,S)` means that f is continuous and its unit-interval image lies in S.
`pathJoinedC(pair(a,b),S)` asserts existence of such a graph with endpoints a,b.
The library proves enlargement of the containing set, reversal, concatenation,
and connectedness of a path image. Path joining is symmetric and transitive;
a complex point in S is joined to itself by the constant curve. Thus these
laws give an equivalence relation on any plane subset.

These nine results add 13,283 exported steps with no extra algebra preparation.
The graph-level path reversal and concatenation applications cost 416 and 778
steps, and image connectedness costs 66. All 168 proofs and 169 definitions
pass fresh-state, saved-state, four-step reuse and independent checking.

`curveImage` has moved from the Jordan challenge source into the reusable
plane-topology definitions, retaining its existing metadata identity and body.
Next are endpoint membership and path components, then local paths in open sets.


## Path components

`pathComponentC(a,S)` selects points of S joined to a by a path in S.
`pathConnectedC(S)` requires S to be a plane subset and each pair of its points
to be joined by a path. The library proves endpoint membership, persistence of
joining in larger sets, component containment, membership of the base point,
equality of components of joined points, and that path connectedness implies
connectedness. The latter uses the existing connected-by-subsets criterion with
the images of joining paths as witnesses.

These eight results add 15,843 exported steps, without extra algebra preparation
in regression order. All 168 proofs and 169 definitions pass fresh-state,
saved-state, four-step reuse and independent checking. Fresh-state testing found
that the witness proof for enlargement needed explicit context-constant
preparation; it now prepares its domains before folding path operations.

Path connectedness of the components themselves still needs a prefix-path
construction, to ensure that a joining path stays inside its component. This is
the next step before proving openness of components of open plane sets.


## Prefixes and connectedness of components

`prefixCurve(f,t)` uses the affine parameter t*s. For t in the unit interval,
its image stays in the original image; its endpoints are f(0) and f(t).
Continuity uses the stored affine-composition theorem (18 exported steps).
Thus each point of a path image is joined to the start by a path in the same
ambient set, and the whole image lies in the start's path component.

Path components of plane subsets are now proved path connected (4,993 exported
steps after the prefix helpers), hence connected (42 steps). No base-point
membership assumption is needed. This milestone adds 16,016 exported steps,
with no extra algebra preparation in regression order. All 168 proofs and 169
definitions pass fresh-state, saved-state, four-step reuse and independent
checking. Next are local paths in metric balls and openness of path components
of open plane sets; Jordan remains unproved.


## Affine segment parameters

`segmentParameter(a,b)` reuses `affineParameter(b-a,a)`. Its graph is continuous,
has normalized endpoints `toReal(a)` and `toReal(b)`, and stays between
`min(a,b)` and `max(a,b)` on the unit interval. No endpoint typing assumptions
or endpoint-order case splits are required. These lemmas prepare coordinate
paths inside metric balls; they do not yet prove local path connectedness.

The range proof uses reusable convex-weight and complementary-weight identities.
The polynomial normalizer now simplifies multiplication by one through checked
real arithmetic, rather than treating that unit as an independent factor.

All 172 implemented proofs and 173 challenge definitions pass fresh-state,
saved-state, four-step reuse, and independent replay checks. The four segment
results add 6,890 exported steps; algebra preparation is unchanged.


## Horizontal and vertical segments

`horizontalSegment((a,b),h)` traverses from `cpxPair(a,h)` to `cpxPair(b,h)`;
`verticalSegment` interchanges the coordinate roles. Both are compositions of
the existing coordinate curves with `segmentParameter`. Evaluation, continuity,
and endpoint theorems use these interfaces without unfolding real or complex
representations. Complex pair normalization is a shared library recipe.

The named `real-continuous-value` theorem extracts real-valuedness once on an
arbitrary graph. With this preparation, horizontal and vertical segment
evaluation need 282 and 270 exported steps instead of 2,121 and 2,076.
The nine new results add 5,073 exported steps, with no extra algebra preparation.
All 181 implemented proofs and 182 definitions pass the fresh-state, saved-state,
four-step reuse, and independent checker tests. Containment in balls is the
next step; local path connectedness and Jordan separation remain unproved.


## Coordinate paths inside balls

The coordinate characterization of a sup-metric ball is now a stored kernel
equality. Together with a reusable interval-distance bound, it proves that
horizontal and vertical segments stay in the ball whenever their endpoints do.
Continuity then packages each as `pathInC` in 66 exported steps. These statements
need neither separate typing premises nor an explicit positive-radius premise.

The strict-maximum proof is shared with the existing absolute-value bound,
reducing that earlier result from 1,478 to 1,384 exported steps. In regression
order, the new maximum challenge reuses the prepared recipe. The net increase
for this milestone is 7,596 exported steps, with no new algebra
prerequisites (preparation exports changed by two steps through reuse order). All 189 proofs and 190 definitions pass fresh-state, saved-state,
four-step reuse, and independent checking. Ball path connectedness and the
Jordan theorem remain to be proved.


## Balls are path connected; components of open sets are open

Two ball points can be joined via their mixed-coordinate corner. The coordinate
bounds put the corner in the ball, the previous segment theorems supply the two
paths, and the stored joining-transitivity theorem combines them. A shared
concrete-path witness recipe packages each path without repeated existential
bookkeeping. This proves ball path connectedness and hence connectedness, with
no typing or positive-radius premise.

Every point of a path component in an open ambient set has an ambient ball
contained in the set. Ball joining and transitivity place that whole ball in the
component, proving the component open. The component root may be arbitrary;
empty components cause no additional case split.

The six new results add 10,743 exported steps after the previous preparation.
All 195 proofs and 196 definitions pass fresh-state, saved-state, four-step reuse,
and independent checking. Jordan remains unproved. Next is identifying path
components with maximal connected subsets of open sets.


## Connected open sets and maximal components

If a point lies outside a component, its own component stays in the relative
complement. Those open components give neighborhoods proving that complement
open. A connected subset T of an open S containing p lies in p's component:
restrict the component/complement partition to T, rule out the component half
being empty using p, and simplify the empty complementary half by set equations.
Together with the previous component-connectedness theorem, this establishes
maximality among connected subsets of the open ambient set.

Taking T=S and quantifying the paired endpoints proves that open connected sets
are path connected, including the empty set. The four results add 19,134 exported
steps. A shared difference-subset inclusion saves 22 steps across this batch and
is available to later set proofs. All 199 proofs and 200 definitions pass
fresh-state, saved-state, four-step reuse, and independent checking.

Jordan remains unproved. Explicit finite polygonal paths and the rectilinear
polygon separation development are the next major prerequisites.


## Reduction to two complementary path components

`twoPathComponentsC(S,(p,q))` asserts that p,q lie in S and are not joined in S,
and every point of S is joined to one of them. For open S, the corresponding
component sets satisfy the original `twoComponentsC` predicate. Their
nonemptiness, openness, connectedness, disjointness and coverage are all proved.

A continuous curve's [0,1] image is compact, hence its plane complement is open.
The conditional `jordan-from-path-components` combines these facts: a simple
closed curve whose complement has such two representatives satisfies the
exported two-piece conclusion. **Existence of those representatives remains
unproved; this is not a proof of Jordan.**

The five results add 12,870 exported steps. All 204 implemented proofs and 205
definitions pass fresh-state, saved-state, four-step reuse, and independent
checking. The regression also confirms that `jordan-curve` remains unavailable.
The next development is explicit finite rectilinear walks and polygons.


## Rectilinear edges and finite-walk representation

`definitions/rectilinear.c` defines axis-aligned edges and finite walks. A walk
stores its edge count and a vertex graph on the successor of that count. Its
trace includes the start vertex, including for a zero-edge walk, and the traces
of the consecutive edges. These definitions require a universe, as does the
existing plane topology.

`prover/jordan/rectilinear.inc` proves that the selected axis curve is continuous,
its trace is connected and compact, and, when the endpoints are aligned, it
runs between their `toCpx` normalizations. It also proves endpoint membership
and supplies the curve as a witness for path joining in its own trace. The
coordinate segment proofs and the general continuous-image lemmas are reused.
Zero-edge walk validity and its singleton trace are also proved. Single-edge
walks and finite composition are next; they are not assumed by the edge proofs.

The six edge results add **6,661 exported steps**, 9,624 generated steps and
83,209 certificate bytes beyond the previously prepared topology. The complete
regression checks all 212 implemented challenges from bare axioms, incrementally
from saved theory, and by four-step saved-theorem reuse. All 213 definitions
pass the definition-only checks. No kernel or axiom changes are required.


## Zero-edge walks and persistent graph laws

`zero-walk-valid` proves that the singleton-domain constant graph satisfies the
walk predicate: its domain is the successor of zero, its range consists of a
complex value, and its edge condition is vacuous. `zero-walk-trace` proves
`walkTraceC(zeroWalkC(X)) = singleton(toCpx(X))`.

The generic `functionGraph` functionality, domain, range and evaluation recipes
are now retained in saved theory. They are suitable library interfaces for
subsequent finite walks, rather than temporary facts to rebuild for each graph.
The set library also has the direct equality `iunion(0,F) = 0`, avoiding an
unnecessary conversion through `bigunion(image(0,F))`.

With these graph laws already prepared, zero-walk trace costs 3,651 exported /
5,373 generated steps (45,446 bytes), and validity costs 3,275 / 4,648 steps
(41,317 bytes). The persistent graph laws save 51,023 exported steps across
earlier topology rows. The topology total is therefore **724,165 exported
steps**, including the two new results, down from 768,262. Algebra preparation
also saves 9,672 exported steps. All 212 proofs pass incremental, fresh-axiom,
independent-checker and saved-theorem reuse tests; all 213 definitions pass.


## Walk endpoints and the first joining law

The finite-walk interface now exposes four further theorems:

- Both endpoints of `zeroWalkC(X)` equal `toCpx(X)`.
- The start belongs to the trace of every walk encoding, even without validity.
- `walkInC(W,S)` implies that its start belongs to S.
- If `toCpx(X)` belongs to S, it is rectilinearly joined to itself in S.

The last theorem uses the zero walk as a witness, reusing its validity, trace
and endpoint laws. `walkInC` and `rectilinearJoinedC` are now exercised under
binders; the function-graph body is registered as a binding argument during
folded context transport. Next build a single-edge walk and composition.

The four interface proofs add 10,340 exported / 15,509 generated
steps and 128,363 certificate bytes. The complete regression now covers
216 implemented proofs (fresh axioms, incremental theory, independent checking
and four-step reuse) and 217 challenge definitions. Jordan remains unproved.


## Single-edge walk

`edgeWalkC(X,Y)` has edge count one and a vertex graph on succ(1). Its two
values are toCpx(X) and toCpx(Y). `edge-walk-endpoints` gives those endpoints
unconditionally; `edge-walk-valid` proves it is rectilinear when X and Y are
axis aligned. Functionality, domain, range and evaluation use the persistent
graph lemmas. The sole edge condition reduces the index in one to zero.

The complex library now exposes its existing projection normalization lemma:
realPart(toCpx(X)) = realPart(X), and likewise for imagPart. This is distinct
from the existing lemma normalizing a coordinate *value* with toReal. No new
arithmetic proof is needed for the walk's alignment transport.

The two single-edge laws add 10,048 exported / 14,924 generated
steps and 126,293 bytes. All 218 implemented proofs pass the full
regression from fresh axioms, incremental saved theory, independent checking
and four-step reuse; all 219 definitions pass. The topology total is
744,553 exported steps. Jordan remains unproved.


## Edge traces and ambient-set enlargement

`edge-walk-trace` identifies the trace of the finite two-vertex walk with the
existing axis-curve trace. Its start singleton is absorbed using endpoint
membership. The singleton indexed union is handled by the reusable exact set
lemma `iunion(singleton(a),F) = let(a,F)`, without expanding through image and
bigunion. `rectilinear-joined-edge` then uses the stored walk validity, endpoints
and trace identity as a finite-walk witness.

`walk-subset` and `rectilinear-joined-subset` let a walk or joining witness be
reused in a larger ambient set. The next construction is vertex append, using
the graph-extension and natural-successor interfaces; full concatenation and
polygonal reachability remain to be proved.

These four results add 11,491 exported / 16,254 generated
steps and 142,826 bytes. Earlier proof costs are unchanged. All 222
implemented proofs pass fresh-axiom, incremental, independent-checker and
four-step reuse checks; all 223 definitions pass. The topology total is
756,044 exported steps. Jordan remains unproved.


## Appending a vertex: graph interface

`appendWalkC(W,p)` increments the edge count and inserts the normalized p at
the corresponding new graph index. The graph remains a function, all existing
vertex values remain unchanged, and the new endpoint is toCpx(p). These laws
assume W is valid but do not assume the new edge is aligned. Alignment is needed for full walk validity; the graph laws themselves do not
need it. The validity proof is described below.

The first functionality proof includes preparation of the pre-existing named
`graph-insertion` theorem: profiling attributes 15,274 of 16,148 generated steps
to it, leaving 874 for the surrounding append proof. This preparation is
reused through saved theory. The incremental table includes first-use helpers;
its row must not be read as the cost of applying graph insertion.

Lazy term matching now bridges canonical projection aliases before unfolding,
extending the existing unary-alias handling. The equality is derived through
the imported definition, with ordinary kernel checks.

The three append-interface results add 22,793 exported / 34,648
generated steps and 289,039 bytes, including first-use graph preparation.
All 225 implemented proofs pass fresh-axiom, incremental, independent-checker
and four-step reuse tests; all 226 definitions pass. The topology total is
778,837 exported steps. Append validity/trace and
Jordan remain unproved.


## Appending an aligned edge

The append construction now preserves the vertex domain and complex range, and
is a valid rectilinear walk when the old endpoint and new vertex are axis
aligned. Its edge proof splits a successor ordinal into the old indices and
the old endpoint. Earlier edges use the saved old-value law; the last edge
uses the saved endpoint law. No integer arithmetic or new axiom is involved.

Graph-insertion projection and subgraph-application recipes are now retained
as library lemmas across theory snapshots. In the full incremental run, the
projection lemma is already prepared by earlier mathematics: its two recipe
applications in the domain proof take 81 generated steps. A separate run from
an older snapshot without that saved lemma needed 11,970 generated steps to
prepare it; that is not charged again in the incremental table.

The three new rows add 16,444 exported / 24,289 generated steps (206,747 bytes).
Retaining the subgraph-application lemma also saves 3,955 exported / 5,999
generated steps in the earlier old-vertex proof. The net topology increase is
12,489 exported steps, giving 791,326 exported / 1,132,761 generated steps in
total (10,042,722 bytes), separate from algebra preparation.

All 228 proofs pass incremental, fresh-axiom, independent-checker and four-step
saved-theorem reuse checks; all 229 definitions pass. The next obligations are
the append trace-union identity, finite-walk composition and polygonal
reachability. Jordan itself remains unproved.
'

## Trace of an appended walk

Append now preserves the initial vertex and satisfies the exact trace equation
`valid(W) -> trace(append(W,p)) = trace(W) union axisTrace(end(W),toCpx(p))`.
This identity does not require alignment. An aligned new segment contained in
an ambient set gives the `append-walk-in` corollary by union inclusion and the
previous validity theorem.

The set library now provides persistent indexed-union insertion and restricted
body congruence. The latter assumes equality only on the index set, so the
trace proof never constrains graph application outside its valid domain.
The two generic derivations take 7,179 generated steps, included in the trace
row. The rest of that proof, including applications and final statement
assembly, takes 16,332 generated steps. These are generated counts; the full
trace certificate exports 16,056 steps.

All 231 proofs pass incremental generation, fresh-axiom generation, independent
checking and four-step saved-theorem reuse. All 232 definitions pass. The next
step is local extension of rectilinear joining, then polygonal reachability in
open connected sets. Jordan remains unproved.


The three new append results add 17,150 exported / 24,937 generated steps and
217,971 bytes. Earlier measured rows are unchanged. The topology total is
808,476 exported / 1,157,698 generated steps (10,260,693 bytes), separate from
the algebra preparation listed above.
'

## Local rectilinear geometry

An existing joining witness can now be extended by an aligned segment in its
ambient set. The proof uses the saved append-in, start and endpoint laws, with
one existential elimination and introduction.

An axis-aligned segment between two points of a sup-metric ball stays in that
ball. The proof selects the vertical or horizontal coordinate segment and uses
the existing segment-containment theorems. Two points of a ball therefore admit
a finite rectilinear walk: go through the corner with the second point's real
coordinate and the first point's imaginary coordinate, using one edge and one
append. Endpoint normalization is discharged from ball membership.

All 234 implemented proofs pass incremental generation, fresh-axiom generation,
independent checking and four-step saved-theorem reuse. All 235 definitions pass.
Next extend an existing route through a ball, then show that rectilinear
reachability classes and their relative complements are open. Jordan remains
unproved.


These three results add 9,805 exported / 13,546 generated steps (125,094 bytes).
Earlier proof costs are unchanged. The topology total is 818,281 exported /
1,171,244 generated steps (10,385,787 bytes), separate from algebra preparation.
The containment proof keeps curve images in unary form during congruence,
saving 279 exported steps compared with the initial implementation.


## Open rectilinear reachability regions

`rectilinearComponentC(a,S)` selects the points of S joined to a by finite
rectilinear walks. Its ambient inclusion and self-membership are proved. When
S is open, both this region and its relative complement in S are open.

The common proof chooses a ball within S around a point. In the region, extend
its existing route to any point of the ball. Outside the region, a hypothetical
reachable point in the ball would allow extending its route back to the original
point, contradicting nonmembership. The shared ball-corner geometry is a named
theorem reused by standalone ball joining and extension of existing routes.
No arbitrary walk concatenation or induction is used for this local argument.

All 240 implemented proofs pass incremental and fresh-axiom generation,
independent checking and four-step saved-theorem reuse. All 241 definitions pass.
The next step applies connectedness to the two open pieces, giving polygonal
reachability in an open connected set. Jordan remains unproved.


The six new rows add 20,073 exported / 29,050 generated steps. Sharing the
corner geometry saves 433 exported / 453 generated steps in standalone ball
joining, so the net increase is 19,640 exported / 28,597 generated steps
(245,567 bytes). Total topology cost is 837,921 exported / 1,199,841 generated
steps (10,631,354 bytes), separate from algebra preparation.


## Polygonal reachability

A connected subset of an open ambient set stays in the rectilinear reachability
region of any one of its points. In particular, any two points of an open
connected plane set have a finite rectilinear joining walk. A continuous path
in an open set also admits such a walk with the same endpoints: apply the
connected-subset result to the path image and use its endpoint membership.
This is an existence theorem, not a numerical approximation algorithm.

The earlier path-component proof and the new rectilinear proof share a persistent
separation lemma: a connected set meeting one side of a separation equals that
side. Preparing it takes 7,582 generated steps, charged once in the earlier
`connected-subset-component` row. Its two recipe applications in that row take
67 generated steps beyond preparation. The new rectilinear proof loads it.

All 243 implemented proofs pass incremental and fresh-axiom generation,
independent checking and four-step saved-theorem reuse; all 244 definitions
pass. The next stage is finite grid refinement and embedded simple paths/cycles.
Jordan remains unproved.


The three new polygonal-reachability results add 11,261 exported / 16,573
generated steps (139,518 bytes). Preparing the reusable separation schema makes
the earlier path-component row 242 exported steps larger; a later conversion
row saves one step. The net topology increase is 11,502 exported / 16,813
generated steps (142,497 bytes). The complete topology total is 849,423 exported /
1,216,654 generated steps (10,773,851 bytes), separate from algebra preparation.


## Grid adjacency

The coordinate-grid definitions are in `definitions/grid.c`, with proofs in
`prover/jordan/grid.inc`. Directed adjacency requires real endpoints in the
coordinate set and excludes strictly intervening members of that set. Its
undirected version defines vertical and horizontal grid edges. The coordinate
sets need not be finite for these local results.

The three new proofs add 4,124 exported / 5,833 generated steps (52,936 bytes).
All 246 implemented proofs pass incremental and fresh-axiom generation,
independent checking, and four-step saved-theorem reuse. All 247 challenge
definitions pass definition-only checks. Earlier proof costs are unchanged.
The current topology total is 853,547 exported / 1,222,487 generated steps,
separate from algebra preparation. Jordan itself remains unproved.

The interval endpoint lemma only concerns members of the coordinate set, not
arbitrary real points in the interval. Its universal-quantifier elimination
accounts for 1,952 of 4,567 generated steps (inclusive profiling); it reuses the
existing interval-membership and real-order theorems. Finite subdivision and
the grid-edge intersection theorem are the next milestones.


## Grid vertices and segment coordinates

`gridVertexC(p,(A,B))` says that p is a complex point whose real and imaginary
coordinates belong to A and B. Both endpoints of a grid edge are grid vertices.
Undirected neighbors are real coordinate-set members, and any member of that
set lying in their unoriented span `[min(a,b),max(a,b)]` is an endpoint.

General vertical/horizontal segment-coordinate bounds live in
`prover/topology/coordinate-segments.inc`; the grid-specific deductions remain
in `prover/jordan/grid.inc`. These bounds use the stored segment-value and
segment-range theorems and keep complex projections folded during congruence.

The six new results add 9,968 exported / 15,008 generated kernel steps
(127,007 bytes). All earlier incremental costs are unchanged. The current
topology total is 863,515 exported / 1,237,495 generated steps, separate from
algebra preparation. All 252 implemented proofs pass fresh-axiom and incremental
generation, independent checking, and four-step reuse; all 253 definitions pass.

Next is the assertion that a grid vertex on a grid-edge trace is an endpoint,
followed by intersections of distinct unoriented edges and finite subdivision.
Identical unoriented edges must be allowed as a separate case of the intersection
law. Jordan remains unproved.


## No interior grid vertices on an edge

A grid vertex lying on a grid-edge trace equals one of the endpoints. The
proof uses adjacency distinctness, the two coordinate-segment bounds, and the
unoriented span endpoint theorem. It does not assume finite coordinate sets.
Equal coordinates imply equal complex points through a new reusable theorem
in the general topology module.

These three results add 7,138 exported / 9,854 generated kernel steps
(92,810 bytes); earlier incremental costs are unchanged. The current topology
total is 870,653 exported / 1,247,349 generated steps, separate from algebra
preparation. All 255 implemented proofs pass fresh-axiom and incremental
generation, independent checking, and four-step saved-theorem reuse. All 256
challenge definitions pass.

Extracting the coordinate-equality theorem reduced the endpoint proof on the
same input from 6,290 to 5,729 exported steps, including first-use preparation
(9,733 to 8,191 generated). In the catalog, preparation is charged to the
821-step coordinate-equality row, and the endpoint theorem uses 4,937 steps.
The separate runs include their own challenge definitions and export overhead,
so their sum is slightly larger than the combined proof.

Grid-edge intersection and finite subdivision remain to be proved. Jordan
itself is still statement-only.


## Transverse grid crossings

A vertical grid edge and a horizontal grid edge of the same coordinate grid
can meet only at a common endpoint. The proof uses the fixed real coordinate
from the first edge and fixed imaginary coordinate from the second to establish
that an intersection point is a grid vertex, then applies the stored endpoint
theorem twice. Supporting lemmas state that an edge has exactly one orientation,
that its trace preserves the fixed coordinate, and that axis traces consist
of complex points.

These four results add 7,451 exported / 10,835 generated steps (95,436 bytes).
The crossing theorem itself exports 2,823 steps with its supporting lemmas
stored. Earlier incremental proof costs are unchanged. The current topology
total is 878,104 exported / 1,258,184 generated steps, separate from algebra
preparation. All 259 implemented proofs pass fresh-axiom and incremental
generation, independent checking, and four-step reuse; all 260 definitions pass.

Parallel edges and finite subdivision remain outstanding. The general
intersection theorem must also allow identical unoriented edges. Jordan
remains statement-only.


## Ordered adjacent interval overlap

Three scalar lemmas establish that the next coordinate bounds every later
coordinate-set member, that the next coordinate from a fixed lower endpoint
is unique, and that overlapping increasing adjacent intervals either coincide
or meet at a common endpoint. Uniqueness applies the upper-bound lemma twice
and uses order antisymmetry. The overlap proof compares the lower endpoints
and reuses the previous interval endpoint theorem.

These results add 8,573 exported / 11,985 generated steps (110,254 bytes).
Earlier incremental proof costs are unchanged. The current topology total is
886,677 exported / 1,270,169 generated steps, separate from algebra preparation.
All 262 implemented proofs pass fresh-axiom and incremental generation,
independent checking, and four-step saved-theorem reuse; all 263 definitions
pass.

The next step is to orient arbitrary neighboring spans with min/max and apply
this ordered result to parallel grid edges. Parallel intersections, finite
subdivision, and Jordan itself are not yet proved.


## Unoriented adjacent spans

Neighboring coordinates can now be oriented by min/max. Equal adjacent spans
have the same endpoints up to reversal, and intersecting adjacent spans either
have those same unordered endpoints or meet at a common endpoint. The last
proof reuses ordered interval overlap, avoiding a four-way orientation split.

A persistent equality-only recipe handles matching two distinct endpoints to
two candidates. Profiling charges 2,045 generated preparation steps to
`grid-neighbor-same-span`; its recipe application takes 33 generated steps.
This preparation is included in that theorem's table row, not an additional
cost to add to it.

These results add 8,191 exported / 11,267 generated steps (105,151 bytes).
Earlier incremental proof costs are unchanged. The current topology total is
894,868 exported / 1,281,436 generated steps, separate from algebra preparation.
All 265 implemented proofs pass fresh-axiom and incremental generation,
independent checking, and four-step saved-theorem reuse; all 266 definitions
pass.

The scalar overlap theorem is now ready for the parallel-grid-edge argument.
Parallel-edge intersection, finite subdivision, and Jordan remain unproved.


## General grid-edge intersection

Two grid edges of the same coordinate grid sharing a point either have equal
endpoints up to reversal, or that point is an endpoint of both. The theorem
combines the transverse result with the newly proved vertical and horizontal
parallel cases. Parallel cases apply scalar span overlap and reconstruct point
equality through the stored complex-coordinate theorem. The final combination
exports 2,295 steps and prepares no new proof recipes.

The five new results add 17,923 exported / 25,662 generated steps (233,108 bytes).
Earlier incremental proof costs are unchanged. The current topology total is
912,791 exported / 1,307,098 generated steps, separate from algebra preparation.
All 270 implemented proofs pass fresh-axiom and incremental generation,
independent checking, and four-step saved-theorem reuse; all 271 definitions
pass. The plane intersection proofs are in `grid-intersections.inc`.

This completes local grid-edge intersection, without requiring finite
coordinate sets. Finite subdivision and simple embedded paths/cycles are next;
polygon separation and Jordan itself remain unproved.


## Attained finite real minima

`leastReal(x,S)` says that x is real, belongs to S, and is below every member
of S. `realSetMinimum(S)` chooses such an element when one exists. Singleton,
uniqueness, and insertion lemmas support finite-set induction: inserting x
updates a known minimum m to min(m,x). The induction proves existence for
nonempty finite subsets of the reals. The separate choice theorem makes the
final named-minimum result a 29-step application of stored results.

These six results add 20,613 exported / 28,502 generated steps (258,634 bytes).
Earlier incremental costs are unchanged. The topology total is now 933,404
exported / 1,335,600 generated steps, separate from algebra preparation.
All 276 implemented proofs pass fresh-axiom and incremental generation,
independent checking, and four-step saved-theorem reuse; all 277 definitions
pass. The proofs are in `../topology/finite-order.inc`.

Finite consecutive-coordinate chains and grid subdivision are next. These
minimum lemmas provide attainment; they do not yet construct a sorted walk.
Jordan remains unproved.


## Following coordinates in finite real sets

`upperCoordinatesR(a,S)` selects the coordinates strictly above a;
`followingCoordinateR(a,S)` is their chosen minimum. The new proofs establish
its adjacency when S is finite, real, and contains a, provided its upper tail
is nonempty. Given a larger member b, the next coordinate lies at or below b.
A separate theorem derives adjacency directly from leastness, without requiring
finiteness. The selection membership equation is a stored reusable recipe.

The tail-removal theorem proves that advancing across an adjacent pair removes
exactly the new coordinate: the old upper tail equals the new tail union its
singleton, and the new coordinate is absent from the new tail. This is the
interface needed for the existing finite-insertion cardinality theorem to
justify termination; it does not yet construct the finite graph walk.

These five results add 12,934 exported / 19,423 generated steps (161,075 bytes).
Earlier incremental costs are unchanged. The topology total is 946,338
exported / 1,355,023 generated steps, separate from algebra preparation.
All 281 implemented proofs pass fresh-axiom and incremental generation,
independent checking, and four-step saved-theorem reuse; all 282 definitions
pass. The new proofs are in `finite-grid.inc`.


## Tail cardinality and interval splitting

The tail-cardinality theorem now proves that advancing to an adjacent
coordinate reduces the finite upper-tail cardinality by one ordinal successor.
It takes 539 exported steps, applying the existing finite-insertion result
to the stored exact tail-removal identity. Finiteness of upper tails is also
available as a named theorem.

Interval splitting proves [a,c]=[a,b] union [b,c] under a<=b<=c, through the
stored membership and order interfaces. It will supply coverage when appending
adjacent segments. These results do not yet construct the coordinate walk.

The three new results add 6,696 exported / 9,869 generated steps (83,371 bytes).
Earlier incremental costs are unchanged. The topology total is 953,034
exported / 1,364,892 generated steps, separate from algebra preparation.
All 284 implemented proofs pass fresh-axiom and incremental generation,
independent checking, and four-step saved-theorem reuse; all 285 definitions
pass.


## Edge predicates and coordinate walks

`walkEdges(W,P)` applies a binder predicate to every consecutive vertex pair.
The zero-walk and append theorems package the universal graph/index reasoning
for reuse by different geometric predicates. The generic append theorem needs
only the old invariant and the predicate on the new edge.

`coordinateWalkR(W,S)` combines the existing finite rectilinear graph walk
with a real coordinate set S, its vertex range contained in S, and consecutive
vertices adjacent in S. The zero-coordinate and append-coordinate theorems
now construct and extend this invariant, using the general edge theorem and
the stored graph-insertion image law.

The generic zero/append preparation adds 11,504 exported steps; its coordinate
specializations add 7,997. Together these four results add 19,501 exported /
29,335 generated steps (245,597 bytes). Earlier incremental costs are unchanged.
The topology total is 972,535 exported / 1,394,227 generated steps, separate
from algebra preparation. All 288 implemented proofs pass fresh-axiom and
incremental generation, independent checking, and four-step saved-theorem
reuse; all 289 definitions pass.

The proofs are in `walk-edges.inc` and `coordinate-walks.inc`. Repeated extension
to a chosen endpoint and coverage of the resulting finite chain are still
pending; Jordan remains unproved.


## Endpoint membership and coordinate advancement

The general walk endpoint theorem puts both endpoints in the vertex image.
The coordinate specialization transfers them to the coordinate set through its
range inclusion. This lets later proofs use endpoint membership without
reopening the graph definition.

`advanceCoordinateWalkR(W,S)` appends the chosen next coordinate. Under
finiteness, the coordinate-walk invariant, and a nonempty upper tail, the
packaged theorem preserves the invariant and start, proves adjacency of the
new endpoint, and supplies the natural tail-cardinality decrement. It takes
3,047 exported steps once dependencies are stored; the measure theorem is
applied directly to the actual endpoint rather than rewritten afterward.

These three results add 11,746 exported / 19,507 generated steps (146,287 bytes).
Earlier incremental costs are unchanged. The topology total is 984,281
exported / 1,413,734 generated steps, separate from algebra preparation.
All 291 implemented proofs pass fresh-axiom and incremental generation,
independent checking, and four-step saved-theorem reuse; all 292 definitions
pass.

The next proof is termination and completion to a given endpoint by strong
natural induction on the upper-tail cardinality. Complete-chain coverage and
Jordan remain unproved.


## Finite coordinate-walk existence

Strong natural induction on the upper-tail cardinality now proves completion
to a chosen larger endpoint. The induction carries an arbitrary partial walk;
its strict branch applies the packaged advancement theorem and recurses at the
smaller count. The other branch finishes by order antisymmetry. The result
preserves the start and reaches the target, without separately specifying a
graph-prefix relation.

Starting from the zero walk gives a consecutive-coordinate walk between any
a<=b in a finite real set S, including a=b. Completion uses 9,404 exported
steps and this specialization uses 3,743. Together they add 13,147 exported /
18,299 generated steps (168,935 bytes). Earlier incremental costs are unchanged.
The topology total is 997,428 exported / 1,432,033 generated steps, separate
from algebra preparation. All 293 implemented proofs pass fresh-axiom and
incremental generation, independent checking, and four-step saved-theorem
reuse; all 294 definitions pass.

The induction is in `coordinate-completion.inc`. Scalar chain existence and
termination are proved; order/coverage of the intermediate chain and transport
to plane grid walks remain, as does Jordan.


### Coordinate-walk monotonicity and bounds

The five proofs in `coordinate-order.inc` establish strict increase on each
edge, monotonicity between indexed vertices, and containment of the vertex
image in the interval between the endpoints. Monotonicity uses natural
induction on the later index, with ordinal membership for index bounds;
it does not rebuild walk prefixes or use integer arithmetic.

The shared graph library now provides `fun_apply_range`: a function value at
a domain member belongs to its image. Its stored proof is reused instead of
reopening the graph-application choice construction at each use.

This milestone adds 27,530 exported / 38,896 generated kernel steps and
348,316 certificate bytes. All earlier proof costs are unchanged. The topology
total is 1,024,958 exported / 1,470,929 generated steps, separate from
987,154 exported / 1,583,114 generated algebra-preparation steps.

All 298 implemented proofs pass fresh-axiom and saved-state generation,
independent replay, and four-step saved-theorem reuse. All 299 definition
checks and 135 graph-function/binder checks pass. Jordan itself remains
unproved. Vertex-image bounds do not yet establish geometric trace coverage;
the next work is transporting these scalar walks to plane grid segments and
refining rectilinear walks.


### Spans between coordinate-walk vertices

`interval-between-members` proves `[a,b] subset [c,d]` from membership of
both a and b in [c,d]. It adds 1,832 exported / 2,595 generated steps.
`coordinate-walk-spans` specializes it to arbitrary valid vertex indices using
the stored coordinate-walk bounds: 295 exported / 392 generated steps.
Neither proof opens a walk's graph construction. The specialization covers
consecutive as well as non-adjacent vertices.

Together these add 2,127 exported steps and 26,434 certificate bytes; all
previous proof costs are unchanged. The topology total is now 1,027,085
exported / 1,473,916 generated steps, with algebra preparation unchanged.
All 300 implemented proofs pass incremental and fresh-axiom generation,
independent checking, and four-step saved-theorem reuse; all 301 definition
checks pass. These are interval-containment results. Complete segment trace
coverage, grid refinement, and Jordan itself remain unproved.


### Affine and coordinate-segment coverage

The explicit inverse parameter `(z-a)*inv(b-a)` reaches z whenever a<b and
z belongs to [a,b]. The proof uses positive reciprocal multiplication and the
shared cancellation theorem: 2,095 exported steps. The general ordered-interval
coverage theorem adds the degenerate case using parameter zero, for 2,123
steps. Horizontal and vertical coverage transport this witness through the
coordinate-value laws, costing 1,951 and 1,884 steps respectively.

These four proofs add 8,053 exported / 13,370 generated steps and 101,501
certificate bytes. No earlier proof cost changes. The topology total is
1,035,138 exported / 1,487,286 generated steps, separately from unchanged
algebra preparation. All 304 implemented proofs pass incremental and
fresh-axiom generation, independent checking, and four-step saved-theorem
reuse; all 305 definition checks pass.

The new laws provide actual coverage, not merely coordinate bounds. They
cover [a,b], including degeneracy, without endpoint typing assumptions; they
do not yet package arbitrary orientation as an equality with
[min(a,b),max(a,b)]. Grid-walk transport and whole-walk refinement remain next.
Jordan itself is still unproved.


### Generic vertex mapping

`mapWalk(W,P)` keeps the edge count and builds a graph of P applied to each
old vertex. Its second argument binds the vertex value, independently of the
index binder used to build the graph. The graph law (length, functionality,
domain) costs 355 exported steps; the indexed value law costs 499; transporting
both endpoints under a natural edge-count assumption costs 1,316. No geometric
validity or complex-valuedness is assumed or claimed for an arbitrary map.

The three results add 2,170 exported / 4,679 generated steps and 27,129
certificate bytes. Earlier costs are unchanged. The topology total is
1,037,308 exported / 1,491,965 generated steps, with algebra preparation
unchanged.

All 308 definition checks pass. The full proof regression exposed a fresh-state
recipe preparation dependency in map-walk-value; preparing the shared graph
recipe before geometric folding fixes it. The new cases and trailing checks
were rerun after the fix, with preceding current measurements checked against
the baseline. All 307 implemented proofs have passed incremental and
fresh-axiom generation, independent checking, and four-step saved-theorem
reuse. Logs: `build/jordan/map-walk-regression.log` (initial run) and
`build/jordan/map-walk-resume.log` (verified continuation).

Next: transport edge predicates and range typing through mapWalk, then
specialize to horizontal/vertical coordinate embeddings and grid refinement.
Jordan itself remains unproved.


### Mapped range typing and plane embeddings

The graph library's `fun_graph_range_subset` turns pointwise target membership
into image containment. `map-walk-range` specializes it to mapped vertices,
including its first-use preparation: 2,287 exported steps. `map-walk-valid`
combines range typing with the mapped-neighbor alignment predicate, preserving
the graph/index interfaces: 5,408 steps.

`horizontalWalkC(W,c)` and `verticalWalkC(W,c)` are mapWalk specializations
using cpxPair with one fixed coordinate. They give valid rectilinear walks
whenever the edge count is natural. Their source values need not already be
real or complex: cpxPair performs its usual normalization. The horizontal and
vertical validity applications cost 2,568 and 2,562 exported steps.

The milestone adds 12,825 exported / 21,315 generated steps and 161,315
certificate bytes. Earlier costs are unchanged. The topology total is now
1,050,133 exported / 1,513,280 generated steps, separate from unchanged algebra
preparation. All 311 implemented proofs pass the complete fresh-axiom,
saved-state, independent-checker and four-step reuse regression. All 312
definition checks and 138 graph/binder checks pass.

These plane embeddings are not yet proved to follow a specified finite grid.
Next are grid adjacency and trace containment, then whole-walk refinement.
Jordan itself remains unproved.


### Coordinate embeddings follow grid edges

`map-walk-edges` transports arbitrary endpoint-pair predicates through a
vertex map (5,268 exported steps). Rectilinear validity now specializes this
shared theorem, reducing its application from 5,408 to 4,157 exported steps.
This is an abstraction for reuse, not a net reduction in total library size:
it adds the general theorem while removing the duplicated index argument.

The local horizontal and vertical grid-edge laws cost 2,045 and 1,866 steps.
They convert neighboring scalar coordinates plus membership of a fixed real
coordinate in the other axis set into a plane grid edge. The whole-walk
versions use these laws and generic edge transport to show every edge of a
coordinate-walk embedding is in the specified grid: 4,717 horizontal and
4,082 vertical steps.

The net increase is 16,727 exported / 23,647 generated steps and 211,244
certificate bytes. Apart from the reduced map-walk-valid application, earlier
costs are unchanged. The topology total is 1,066,860 exported / 1,536,927
generated steps, separate from unchanged algebra preparation. All 316
implemented proofs pass fresh-axiom and saved-state generation, independent
checking, and four-step theorem reuse; all 317 definition checks pass.

Next are endpoint packaging and trace containment for refinement witnesses,
followed by refining whole walks. Grid-edge membership is now proved, but
Jordan itself remains unproved.


### Trace containment and endpoint interfaces

The general walk-trace containment theorem combines start membership with
containment of all edge traces (5,120 exported steps). It requires only a
natural edge count and handles the zero-edge case through the start singleton.
Horizontal and vertical endpoint laws specialize map transport for 375 and
371 steps.

The converse coordinate criteria for horizontal and vertical segment
membership cost 1,125 and 1,101 steps. They reuse segment coverage and complex
reconstruction. The corresponding grid-edge trace containment laws then use
coordinate bounds, weak min/max bounds, and these criteria: 3,266 and 2,984
steps. The weak minimum lower bound is derived once from maximum upper bounds
by negation duality.

This milestone adds 14,342 exported / 19,844 generated steps and 179,177
certificate bytes. Earlier costs are unchanged. The topology total is
1,081,202 exported / 1,556,771 generated steps, separate from unchanged algebra
preparation. All 323 implemented proofs pass the complete fresh-axiom,
saved-state, independent-checker and four-step reuse regression; all 324
definition checks pass.

The local geometry and whole-trace combination interface are now available.
The next proof must apply them to embedded coordinate walks and package the
endpoint-preserving refinement witness. That whole-embedding containment,
whole-walk refinement, and Jordan itself remain unproved.


### Whole embedded coordinate-walk containment

Horizontal and vertical coordinate-walk embeddings now stay inside their
coarse endpoint segment. The proofs combine vertex bounds, local grid-edge
trace inclusion, generic mapped-edge transport, and whole-walk trace
containment. The zero-edge case uses the start singleton. Only the fixed
coordinate's realness is required; the proof supplies a singleton stationary
grid internally.

| Result | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Horizontal containment | 7,353 | 11,834 | 94,174 |
| Vertical containment | 7,300 | 11,774 | 93,476 |

The increment is 14,653 exported / 23,608 generated steps and 187,650 bytes.
All earlier proof costs and algebra preparation costs are unchanged. Topology
now totals 1,095,855 exported / 1,580,379 generated steps and 13,897,218 bytes,
separate from algebra preparation.

All 325 implemented challenges pass saved-state generation, fresh-axiom
generation, independent replay, and four-step saved-theorem reuse. All 326
definition checks pass, including explicit checks of these two statements.

The next step is to package finite coordinate walks as endpoint-preserving
grid refinements, with validity, containment and edge membership together.
Refinement of arbitrary walks, simple cycle extraction, and Jordan separation
remain unproved.


### Finite segment-refinement witnesses

The horizontal and vertical refinement challenges now combine finite
coordinate-walk existence with geometric embedding. Each witness has the
requested endpoints, stays inside the coarse segment, and follows grid edges.
Only the varying coordinate set must be finite; the fixed coordinate must
be real and belong to the stationary set. Degenerate segments are included.

The two proofs reuse the stored existence, validity, endpoint, containment,
and grid-edge laws. Keeping walkInC folded avoids re-expanding the graph and
trace definitions during existential introduction.

| Result | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Horizontal refinement | 3,894 | 5,332 | 49,564 |
| Vertical refinement | 3,763 | 5,197 | 47,760 |

All previous measurements are unchanged. The increment is 7,657 exported /
10,529 generated steps and 97,324 bytes. Topology totals 1,103,512 exported /
1,590,908 generated steps and 13,994,542 bytes, separate from unchanged
algebra preparation.

All 327 implemented challenges pass fresh-axiom and saved-state generation,
independent replay, and four-step theorem reuse. All 328 definition checks
pass, including checks of both refinement statements and their nested binders.

Next are general finite-walk reversal and concatenation, then refinement of
arbitrary rectilinear walks. Simple-cycle extraction and Jordan separation
remain unproved.


### Reversal graph and endpoint laws

`reverseWalk` reflects the finite vertex index k to n-k while retaining the
edge count. Its graph/domain and evaluation interfaces are proved, and for
a natural edge count its start and end exchange. These results do not yet
assert geometric validity or trace preservation.

| Result | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Reversal graph/domain | 357 | 424 | 4,758 |
| Reversal evaluation | 316 | 397 | 3,893 |
| Reversal endpoints | 3,254 | 5,258 | 40,588 |

The endpoint proof uses the integer library's existing subtraction-as-sum
identity, now exposed by `arithmetic_difference_as_sum`. Operands remain
named; topology does not repeat the integer normalization argument.

All earlier measurements are unchanged. The increment is 3,927 exported /
6,079 generated steps and 49,239 bytes. Topology totals 1,107,439 exported /
1,596,987 generated steps and 14,043,781 bytes, separate from unchanged
algebra preparation.

All 330 implemented challenges pass the complete fresh-axiom, saved-state,
independent-checker and four-step reuse regression. All 331 definition checks
pass. Next are reflected-index bounds, involution and adjacency, followed by
reversed-walk validity and trace preservation. Jordan remains unproved.


### Reflected finite-index bounds and involution

For natural n and k in succ(n), n-k is natural and belongs to succ(n).
Reflecting twice returns k. The bounds use integer translation/order and
the natural comparison/membership bridge; involution uses group cancellation.
Neither introduces a new induction.

| Result | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Reflected index bounds | 5,635 | 9,216 | 72,495 |
| Reflected index involution | 1,523 | 2,377 | 18,714 |

Nonnegative-integer preparation is counted separately: 1,637 exported /
3,008 generated steps and 20,251 bytes. Involution does not require the
interval-bound theorem. Earlier measurements are unchanged.

Topology now totals 1,114,597 exported / 1,608,580 generated steps and
14,134,990 bytes. Separate algebra preparation totals 988,791 exported /
1,586,122 generated steps and 12,280,761 bytes.

Saved-state testing exposed an explicit-unary-alias mismatch in positive-part
normalization. Its input boundary now proves the alias equality only when
needed, preserving the caller's node. Constructor registration also works
without a recipe-sharing scope, as required by --no-recipes. These are prover
fixes; the kernel and axioms are unchanged.

All 332 implemented topology challenges pass fresh-axiom and saved-state
generation, independent checking, and four-step theorem reuse. All 333
definition checks, 122 arithmetic challenges, and 863 recipe checks pass.
The next step is reflected adjacency, then reversed-walk validity and trace
preservation. Jordan remains unproved.


### Reflected adjacency and reversal validity

Reflected adjacency now identifies the old edge corresponding to each reversed
edge. Generic predicate transport swaps the endpoint pair once, then applies
the stored old edge property. Vertex-range transport handles any carrier of
the old indexed values. Together with graph validity and axis-alignment
symmetry, these prove that reverseWalk preserves rectilinear-walk validity.

| Result | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Reflected adjacency | 4,972 | 7,879 | 63,189 |
| Reversed edge predicates | 5,259 | 8,341 | 66,451 |
| Reversed vertex range | 2,530 | 3,847 | 31,536 |
| Reversal validity | 4,785 | 6,606 | 60,694 |

The increment is 17,546 exported / 26,673 generated steps and 221,870 bytes.
All earlier topology and algebra costs are unchanged. Topology totals
1,132,143 exported / 1,635,253 generated steps and 14,356,860 bytes, separate
from unchanged algebra preparation.

The natural-successor/addition bridge accepts equivalent loaded unary aliases
by proving their equality before specialization. It still checks the actual
kernel theorem; the metadata name is not evidence. The topology test target
now explicitly builds its arithmetic preparation tools.

All 336 implemented topology challenges pass the full fresh-axiom, saved-state,
independent-checker and four-step reuse regression. All 337 definition checks
and all 122 arithmetic challenges pass. Trace preservation, then concatenation
and general grid refinement, remain next. Jordan is not yet proved.


### Segment trace reversal

The parameter reversal theorem reuses the convex-weight recipe, reverse
involution and addition commutativity. Horizontal and vertical trace reversal
then transport an image witness t to 1-t. All endpoint orders are covered;
there is no pair-eta assumption or endpoint-order case split.

| Result | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Segment parameter reversal | 888 | 1,210 | 11,381 |
| Horizontal trace reversal | 4,294 | 6,066 | 54,548 |
| Vertical trace reversal | 4,297 | 6,065 | 54,582 |

These add 9,479 exported / 13,341 generated steps and 120,511 bytes.
They pass fresh-axiom proofs, independent checking, saved-theory proofs and
four-step reuse. Axis-trace symmetry and whole-walk trace preservation remain
next; Jordan is not yet proved.

The full 339-proof topology regression and all 340 definition checks pass.
Earlier topology costs and algebra preparation are unchanged.


### Whole-walk trace reversal

The proof reuses the segment-reversal laws and reflected-index arithmetic.
Both trace inclusions work edge by edge; graph extensionality and induction
are unnecessary. The separate edge-inclusion theorem does not assume walk
validity. The final-vertex theorem covers zero-length walks as well.

| Result | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Aligned axis-trace symmetry | 2,409 | 3,389 | 31,159 |
| Individual edge trace inclusion | 3,012 | 4,599 | 36,862 |
| Final vertex belongs to trace | 4,781 | 6,950 | 60,343 |
| Reversed trace inclusion | 4,065 | 6,442 | 50,970 |
| Reflected edge endpoints | 3,924 | 7,478 | 49,682 |
| Whole-walk trace reversal | 4,112 | 6,214 | 52,022 |
| Reversal preserves ambient containment | 407 | 525 | 5,035 |

The increment is 22,710 exported / 35,597 generated steps and 286,073 bytes.
Each new result passes fresh-axiom and saved-state proofs, independent replay,
and four-step reuse. Grid-refinement orientation and concatenation remain
next; Jordan itself is not yet proved.

All 346 implemented topology proofs pass the full regression, including fresh
axioms, saved-state replay, independent checking and four-step reuse. All 347
definition checks pass. Earlier proof and algebra costs are unchanged.


### Grid refinement in either orientation

The ordered coordinate construction is reused. Real-order linearity chooses
its direction; walk reversal supplies the other direction. A further theorem
packages the coordinate cases for any aligned pair of grid vertices.

| Result | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Grid-edge symmetry | 1,478 | 2,174 | 18,699 |
| Reversal preserves grid edges | 3,361 | 4,467 | 42,021 |
| Horizontal refinement, arbitrary order | 3,893 | 5,220 | 50,300 |
| Vertical refinement, arbitrary order | 3,779 | 5,106 | 48,714 |
| Aligned finite-grid edge refinement | 7,821 | 10,998 | 101,423 |

The increment is 20,332 exported / 27,965 generated steps
and 261,157 bytes. Each result passes fresh-axiom and saved-state proofs,
independent checking and four-step reuse. Finite-walk concatenation is next.
Jordan itself is not yet proved.

All 351 implemented topology proofs pass the full regression, including fresh
axioms, saved-state replay, independent checking and four-step reuse. All 352
definition checks pass. Earlier proof and algebra costs are unchanged.


### Concatenation graph, indices and endpoints

`concatWalk` uses a piecewise vertex graph and normalized natural lengths.
The right walk supplies the vertex at the join. The existing arithmetic
interval decomposition supplies the domain partition; prefix and suffix
evaluation laws handle the remaining graph substitutions. The inclusive
prefix theorem uses the matching-endpoint premise and makes the start theorem
a short specialization. Zero-length inputs are covered.

| Result | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Concatenated vertex graph and domain | 356 | 512 | 4,774 |
| Concatenation length is natural | 1,566 | 2,343 | 19,043 |
| General vertex evaluation | 480 | 580 | 6,094 |
| Closed index partition | 797 | 1,028 | 10,233 |
| Prefix index inclusion | 2,483 | 3,812 | 30,315 |
| Suffix index translation | 5,341 | 7,894 | 67,128 |
| Strict prefix evaluation | 1,674 | 2,687 | 20,889 |
| Translated suffix evaluation | 2,131 | 3,295 | 26,593 |
| Final endpoint | 1,688 | 3,890 | 21,049 |
| Inclusive prefix with matching join | 2,583 | 3,708 | 32,691 |
| Initial endpoint | 260 | 500 | 3,304 |

The topology increment is 19,359 exported / 30,249 generated
steps and 242,113 bytes.
Additional arithmetic preparation (`natural-add-interval`) costs
14,137 exported / 19,707 generated steps and 181,622 bytes.

All 362 topology proofs and 363 definition checks pass the full regression,
including fresh-axiom proofs, saved states, independent replay and four-step
reuse. All 122 arithmetic challenges pass. Earlier measurements are unchanged.
Geometric validity, generic edge transport and the trace-union theorem for
concatenation remain next; Jordan is not proved yet.


### Concatenation vertex carriers

`concat-walk-range` proves that the concatenated vertex graph has its image
in any carrier containing all source vertex values on their closed index
domains. Neither input needs to be a valid geometric walk, and matching
endpoints are not needed for this property.

The proof splits the closed index domain into the strict prefix and the
translated closed suffix, and uses the previously stored evaluation laws.
The graph library now exposes `fun_range_subset`: a function has image in S
if all its domain values belong to S. This lemma is prepared once and shared.
The piecewise graph definition is not reopened for each vertex.

Incremental cost, including the new graph-library recipe: 10,713 exported /
15,884 generated steps, 136,476 certificate bytes.
All 363 topology proofs pass the full saved-state/fresh-axiom/independent
checker regression; saved theorem reuse takes four exported steps. All 364
challenge definitions and 141 graph-library checks pass. Earlier topology
costs and algebra preparation costs are unchanged.

Next are arbitrary edge-predicate transport, geometric validity, and the
trace-union theorem for concatenation. Jordan remains unproved.


### Concatenation edges, validity and ambient containment

Concatenation now preserves an arbitrary edge predicate when the source
lengths are natural and the endpoints match. Its proof partitions the strict
edge-index interval. Inclusive prefix evaluation covers the edge ending at
the join; translated suffix evaluation and successor translation cover the
other edges. Predicate transport is done once through equality of endpoint
pairs, rather than reproved for alignment, grid membership or containment.

`concat-walk-valid` combines that alignment specialization with the stored
graph, domain, natural-length and range interfaces. `walk-contained-edges`
provides the converse of the edge part of `walk-trace-containment`: whole
trace containment implies containment of each edge. `concat-walk-in` then
combines these interfaces to preserve an arbitrary ambient set.

| Result | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Successor under index translation | 1,707 | 2,469 | 21,289 |
| Concatenation preserves edge predicates | 10,804 | 16,539 | 138,049 |
| Concatenation geometric validity | 6,488 | 8,683 | 83,120 |
| Trace containment implies edge containment | 3,104 | 4,447 | 38,414 |
| Concatenation stays in its ambient set | 1,381 | 1,874 | 17,579 |

This increment costs 23,484 exported / 34,012 generated
steps and 298,451 bytes. No additional algebra preparation was needed.

All five new proofs pass independent checking from both bare axioms and the
previously checked developed theory, with four-step reuse after saving each
result. All 369 definition checks pass. These incremental checks extend the
previous full 363-proof regression to 368 checked topology proofs; the full
`make check-topology` command was not rerun for this additive milestone.
The incremental report is `build/jordan/concat-edges-costs.json`.

Next: prove the exact trace-union identity and concatenate finite grid
refinements of successive edges. Jordan remains unproved.


### Exact concatenation trace

`concat-walk-trace-parts` embeds each source trace into the concatenation.
Source edges use prefix or translated suffix evaluation and the strict
index-domain partition. Their axis traces are transported by the endpoint
equalities. The second initial vertex is handled by the matching endpoint
and the first trace's inclusion, including zero-length cases.

`concat-walk-trace` obtains the forward inclusion from the existing ambient
containment theorem, with ambient set the union of the two source traces.
Set extensionality then gives the exact union identity.

| Result | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Source traces lie in concatenation | 11,515 | 17,291 | 147,268 |
| Concatenation trace-union identity | 3,194 | 4,713 | 39,219 |

The increment is 14,709 exported / 22,004 generated steps,
186,487 bytes. Existing algebra preparation is reused.

Both proofs pass independent checking from fresh axioms and from the previous
developed theory, plus four-step saved-result reuse. The full regression was
not repeated for these additive proofs. There are now 370 checked topology
proofs and 372 definition-only challenges. The two remaining unproved
challenges are `finite-walk-grid-refinement` and `jordan-curve`.
The incremental report is `build/jordan/concat-trace-costs.json`.

The whole-walk grid-refinement statement requires finite real coordinate sets
containing all source vertices. It asks for a grid-edge walk with the same
endpoints, contained in the original trace. Its proof is next.


### Whole-walk finite grid refinement

`finite-walk-grid-refinement` is proved. Given a valid rectilinear walk and
finite real coordinate sets containing its vertices, it constructs a walk
of grid edges with the same endpoints, contained in the original trace.
There is no constraint on the number of new edges.

Natural induction maintains a witness from the original start to the current
vertex. The base is the zero walk. The step uses the already-proved aligned
single-edge refinement, weakens its ambient set to the original trace, and
concatenates it to the previous witness. Endpoint, edge-predicate and ambient
containment are taken from their shared concatenation laws. The proof does
not unfold the piecewise concatenation graph or repeat coordinate refinement.

The endpoint operators are kept folded across the induction binders. The
base case explicitly identifies graphApply(W1,0) with walkStartC(W), avoiding
an accidental mismatch between the shared definition and its expanded value.

Incremental cost: **15,195 exported / 22,197 generated steps**,
**197,427 bytes**. From bare axioms the certificate contains 1,069,842
steps, including all required library preparation.

The proof passes fresh-axiom and saved-state independent checking, and saved
result reuse exports four steps. This is an incremental extension of the
previous checks; the full regression command was not repeated. There are now
371 implemented, checked topology proofs and 372 challenge definitions.
Only `jordan-curve` remains unimplemented in the current challenge catalog;
further planar-combinatorial challenges still need to be stated and proved.
See `build/jordan/whole-grid-costs.json` for this increment.


### Coordinate grids from finite point sets

`coordinateGridC(S)` is the pair of images of S under realPart and imagPart.
Its coordinate sets contain only reals unconditionally; finite S gives finite
coordinate sets. Every complex member of S is a vertex of this grid.
This construction can be shared by several walks by collecting their vertices
into one finite set, instead of choosing a mesh independently for each walk.

| Result | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Finite point sets span finite grids | 64 | 195 | 844 |
| Grid coordinates are real | 2,504 | 3,697 | 31,156 |
| Source complex points are grid vertices | 1,262 | 2,037 | 15,686 |

The increment is 3,830 exported / 5,929 generated steps,
47,686 bytes. The finite-image library theorem is already prepared.

All three proofs pass independent checking from fresh axioms and saved theory,
and four-step saved-result reuse. There are 374 checked topology proofs and
375 definition checks. These tests extend the prior regression incrementally;
the full suite was not rerun. See `build/jordan/coordinate-grid-costs.json`.
Fresh-state setup explicitly proves the unary laws for both complex
projections, so the proofs do not depend on an earlier library call doing so.

Next prove finiteness of a valid walk's vertex image, and apply these laws to
that existing image; no second representation of its vertex set is needed.
Jordan remains unproved.


### Automatic grids for individual walks

A valid walk's existing vertex image is finite. The graph library now proves
`function(g) -> funImage(g) = image(domain(g), b. graphApply(g,b))`
(`fun_range_evaluation`), using the image-by-values and evaluation interfaces.
For walks, the domain is a natural successor; natural cardinality makes it
finite, and the finite-image theorem gives finite vertices.

`walk-coordinate-grid` applies the coordinate-grid laws to that vertex image
and supplies the universal grid-vertex premise. `walk-grid-refinement` then
specializes the whole-walk refinement theorem. Users no longer have to supply
a finite coordinate grid explicitly, and no duplicate vertex-set definition
has been introduced.

| Result | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Walk vertex image is finite | 4,750 | 6,782 | 59,822 |
| Walk vertices supply a finite real grid | 2,806 | 4,158 | 34,891 |
| Automatic grid refinement of a walk | 212 | 325 | 2,788 |

The increment costs 7,768 exported / 11,265 generated
steps, 97,501 bytes. It includes preparation of the new graph recipe.

All three proofs pass independent fresh-axiom and saved-state checks, with
four-step saved-result reuse. All 378 definition checks and 144 graph-library
checks pass. There are 377 checked topology proofs. These incremental tests
extend the previous checks; the full regression command was not repeated.
See `build/jordan/own-grid-costs.json` for the measured increment.

Next extend the construction to a common grid for finitely many walks, then
prove finite grid-path simplification and polygon separation. Jordan remains
unproved.


### Common grids for finite walk families

`walkFamilyVertices(F)` is the indexed union of the vertex images of the
members of F. A member's vertex image is included without needing validity.
If F is finite and all members are valid walks, this union is finite: its
family of vertex images is a finite image, each image is finite, and the
prepared finite-union-closure theorem gives the finite union.

`walk-family-grid-refinement` uses `coordinateGridC(walkFamilyVertices(F))`
for every member. Each member has a refinement on this one grid with its
original endpoints, contained in its own original trace. The statement is
pointwise existence for every member; it does not yet package the choices
into a new family function.

| Result | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Finite vertex union for a finite walk family | 6,897 | 9,874 | 87,328 |
| Member vertex images lie in family union | 1,405 | 2,093 | 17,044 |
| Common-grid refinement for finite walk families | 4,698 | 6,400 | 59,964 |

The increment is 13,000 exported / 18,367 generated steps,
164,336 certificate bytes. Existing algebra preparation is reused.

All three proofs pass independent checking from fresh axioms and saved theory,
with four-step reuse of saved results. All 381 definition checks pass. These
incremental checks extend the prior results to 380 checked topology proofs;
the full regression command was not repeated. Measurements are recorded in
`build/jordan/family-grid-costs.json`.

Next develop finite grid-path simplification and polygon separation. Common
grids let independently refined paths use the existing grid-edge intersection
classification. Jordan remains unproved.

## Interval slices of walks

`sliceWalk(W,(offset,count))` has normalized natural edge count `count`.
Its vertex at `k` is the original vertex at `toNat(offset) + k`.
The graph, length, evaluation and endpoint laws are unconditional; they do not
assert geometric validity when the selected indices exceed the original walk.
These laws provide the reindexing interface for later loop deletion.

| Challenge | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| slice-walk-graph | 356 | 511 | 4,774 |
| slice-walk-length-natural | 101 | 120 | 1,251 |
| slice-walk-value | 367 | 451 | 4,620 |
| slice-walk-endpoints | 2,926 | 4,771 | 36,530 |

The increment costs 3,750 exported steps and 5,853
generated steps. Direct kernel equality reduced the natural-length proof from
1,427 exported steps to 101, avoiding conditional predicate rewriting.
All four proofs passed independent checking from fresh axioms and incrementally
saved theory; loading each saved result takes four exported steps. All 385
definition checks pass. This extends the incremental record to 384 checked
proofs; the full topology suite has not been rerun for this additive milestone.
Costs are recorded in `build/jordan/slice-costs.json`.

Next are interval bounds, preservation of validity and edge predicates, and
trace inclusion. These will allow repeated-vertex segments to be deleted by
concatenating a prefix slice with a suffix slice. Jordan remains unproved.

## Geometry of interval slices

Write `a = toNat(offset)`, `m = toNat(count)`, and let `n` be the original
walk length. Under `a + m ∈ succ(n)`, a slice of a valid walk is valid,
its trace is a subset of the original trace, and it stays in every ambient
set that contains the original walk. The edge transport law preserves an
arbitrary predicate of endpoint pairs; in particular it preserves membership
in the same coordinate grid. Zero-length slices are covered as well.

The index work is separate: `sum-index-strict` translates strict indices,
and `natural-interval-inclusion` turns the endpoint bound into inclusions
of both the strict and closed index domains. `slice-walk-edges` uses these
inclusions and successor translation. `slice-walk-range` uses closed index
inclusion and the graph evaluation interface. Validity composes these results
with the existing graph law. Trace inclusion uses edge containment and the
new reusable `walk-vertex-in-trace` theorem; it does not unfold the union of
all edges again.

| Challenge | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| sum-index-strict | 2,779 | 4,249 | 34,179 |
| natural-interval-inclusion | 6,281 | 8,726 | 78,463 |
| slice-walk-edges | 5,817 | 9,258 | 73,861 |
| slice-walk-range | 3,798 | 5,558 | 48,142 |
| slice-walk-valid | 3,754 | 5,008 | 47,216 |
| walk-vertex-in-trace | 3,670 | 5,509 | 46,081 |
| slice-walk-trace-subset | 3,029 | 4,471 | 37,581 |
| slice-walk-in | 1,884 | 2,730 | 23,043 |

These eight additions cost 31,012 exported kernel steps,
45,509 generated steps, and 388,566 certificate bytes
on top of the preceding slice-interface state. Dependencies prepared during
this increment are included. Every result passed independent replay from
fresh axioms and saved theory, with four-step reuse. There are 392 proved
topology challenges and 393 definition challenges. Incremental measurements
are in `build/jordan/slice-geometry-costs.json`.

The next geometric step is deletion of a repeated-vertex interval. If vertices
`i` and `j` agree and `i < j ≤ n`, concatenate the slices `(0,i)` and
`(j,n-j)`. The slice and concatenation interfaces supply validity, endpoints,
edge predicates and trace containment. Remaining arithmetic establishes the
shorter length; a minimal-length witness then supplies a simple path. Closed
polygons need a separate cyclic formulation rather than applying injectivity
to equal first and last vertices. Jordan is still not proved.

## Deleting a repeated-vertex interval

`eraseWalkLoop(W,(i,j))` concatenates the prefix slice `(0,i)` with the
suffix slice `(j,n-j)`, where `n` is the original edge count.
For a valid walk, `i ∈ j`, `j ∈ succ(n)`, and equal vertex values at `i,j`,
`erase-walk-loop` proves that this construction:

- is a valid walk inside the original trace;
- has the same first and last vertices;
- has an edge count belonging to `n`, hence a strictly smaller natural length.

`walk-gap-indices` isolates the finite-ordinal/integer arithmetic. A shared
integer recipe proves `j + (n-j) = toInt(n)`; natural normalization then
removes `toInt`. The geometry proof composes slice and concatenation laws,
without opening the original vertex graph or its union of edge traces.

| Challenge | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| walk-gap-indices | 3,010 | 4,436 | 37,569 |
| erase-walk-loop | 8,136 | 12,775 | 103,764 |

Together these add 11,146 exported steps, 17,211
generated steps, and 141,333 certificate bytes. Both passed fresh
axiom builds, independent replay, saved-state builds and four-step reuse.
All 395 definition checks pass. The incremental report is
`build/jordan/loop-deletion-costs.json` (394 proved topology challenges).

The remaining path-simplification work is preservation of an arbitrary edge
predicate by this deletion, followed by a minimum-length witness argument.
That predicate will keep a walk in its chosen grid. Vertex simplicity alone
is not geometric simplicity for unrestricted rectilinear edges: the grid
intersection results are also needed to exclude crossings between edges.

The complete topology regression was rerun through all 392 pre-deletion
challenges: incremental construction, fresh-axiom construction, independent
checking, and four-step saved-result reuse all passed. The resulting
`build/jordan/proofs/costs.json` agrees exactly with the accumulated baseline:
1,327,484 exported topology steps, 1,923,425 generated steps, and 16,830,819
certificate bytes. Separately prepared algebra contributes 1,002,928 exported
steps. The two loop-deletion challenges were then checked incrementally and
from fresh axioms; the full suite was not rerun solely for those additions.

## Vertex-simple reductions and grid refinements

`vertexSimpleWalkC(W)` means that `W` is valid and no ordered pair of
indices `i < j ≤ length(W)` has equal vertex values. The index pair is
quantified together, rather than using nested identical quantifiers.
`erase-walk-loop-edges` preserves any edge predicate during deletion, with
only natural-length, index-bound and repeated-vertex hypotheses; it does not
need geometric validity.

`walk-simple-reduction` starts from a valid walk and an arbitrary edge
predicate. Its witness is vertex-simple, preserves the endpoints and edge
predicate, and stays in the original trace. The proof uses `membershipMinimum`
on the predicate “there is a candidate walk of this length.” It does not
collect all walks into a set. The selected candidate cannot repeat a vertex:
loop deletion would produce another candidate whose length belongs to the
chosen length, contradicting minimality.

`walk-simple-grid-refinement` first uses the existing coordinate-grid
refinement and then the new reduction. Trace containment and endpoint
preservation compose, while the grid-edge predicate is retained directly.
This separates geometric refinement from combinatorial simplification.

| Challenge | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| erase-walk-loop-edges | 4,736 | 8,560 | 60,040 |
| walk-simple-reduction | 8,921 | 12,798 | 115,132 |
| walk-simple-grid-refinement | 4,513 | 6,191 | 57,177 |

The increment is 18,170 exported steps, 27,549
generated steps and 232,349 certificate bytes, including newly needed
shared lemmas. All three passed independent replay from fresh axioms and saved
theory, with four-step reuse. All 398 definition checks pass. There are 397
proved topology challenges. The latest full-suite checkpoint remains 392;
these additions and the preceding two deletion challenges were checked
incrementally and from fresh axioms. Costs are in
`build/jordan/simple-walk-costs.json`.

Next establish the injective-index interface of vertex simplicity and combine
it with the grid-edge intersection classification. Then construct an injective
continuous parametrization of a nontrivial simple grid walk. Equal endpoints
produce a zero-edge simple reduction, so arcs need distinct endpoints; simple
closed polygons require a separate cyclic statement.

## Simple grid walks: vertex injectivity and separated edges

`vertex-simple-injective` exposes the usual injectivity consequence of the
ordered no-repetition definition: two indices in the vertex domain with equal
values must be equal. Ordinal comparison supplies the two possible strict
orders and the equality case.

`grid-edges-disjoint-endpoints` is independent of walks. Two edges in a common
grid with disjoint endpoint sets have disjoint traces. It reuses the existing
grid intersection classification, excluding both matching-edge cases and the
common-endpoint case.

`simple-grid-disjoint-edges` combines these interfaces. For two edge indices
`i,j` of a vertex-simple grid walk, assume the sets `{i,natSucc(i)}` and
`{j,natSucc(j)}` are disjoint. Their endpoint value sets are disjoint by vertex
injectivity, hence their axis traces are disjoint. The proof checks the four
endpoint combinations without repeating coordinate geometry.

| Challenge | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| vertex-simple-injective | 3,123 | 4,508 | 40,050 |
| grid-edges-disjoint-endpoints | 3,312 | 4,598 | 42,334 |
| simple-grid-disjoint-edges | 9,686 | 16,030 | 125,158 |

The increment costs 16,121 exported steps, 25,136
generated steps and 207,542 certificate bytes. All three passed fresh
and incremental independent replay, with four-step saved-theorem reuse. The
catalog now has 400 proved topology challenges and 401 checked definitions.
The last full-suite run covered 392 results; subsequent additions were checked
fresh and incrementally. Measurements are in
`build/jordan/simple-grid-intersection-costs.json`.

The adjacent-edge case remains: consecutive edges should meet exactly at their
shared vertex. Also package the finite-index arithmetic that gives disjoint
endpoint sets for nonadjacent ordered indices. Together these will supply the
intersection control needed for an injective continuous parametrization.

## Adjacent and nonadjacent edge intersections

`grid-edge-endpoints` packages actual endpoint membership, removing the
`toCpx` normalization from the general axis-trace endpoint law.
`grid-edges-shared-endpoint` proves that grid edges `(p,q)` and `(q,r)` with
`p != r` have intersection exactly `{q}`. The matching and reversed cases of
the grid intersection classification contradict `p != r`; the remaining
endpoint alternatives force the common point to equal `q`.

`separated-successor-pairs` proves the index fact that `succ(i) ∈ j` makes
`{i,succ(i)}` and `{j,succ(j)}` disjoint for natural indices.
`simple-grid-nonadjacent-edges` combines it with the previous disjoint-index
result. For a vertex-simple grid walk, edges with `natSucc(i) ∈ j` have
disjoint traces (both indices are assumed to be edge indices).

`simple-grid-adjacent-edges` proves that edges at `i` and `natSucc(i)` meet
exactly at the intervening vertex, when both are edge indices. Simplicity
excludes equality of the two outer vertices, allowing the generic
shared-endpoint theorem to apply. These statements provide the two edge
intersection cases needed for a simple-walk parametrization.

| Challenge | Exported steps | Generated steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| grid-edge-endpoints | 990 | 1,356 | 12,308 |
| grid-edges-shared-endpoint | 4,306 | 5,990 | 54,584 |
| separated-successor-pairs | 4,199 | 5,903 | 53,211 |
| simple-grid-nonadjacent-edges | 4,149 | 5,867 | 51,636 |
| simple-grid-adjacent-edges | 6,735 | 9,715 | 85,151 |

These five additions cost 20,379 exported steps,
28,831 generated steps and 256,890 certificate bytes.
All passed independent replay from fresh axioms and saved theory, with
four-step saved-result reuse. All 406 definition checks pass; 405 topology
challenges are proved. The latest full-suite checkpoint remains 392, with
later additions checked incrementally and fresh. Measurements are in
`build/jordan/adjacent-edge-costs.json`.

For parametrization, reuse the existing binary curve concatenation (which
traverses each input on half the parameter interval). Prove injectivity of
concatenation when the two images meet only at their common endpoint, then
inductively construct an arc for a nontrivial simple grid walk. This avoids
introducing a separate integer-part or piecewise-time evaluator. Exact trace
coverage, not just containment, will be needed for the induction's intersection
premise. Zero-edge walks and cyclic polygons remain separate cases.


### Injective curve concatenation

`arcC(F)` means global continuity from the reals to the complex plane together
with injectivity on the unit interval. `concat-injective` requires injectivity
of both inputs, matching endpoints, and containment of their image intersection
in the singleton joined endpoint. It does not require continuity. `arc-concat`
combines it with the existing continuity theorem.

The reusable `curve-join-parameters` lemma says that equal values on different
input curves force their parameters to be 1 and 0. `concat-parameter-recovery`
provides the two inverse affine parameter identities. The concatenation proof
splits the two parameters at the midpoint, uses injectivity within one half,
and uses the shared endpoint lemma across halves.

| concat-parameter-recovery | 869 | 1,293 | 11,061 |
| curve-join-parameters | 4,651 | 7,399 | 58,626 |
| concat-injective | 9,065 | 15,493 | 119,442 |
| arc-concat | 393 | 537 | 5,004 |

These additions cost 14,978 exported steps, 24,722
generated steps and 194,133 certificate bytes. Each passes from fresh
axioms and saved theory, independent checking, and four-step saved-result reuse.
The catalog now has 409 implemented proofs and 410 definition challenges; all
definition checks pass. The full-suite checkpoint remains 392, with subsequent
additions tested separately. Costs: `build/jordan/arc-concat-costs.json`.

Compared with duplicating the endpoint argument in the two cross-half cases,
the shared lemma adds 179 exported steps across the incremental batch but saves
113 generated steps. A fresh build of the final theorem saves 1,080 exported
steps (594,579 instead of 595,659). The lemma is retained for later arc work.

Next prove that nondegenerate axis segments are arcs and construct an arc
with exactly the trace of a nontrivial simple grid walk. The prefix/last-edge
intersection and the cyclic polygon case still need proofs. Jordan remains
unproved.


### Straight segment arcs and reversal

`segment-parameter-recovery` proves the inverse affine formula for every real
parameter when the endpoints satisfy `a < b`. `segment-parameter-injective`
uses that formula to prove injectivity on the whole real carrier, not just the
unit interval. The horizontal and vertical arc proofs project equal complex
values onto the varying coordinate, apply scalar injectivity, and combine the
result with the previously proved continuity theorem. Both use the same C
proof routine. No cut-level arithmetic or extra axioms are needed.

`arc-reversed` preserves an arbitrary arc: the parameter reversal maps the unit
interval into itself and its involution law cancels equal reversed parameters.
Thus increasing coordinate segments and their reversals supply both directed
orientations. The coordinate-segment arc challenges themselves currently retain
the strict increasing-endpoint hypothesis; they do not assert that the
original decreasing-segment graph is the reversed increasing graph.

| segment-parameter-recovery | 1,295 | 1,843 | 16,512 |
| segment-parameter-injective | 2,120 | 3,357 | 26,643 |
| horizontal-segment-arc | 3,162 | 4,816 | 40,274 |
| vertical-segment-arc | 3,146 | 4,800 | 40,056 |
| arc-reversed | 2,970 | 4,150 | 37,869 |

The five additions use 12,693 exported steps, 18,966
generated steps, and 161,354 certificate bytes, beyond the saved
409-result topology state. All passed fresh-axiom and incremental proving,
independent replay, and four-step saved-result reuse. All 415 definition checks
pass; the test registry matches all 414 implemented proofs. The full regression
checkpoint remains 392; subsequent additions have separate fresh/incremental
checks. Report: `build/jordan/segment-arc-costs.json`.

Next connect these segment arcs to the directed grid edges with exact endpoint
and image interfaces, then induct over a simple walk while maintaining exact
trace equality. The prefix-versus-last-edge intersection, cyclic polygon case,
and Jordan separation theorem are still outstanding.


### Directed grid edges are arcs

`grid-edge-arc` packages the exact interface needed by walk parametrization:
under `gridEdgeC((p,q), grid)`, the existing `axisCurveC(p,q)` is an arc,
its values at 0 and 1 are respectively `p` and `q`, and its image is exactly
`axisTraceC(p,q)`. No new curve representation is introduced.

The scalar injectivity theorem now also accepts either strict endpoint order.
For descending endpoints it uses the affine parameter reversal identity,
injectivity of the increasing segment, and the involution of parameter
reversal. Horizontal and vertical segments share one proof routine, with
ordered and either-order versions selecting the corresponding scalar lemma.
`grid-neighbor-separated` extracts the two possible strict coordinate orders
once. The grid-edge proof then selects the proper coordinate segment and
reuses existing endpoint and image interfaces.

| segment-parameter-injective-any-order | 2,833 | 3,966 | 36,030 |
| horizontal-segment-arc-any-order | 2,957 | 4,607 | 37,456 |
| vertical-segment-arc-any-order | 2,952 | 4,602 | 37,392 |
| grid-neighbor-separated | 486 | 560 | 6,161 |
| grid-edge-arc | 3,994 | 5,419 | 50,478 |

These five additions cost 13,222 exported steps,
19,154 generated steps and 167,517 certificate bytes.
All pass from fresh axioms and saved theory, independent replay, and four-step
saved-result reuse. Fresh testing found that arc-predicate transport needs the
real, complex, and unit-interval carrier constancy preparation; the proof now
requests it explicitly instead of relying on a developed state. The original
increasing horizontal/vertical arc proofs were also rechecked fresh after the
shared routine changed.

All 420 definition tests pass, and the registry matches 419 implemented
proofs. The full-suite checkpoint remains 392, with later additions checked
separately. Report: `build/jordan/grid-arc-costs.json`.

The next missing geometric step is the intersection of a simple walk's prefix
trace with its final edge. It must be exactly the shared vertex. With that
interface, arc concatenation can be used inductively while preserving exact
trace equality. The cyclic endpoint case and Jordan separation remain open.


### Prefix–next-edge intersection bound

`grid-edges-excluded-endpoint` says that if neither endpoint of the first grid
edge equals the second edge's far endpoint, their trace intersection is
contained in the singleton of the second edge's start. It handles both the
matching-edge and endpoint alternatives of the general intersection theorem.
`simple-grid-earlier-edge` supplies the exclusions from the walk's no-repeated-
vertices predicate whenever the first edge index lies below the second.
There is no adjacent/nonadjacent case split.

`simple-grid-prefix-intersection` lifts this to the whole prefix: if `j` is an
edge index of a simple grid walk `W=(n,F)`, then
`walkTraceC((j,F)) ∩ axisTraceC(F(j),F(natSucc(j))) ⊆ {F(j)}`.
The expression `(j,F)` is used only as a trace expression. It is not asserted
to be a valid walk with domain `natSucc(j)`; the full walk supplies all validity
and injectivity facts. This avoids constructing restricted graphs for prefixes.
The trace's initial singleton is handled separately when `j=0`; otherwise it
is contained in edge zero. Every indexed edge uses the earlier-edge lemma.

Containment, rather than equality, is precisely the hypothesis required by
`arc-concat`. Once the prefix arc is built, its endpoint guarantees also give
membership of the shared vertex, without a separate prefix endpoint proof.

| grid-edges-excluded-endpoint | 3,875 | 5,605 | 49,183 |
| simple-grid-earlier-edge | 6,950 | 10,506 | 87,888 |
| simple-grid-prefix-intersection | 9,059 | 12,189 | 114,444 |

The three additions cost 19,884 exported steps,
28,300 generated steps and 251,515 certificate bytes.
Each passes from fresh axioms and saved theory, independent checking, and
four-step saved-result reuse. All 423 definition checks pass; 422 proof names
match the test registry. The full-suite checkpoint remains 392, with subsequent
additions checked separately. Report: `build/jordan/prefix-arc-costs.json`.

Next prove the successor formula for the raw prefix trace using indexed union
on an inserted point, then inductively produce an arc with the exact prefix
trace and endpoints. The nontrivial prefix starts at one edge; zero edges
remain a singleton rather than an arc. Cyclic polygons and Jordan separation
remain outstanding.


### Prefix trace recursion and exact arc extension

`prefix-trace-zero` identifies the zero-edge trace with its initial singleton.
`prefix-trace-successor` adds exactly the final axis edge to the old trace.
These statements need no graph-validity assumptions; only the successor
statement assumes that its index is natural. The proof applies indexed-union
insertion by kernel equality, retains `toNat(n)` until the edge endpoints,
and normalizes only those endpoints using the naturalness hypothesis.

This replaced an initial binder-transport proof. From the same preceding
state, the successor result fell from 7,036 exported / 10,471 generated steps
to 4,441 / 6,300; the zero result fell from 5,255 / 7,418 to 2,800 / 4,297.
No change to the general FOL evaluator was retained.

The definition `walkArcC(F,W)` packages `arcC(F)`, equality of the two endpoints
with `walkStartC(W)` and `walkEndC(W)`, and exact image equality with
`walkTraceC(W)`. It deliberately does not assert that `W` is a valid walk:
raw prefixes retain the original full vertex graph.

`grid-edge-prefix-arc` supplies the one-edge base for any vertex graph whose
values at 0 and 1 form a grid edge. `simple-grid-prefix-arc-step` concatenates
an exact prefix arc with the next axis edge of a simple grid walk. The proof
uses the prefix intersection bound, arc concatenation, and the stored image
and endpoint interfaces. It preserves the entire `walkArcC` package.

| prefix-trace-zero | 2,800 | 4,297 | 34,356 |
| prefix-trace-successor | 4,441 | 6,300 | 55,370 |
| grid-edge-prefix-arc | 4,576 | 6,633 | 57,208 |
| simple-grid-prefix-arc-step | 7,086 | 9,307 | 89,871 |

The four results cost 18,903 exported steps,
26,537 generated steps and 236,805 certificate bytes.
All pass fresh and incremental proving, independent checking, and four-step
saved-result reuse. All 427 definition checks pass; the registry matches
426 implemented proofs. The full-suite checkpoint remains 392, with later
additions checked separately. Report: `build/jordan/prefix-step-costs.json`.

The base and extension are ready; the bounded natural-induction wrapper
asserting existence of an exact arc for every nonzero simple grid prefix
is still to be proved. Cyclic polygons and Jordan separation remain open.

### Exact arcs for simple walks and rectilinear reachability

The bounded natural-induction wrapper is now proved as
`simple-grid-walk-arc`. Its invariant asserts existence of an exact
`walkArcC` parametrization for each nonzero prefix up to the full length.
Zero is vacuous, the first edge uses the stored base theorem, and every
later edge uses the stored extension theorem. At the final length, the
start, end and trace interfaces identify the projection-built prefix with
the original walk without assuming pair eta.

`walk-arc-path` transfers exact trace containment to path containment.
`walk-distinct-endpoints-nonzero` rules out a zero-length walk from distinct
endpoints, even without a validity premise. `arcJoinedC((p,q),S)` means
that a path in S is also an arc and has endpoints p and q.
`rectilinear-joined-arc` refines a joining walk to a simple grid walk,
applies the arc-existence theorem, and transports its endpoints and ambient
containment. Grid-edge binders and the path/arc interfaces remain folded
throughout this transfer.

The four results add 16,373 exported / 23,811 generated kernel steps and
209,393 certificate bytes. Each passed fresh-from-axioms and incremental
proving, independent checking, and four-step saved-result reuse.
All 431 definition challenges pass, and the proof registry matches 430
implemented results. The full-suite checkpoint remains 392; subsequent
additions were checked individually.
Report: `build/jordan/arc-connections-costs.json`.

Cyclic simple polygons and Jordan separation remain unproved.

### Arc joining in open sets

`open-connected-arc-joined` and `open-path-joined-arc` compose the stored
rectilinear reachability and arc-existence interfaces. The former requires
both points to belong to the open connected ambient set; both require the
endpoints to be distinct. Their incremental costs are 136 and 119 exported
steps, with no reopening of the refinement or parametrization witnesses.

`arc-joined-subset` and `arc-joined-symmetric` provide the reusable
containment and reversal laws (1,696 and 2,199 exported steps). Reversal
reuses path reversal, arc reversal, and endpoint exchange.

Fresh proving exposed a definition-order issue in integer normalization:
a cached closure equation could end at an explicit unary application while
its caller expected the equivalent bare unary operation. The normalization
interface now adjusts both endpoints to the caller's exact nodes when
necessary. The fresh open-connected arc proof exercises this regression;
standalone integer nonnegativity, positive-part addition and minimum
associativity also passed independent checking.

The four additions cost 4,150 exported / 6,001 generated steps and 52,084
certificate bytes. Each passed fresh/incremental proving, independent
checking and four-step saved-result reuse. All 435 definition challenges
pass; the registry contains 434 implemented proofs. The full-suite
checkpoint remains 392, with later additions checked individually.
Report: `build/jordan/open-arcs-costs.json`.

Next is the cyclic polygon case, followed by separation.

### Joining two arcs into a simple closed curve

`curve-cycle-parameters` assumes two curves injective on [0,1], with the
end of the first equal to the start of the second and the start of the
first equal to the end of the second. If their image intersection is
contained in these two endpoints, equal values come from parameter pairs
(1,0) or (0,1). This is independent of continuity and affine parametrization.

`half-unit-bounds` gives closed-unit membership and inequality with 1 for
a parameter in [0,1). `concat-cycle-injective` applies the cross-curve
lemma to prove concatenation injective on that half-open interval.
The usual join identifies the parameters at the midpoint; the closing
join would force a parameter to be 1 and is excluded.

The affine case analysis shares one routine with the existing
`concat-injective` proof. Its original incremental cost is unchanged:
9,065 exported / 15,493 generated steps. Both original open-arc results
also passed fresh regression checks.

`arc-cycle` combines the injectivity lemma with stored continuity and
endpoint formulas to prove `simpleClosedCurve(concatCurve(F,G))`.
It costs 839 exported steps beyond those dependencies. The half-open
interval remains a named constant during binder matching; no expansion
of its selection body is needed in this final interface conversion.

The four results add 20,135 exported / 32,920 generated kernel steps and
261,036 certificate bytes. All passed fresh/incremental proving,
independent checking and four-step saved-result reuse. All 439 definition
challenges pass, with 438 implemented proofs in the registry.
The full-suite checkpoint remains 392; subsequent additions were checked
individually. Report: `build/jordan/cyclic-arcs-costs.json`.

This is a general two-arc assembly theorem. A simple cyclic grid walk must
still be split into pieces satisfying its intersection hypotheses.
Neither polygon separation nor Jordan separation is claimed yet.

### Grid walk intersection with its closing edge

`grid-edges-distinct-intersection` extracts an endpoint bound from the
grid-edge classification when the edges have neither matching nor reversed
endpoints. `simple-grid-closing-edge-intersection` supplies this condition
for any edge of a vertex-simple grid walk against the edge joining its last
vertex back to its first. The walk has at least two edges, expressed as
`1 ∈ p0(W)`.

For the first orientation, vertex injectivity would identify an earlier
index with the final index. For the reversed orientation it would identify
the earlier index with zero and its successor with the final index, forcing
length one. Both contradict the index hypotheses. The proof reuses
`vertex-simple-injective` and set-membership irreflexivity.

`simple-grid-closing-intersection` extends the bound to the whole trace
using its singleton-plus-indexed-union formula. The singleton is already a
closing endpoint; every indexed edge uses the preceding result. No new
induction is needed. The start endpoint is kept as `walkStartC`; its unary
law is established once for matching explicit applications with the bare
named operation.

The three results add 14,239 exported / 21,019 generated steps and 178,896
certificate bytes. Each passed fresh/incremental proving, independent
checking and four-step saved-result reuse. All 442 definition challenges
pass; 441 implemented proofs match the test registry. The full-suite
checkpoint remains 392, with subsequent additions checked individually.
Report: `build/jordan/closing-grid-costs.json`.

The next assembly step combines the simple walk's exact arc with the closing
grid edge and applies `arc-cycle`. The intended polygon representation
keeps the closing edge separate, avoiding a repeated final vertex and a
restricted replacement graph. Polygon separation remains open.

### Grid polygon parametrization and its set interface

`gridPolygonC(W,G)` says that W is a vertex-simple walk, every edge is a
G-grid edge, its endpoint-to-start pair is a G-grid edge, and
`1 ∈ p0(W)`. The vertex graph retains no duplicate closing vertex.
`polygonTraceC(W)` is the union of the open walk trace and that closing
axis segment. Both are definition-only constructions in `definitions/grid.c`.

`grid-polygon-intersection` translates the earlier closing-edge bound
from the final raw vertex index to the named `walkEndC` interface.
The naturalness premise justifies this normalization. Named intersection
and endpoint interfaces remain folded during conditional transport.

`grid-polygon-curve` chooses the exact simple-walk arc, obtains the
closing grid-edge arc, and applies `arc-cycle`. It retains exact image
equality with `polygonTraceC(W)`; it is not merely containment.
The bound on the walk length rules out the zero-edge case before requesting
its arc. Compactness and openness of the complement then follow from the
stored continuous-curve theorems by transport of this image equality.

The four results add 14,950 exported / 20,711 generated steps and 186,907
certificate bytes. Each passed fresh/incremental proving, independent
checking and four-step saved-result reuse. All 446 definition challenges
pass; the registry has 445 implemented proofs. The full-suite checkpoint
remains 392, with later additions checked individually.
Report: `build/jordan/polygon-costs.json`.

Polygon separation is still open: the open complement has not yet been
proved to have exactly two components.

### Coordinate lines and grid-cell interiors

`gridLinesC(G)` is the set of complex points whose real or imaginary
coordinate belongs to the corresponding coordinate set of G.
`openRectangleC(A,B)` uses A and B as the pairs of strict horizontal and
vertical bounds. `gridCellC((A,B),G)` says each pair consists of consecutive,
increasing coordinates in the appropriate part of G. These local
definitions and results do not require the coordinate sets to be finite.

The two membership interfaces are cached as proof recipes.
`grid-edge-trace-lines` uses the stored fixed-coordinate theorem and
the edge's orientation to put its whole trace on the grid lines.
`grid-cell-lines-disjoint` uses the two consecutive-coordinate predicates
directly: a point strictly inside both intervals has neither grid
coordinate. `grid-cell-edge-disjoint` combines these two results.

All five additions pass fresh/incremental proving, independent checking,
and four-step saved-result reuse. They cost 11,525 exported / 17,138
generated steps and 143,884 certificate bytes. All 451 definition
challenges pass and 450 proofs match the registry. The full-suite
checkpoint remains 392; later additions have individual checks.
Report: `build/jordan/cells-costs.json`.

Openness and connectedness of these rectangles, coverage including
unbounded grid regions, and adjacency across unused edges still need to be
established. The cell-edge disjointness theorem alone does not prove
polygon separation.

## Polygon traces avoid open grid cells

The walk-trace theorem uses the singleton-plus-indexed-union definition of
the trace, the start vertex, and the individual edge containment theorem.
It needs a natural length, not a full walk-validity proof or an induction.
The polygon result combines this with containment of the closing edge.
Cell–polygon disjointness then applies the reusable set lemma
`disjoint(A,B) && subset(C,B) -> disjoint(A,C)`. The same lemma reduces
the earlier cell–edge proof by 60 exported steps.

The four new results add 9,423 exported / 12,690 generated steps and
117,045 certificate bytes. Including the earlier proof's reduction, the
increment is 9,363 exported / 12,668 generated steps and 116,131 bytes.
Each result passes fresh-axiom generation, incremental saved-theory generation,
independent checking, and four-step reuse of the saved theorem. There are
454 implemented proofs and 455 definition challenges. The full-suite
checkpoint remains 392; subsequent milestones were checked individually.

The next geometric work is rectangle openness and connectedness, followed by
component adjacency across unused edges, including unbounded exterior regions.
These containment lemmas do not yet prove polygon separation or Jordan.

## Open rectangles

`open-rectangle-open` proves openness from the minimum of the four positive
coordinate gaps, using the existing ball-coordinate and strict-order lemmas.
It does not assume ordered endpoints or nonemptiness.

The incremental cost is 9,501 exported / 13,357 generated
steps and 122,429 bytes. Fresh-axiom and incremental certificates pass
independent checking; saved-result reuse exports four steps. All 456 definition
challenges pass and 455 implemented proofs match the test registry. The full-suite
checkpoint remains 392; later results have individual fresh/incremental checks.

## Rectangle paths and connectedness

A shared coordinate-membership lemma reduces complex-pair membership to
four real inequalities. `interval-strict-bounds` proves containment for
horizontal and vertical segments; their existing continuity theorems then
give paths. Two points join through `(re(q),im(p))`, whose membership follows
by taking one coordinate bound from each endpoint. Existing endpoint and
path-transitivity lemmas assemble the route. Universal closure gives path
connectedness, and the general path-connected-implies-connected theorem
finishes the result. None of these statements requires nonemptiness.

The nine separately saved results add 10,194 exported / 15,006
generated steps and 127,397 certificate bytes. Generating only the final
connectedness challenge from the preceding saved theory exported 6,966 steps
in the debug measurement: that certificate omits intermediate facts retained
by the separate library challenges. These are different measurement scopes.

All nine results pass fresh-axiom generation, incremental generation,
independent checking and four-step saved-result reuse. All 465 definition
challenges pass; 464 implemented proofs match the test registry. The full-suite
checkpoint remains 392; subsequent additions were checked individually.

Next place cell interiors in complement components and handle adjacency
across unused edges. Nonemptiness of a genuine consecutive-coordinate cell
and the unbounded exterior still need their geometric lemmas. Jordan
separation is not yet proved.

## Grid-cell component assignment and nonemptiness

The general `path-connected-subset-component` lemma puts any path-connected
subset into the ambient path component of any chosen point of the subset.
Unlike the earlier connected-subset result, it needs no openness assumption
on the ambient set. Its proof directly uses path joining and enlargement.

Cell–polygon disjointness and complex typing give containment in the plane
complement. Combining that with rectangle path connectedness gives the
component assignment in 216 exported steps. This statement takes a cell
point as a parameter; it does not introduce another chosen-point definition.

`rectangle-nonempty` uses rational density independently in the two strict
coordinate intervals and the complex-pair membership lemma. The definition
of consecutive grid coordinates then yields `grid-cell-nonempty`. No numeric
midpoint calculation is needed.

These five results add 8,412 exported / 12,473 generated
steps and 104,167 certificate bytes. Fresh and incremental generation,
independent checking, and four-step saved-result reuse pass for every result.
All 470 definition challenges pass and 469 proofs match the test registry.
The full-suite checkpoint remains 392; later milestones were checked individually.

Next establish component adjacency across unused grid edges and account for
unbounded exterior regions. These cell results do not yet establish that
there are exactly two components.

## Closure as the local crossing interface

`closureC(A)` consists of complex points whose every positive real-radius
ball meets A. It is defined in the general plane-topology module; its
proofs live in `prover/topology/closure.inc`. Plane sets lie in their closure,
and closure is monotone. The path-connected-subset component lemma also
lives in that general module now, rather than among the grid proofs.

`closure-component` states that if U is open, A is a path-connected subset
of U, and p belongs to both U and the closure of A, then A lies in the
path component of p in U. An ambient ball around p meets A at q; the ball
joins p to q, and path connectedness joins q to all of A. Existing component
equality transports the resulting inclusion. No boundary regularity of A
is assumed.

The three results add 11,588 exported / 15,510 generated
steps and 144,757 bytes. Each passes fresh and incremental generation,
independent checking and four-step saved-result reuse. All 473 definition
challenges pass and 472 implemented proofs match the registry. The full-suite
checkpoint remains 392; later results have individual checks.

This supplies the topological part of crossing an unused grid edge. The
geometric task remains: show an interior point of the common side belongs
to both cell closures. One route is to approximate each coordinate inside
its open interval while staying in a given ball, using strict bounds and
rational density. The common point, if outside the polygon, then connects
both interiors by `closure-component`. Unbounded exterior regions and
exactly-two-component separation remain to be established.

## Closed rectangle points are approachable from inside

`interval-interior-approximation` assumes a<b, a<=p<=b and r>0. It
produces a real t strictly between a and b with |t-p|<r. The proof
uses rational density between `max(a,p-r)` and `min(b,p+r)`; strict-order
lemmas prove that this interval is nonempty. Normalizing the witness
provides real typing without extra endpoint assumptions. No endpoint
case split or explicit midpoint arithmetic is needed.

`rectangle-closure-point` applies this result in both coordinates and
combines the approximants with the complex-pair rectangle and ball
membership lemmas. Every complex point in the closed coordinate bounds
of a nondegenerate rectangle therefore lies in its metric closure,
including side points and corners.

The two separately saved results add 9,374 exported / 12,163
generated steps and 119,844 certificate bytes. Each passes fresh-axiom
and incremental generation, independent checking, and four-step saved reuse.
All 475 definition challenges pass and 474 proofs match the registry. The
full-suite checkpoint remains 392, with subsequent additions checked individually.

Next combine the rectangle closure theorem with `closure-component` for
a point on a common side that remains in the polygon complement. The
unused-edge combinatorics, exterior regions and exactly-two-component
separation remain unfinished.

## Connecting cells through a common boundary point

`closedRectangleC` packages the four weak coordinate bounds, restricted
to complex points. For strictly ordered endpoints it lies in the closure
of the corresponding open rectangle. A consecutive grid cell satisfies
these endpoint assumptions by definition.

`grid-cell-boundary-component` combines this inclusion with the open polygon
complement and the earlier closure/component lemma. A point of the closed
cell which is outside the polygon has the entire cell interior in its
complement component. This also covers corners. Applying the result twice
and taking a union proves `grid-cells-common-boundary-component`: both
interiors lie in the component of a shared closed-cell point outside the
polygon. No second coordinate approximation or path construction is needed.

The four results add 4,997 exported / 7,394 generated
steps and 62,053 bytes. The final two-cell application costs only
498 exported steps once the preceding results are saved. Fresh-axiom and
incremental generation, independent checking and four-step saved reuse
pass for all four. All 479 definition challenges pass and 478 implemented
proofs match the registry. The full-suite checkpoint remains 392; later
milestones have individual checks.

Next: establish avoidance at an interior point of an unused edge. The
existing distinct-edge intersection bound should imply that an interior
point of a grid edge can lie on another grid edge only when their endpoints
agree up to reversal. Apply this over the walk edges and closing edge, then
construct a common-side witness using density. The shared-point component
criterion above supplies the topological conclusion. Exterior regions and
exactly-two-component separation remain unproved.

## Edge interiors and omitted edges

`edgeInteriorC(E)` removes both endpoint values from the axis trace of E.
`sameEdgeC(E,F)` compares the two endpoint projections, allowing reversal;
it does not assume that the opaque pair operation is onto. Both are
definitions in the grid module, with no additional axioms.

The interior membership equation is a shared proof recipe. The existing
grid-vertex endpoint theorem proves that an edge interior contains no grid
vertex. The distinct-edge intersection theorem then proves that a grid
edge trace is disjoint from the interior of another edge when `sameEdgeC`
is false. The endpoint classification is reused without new coordinate
geometry. Reversed copies count as the same edge, so the disjointness
premise correctly excludes them.

The three results add 4,378 exported / 6,884 generated
steps and 53,769 bytes. Each passes fresh-axiom and incremental
generation, independent checking and four-step saved reuse. All 482
definition challenges pass and 481 proofs match the registry. The full-suite
checkpoint remains 392; later results have individual checks.

Next lift edge avoidance over a whole walk and its closing edge. Reuse
`walk-trace-containment` for the trace union rather than repeat indexed-union
bookkeeping: its start-point premise follows from the grid-vertex exclusion,
and its edge premises from the disjointness theorem above. An omitted-edge
predicate must check both the walk edges and the separately stored closing
edge, modulo reversal. The polygon-avoidance theorem and the final unused-side
crossing application are not yet proved.

## Polygon omission and local unused-edge crossing

`polygonOmitsEdgeC(W,E)` says that every open-walk edge differs from E
up to reversal, and the separately stored endpoint-to-start closing edge
also differs. The definition makes both checks explicitly; omitting the
closing-edge check would be insufficient.

`grid-polygon-omitted-edge` puts the polygon trace in the complement of
the omitted edge's interior. The starting vertex is excluded by the
grid-vertex lemma. Per-edge disjointness and the general plane-complement
subset lemma provide containment for all walk edges, and the existing
`walk-trace-containment` theorem lifts it to the complete walk. The closing
edge is handled separately and the two traces are united. No new walk
induction or indexed-union membership proof is required.

`omitted-edge-polygon-complement` gives the useful reverse containment:
the edge interior lies in the polygon complement. Consequently,
`grid-cells-unused-edge-component` places both cell interiors in the same
complement component whenever their closed cells share a point in that
unused edge interior. The point is an explicit premise, not an unproved
chosen witness.

The four separately saved results add 12,478 exported / 18,062
generated steps and 155,100 bytes. Fresh and incremental generation,
independent checking and four-step saved reuse pass for all four. All 486
definition challenges pass and 485 proofs match the registry. The full-suite
checkpoint remains 392; subsequent milestones have individual checks.

The remaining local geometric task is to construct the shared point for
a pair of adjacent cells and their common side. The finite adjacency and
parity argument, unbounded exterior, and passage from polygons to arbitrary
Jordan curves still remain.

## Interior points of coordinate sides

`horizontal-edge-interior-point` and `vertical-edge-interior-point` show
that a real coordinate strictly between two real endpoints gives a point
in the interior of their axis edge, at any fixed real coordinate. They
share one implementation. Segment coverage supplies trace membership;
coordinate projections and strict inequalities exclude equality with either
endpoint. A shared strict-order-excludes-equality recipe handles scalar
distinctness. The horizontal case also uses it to select the horizontal
branch of the axis-curve definition; the vertical branch follows from
equality of the fixed coordinates.

The two results add 8,204 exported / 13,014 generated
steps and 105,150 bytes. Both pass fresh and incremental generation,
independent checking, and four-step saved-result reuse. All 488 definition
challenges pass and 487 implemented proofs match the registry. The full-suite
checkpoint remains 392; subsequent milestones were checked individually.

These are the reusable geometric steps for constructing a common-side
witness. The existential construction is still to do: choose an intermediate
real coordinate by density, apply the appropriate lemma, and use the closed
rectangle bounds to put the point in both cells. Then the unused-edge crossing
theorem applies without an assumed boundary point.

## Constructing a common-side witness

For real a<b<c and d<e, the vertical-side theorem constructs a point in
both closed rectangles `[a,b] × [d,e]` and `[b,c] × [d,e]`, and in the
interior of the side from `(b,d)` to `(b,e)`. The horizontal theorem
interchanges the coordinate directions. The input packs `(a,(b,c))` in X
and `(d,e)` in Y. The conclusion existentially quantifies the complex
point and contains all three membership facts together.

Rational density gives an intermediate coordinate; `toReal` supplies its
real typing. The preceding edge-interior lemma proves side membership,
while weak coordinate bounds prove membership in both closed rectangles.
The two orientations share one implementation. The open and closed
rectangle pair-membership recipes now also share their coordinate proof.

The three results add 7,372 exported / 9,702 generated
steps and 92,093 bytes. Fresh and incremental certificates, independent
checking and four-step saved reuse pass for all three. The refactored open
rectangle coordinate theorem was separately checked from fresh axioms and
its archived incremental input; its cost remains 603 exported / 691 generated
steps. All 491 definition challenges pass and 490 proofs match the registry.
The full-suite checkpoint remains 392; later results have individual checks.

Next specialize these witnesses to consecutive-coordinate grid cells and
combine them with the unused-edge crossing theorem. The coordinate witness
is now proved, but the finite cell-adjacency formulation and global separation
argument remain unfinished.

## Crossing an omitted common side

The horizontal and vertical grid-cell crossing theorems now construct the
common-side point themselves. Their assumptions are three consecutive-coordinate
relations, a polygon on the same grid, and omission of the shared side. Their
conclusion supplies a point outside the polygon whose path component contains
both cell interiors. No boundary witness is assumed.

Both orientations share a proof implementation. It derives the cell and edge
predicates, applies the common-side witness theorem, and reuses the omitted-edge
component theorem. Endpoint containers are transported through their defining
equations: the proof does not assume that every object is a pair.

The two results add 6,289 exported / 8,685 generated kernel steps and 79,457
certificate bytes. Each passed incremental and fresh-axiom generation and
independent checking; saved-result reuse exports four steps. All 493 definition
challenges pass, and all 492 implemented proofs match the test registry. The
full-suite checkpoint remains 392; subsequent results were checked individually.

This completes the local crossing criterion. Finite cell adjacency and parity,
handling the unbounded exterior, polygon separation into exactly two components,
and passage to arbitrary simple closed curves remain to be proved.

## Identifying components along a cell chain

Two general lemmas now identify components without reopening their paths:

* `path-component-common-point`: membership of one point in both components
  implies equality of the components.
* `path-component-common-subset`: a nonempty set contained in both components
  implies equality of the components.

Both take the two component roots in X and the ambient set together with the
common point/subset in Y. Neither needs openness or grid assumptions. The first
uses the existing path-component equality theorem twice. The second chooses a
member of the common subset and invokes the first. This lets successive local
crossing witnesses be identified using their shared nonempty grid cell, without
repeating the geometric or path-concatenation proofs.

They add 3,509 exported / 5,346 generated kernel steps and 42,696 certificate
bytes to the preceding saved theory. Fresh and incremental certificates passed
independent checking, and saved-result reuse exports four steps. The registry
contains 494 implemented proofs; the definition catalog contains 495 challenges.
The full-suite checkpoint remains 392; later results are checked individually.

Finite adjacency chains and the global parity/separation argument remain to be
constructed. These component lemmas provide the shared-cell step for that work;
they do not yet establish a finite adjacency theorem or Jordan separation.

## Finite equality propagation

`finite-sequence-constant` proves that a sequence with equal consecutive values
up to a natural index n has equal values at zero and n. Its inputs are the
natural index X and the graph Y. The hypothesis universally quantifies the
indices in X; it does not require graph validity, since `graphApply` is total.

The proof uses weak natural induction on k with the bounded invariant
`k ∈ ordSucc(n) => f(0) = f(k)`. Ordinal successor comparison supplies k<n
in the successor case, and equality transitivity combines the induction
hypothesis with the next edge. This packages the induction needed to propagate
component labels along a finite cell chain, without geometry in the induction.
The component-label specialization is still to be done.

The incremental certificate adds 4,388 exported / 6,505 generated steps and
56,216 bytes. A fresh-axiom proof exports 53,852 steps including its arithmetic
and set-theory dependencies, without needing the topology library. Both were
independently checked; saved-result reuse exports four steps. All 496 definition
challenges pass and 495 implemented proofs match the test registry. The full
suite checkpoint remains 392; subsequent results have individual checks.

## Finite chains of path components

`finite-path-component-chain` specializes finite equality propagation to
components. X packs the natural length n and a sequence graph f; Y is the
ambient set. If f(k) and f(natSucc(k)) are path joined in Y for every k in n,
then the components of f(0) and f(n) in Y are equal. The zero-length case is
included, with no typing or openness assumption added.

The proof constructs a finite graph of labels `pathComponentC(f(k), Y)` on
ordSucc(n). The existing component-equality theorem supplies equality at each
edge, and `finite-sequence-constant` propagates it to the endpoints. Graph
application and the index bounds are handled once in this specialization;
there is no second induction or geometric unfolding.

The incremental cost is 4,157 exported / 5,927 generated kernel steps and
52,780 bytes. Fresh and incremental certificates pass independent checking;
saved-result reuse exports four steps. All 497 definition challenges pass,
and 496 implemented proofs match the registry. The full-suite checkpoint
remains 392; later results have individual fresh and incremental checks.

The remaining cell-chain work is to choose an interior representative for
each nonempty cell and derive the consecutive path-joining hypotheses from
local omitted-side crossings. Finite grid adjacency, parity, unbounded exterior
handling and the global Jordan separation argument are still unfinished.

## Chosen representatives and local joins

`cellPointC(X)` chooses a member of the open rectangle with endpoint pairs
X0 and X1. `grid-cell-point-member` proves that this representative is in the
cell whenever X is a grid cell; no property is asserted for an empty rectangle.
The definition is independent of the polygon and the particular grid containing
that cell, so repeated appearances use the same point.

`path-component-members-joined` provides the general fact that two members of
one component are path joined. The horizontal and vertical
`cell-points-joined` challenges then have exactly the consecutive-coordinate,
polygon and omitted-side assumptions of the earlier crossing challenges. Their
conclusions join the chosen cell points in the polygon complement. They reuse
the existential crossing witness and its inclusion of both interiors, without
repeating the common-side geometry.

The four results add 9,946 exported / 14,909 generated steps and 122,013 bytes.
Each passes fresh and incremental generation, independent checking, and
four-step saved-result reuse. All 501 definition challenges pass, and 500
implemented proofs match the test registry. The full-suite checkpoint remains
392; later results have individual fresh and incremental checks.

The local crossings now provide the point-level joins needed by finite chains.
An explicit cell adjacency relation and its finite sequence formulation remain
to be assembled, followed by parity and global separation. Unbounded exterior
handling and the passage from polygons to arbitrary Jordan curves are unfinished.

## Geometric cell adjacency and finite chains

`cellAdjacentC(X,Y)` takes a pair of cells in X and a pair (grid, polygon) in
Y. It existentially specifies three consecutive normal coordinates and two
consecutive tangential coordinates for an omitted horizontal or vertical side.
The cells are the canonical pairs of coordinate spans supplied by this witness;
`sameEdgeC` allows either traversal direction. Adjacency is therefore a geometric
predicate, not a definition in terms of path components. It does not assume
surjectivity of the opaque pairing operation.

`adjacent-cell-points-joined` proves that the two chosen representatives are
path joined in the polygon complement. It reuses the horizontal/vertical
crossing laws and reverses the joining path for the opposite traversal order.
Transport through `cellPointC` uses its context law and object substitution,
which handles the choice binder without assuming a pointwise choice axiom.

`finite-cell-component-chain` takes a natural length n and a graph of cells.
If consecutive cells are adjacent, the components of the chosen representatives
at zero and n are equal. It maps the cell graph to its representatives and
applies `finite-path-component-chain`, with no new induction. The index-domain
bookkeeping for the two map constructions is now shared in source.

The new results add 14,561 exported / 20,495 generated steps and 186,681 bytes.
Fresh and incremental certificates pass independent checking; saved-result
reuse exports four steps. The refactored older component-chain proof was also
checked on its archived incremental input and remains 4,157 exported / 5,927
generated steps. All 503 definition challenges pass and 502 proofs match the
registry. The full-suite checkpoint remains 392; later results have individual
fresh and incremental checks.

This establishes connectivity along finite cell-adjacency chains. It does not
yet classify the adjacency classes or prove that their number is two. Parity,
unbounded exterior handling, coverage beyond open cell interiors, polygon
separation, and passage to arbitrary simple closed curves remain unfinished.

## Coordinate half-planes for the exterior

The four new sets `rightHalfPlaneC`, `leftHalfPlaneC`, `upperHalfPlaneC` and
`lowerHalfPlaneC` select complex points whose real or imaginary coordinate is
strictly above or below the argument. Their path-joining and path-connectedness
laws are proved for every argument (the real comparisons normalize it).

Two points in one half-plane are placed in a finite open rectangle inside that
half-plane. For each coordinate, a shared enclosure recipe chooses
`r = 1 + max(abs(a),abs(b))` and proves `-r < a,b < r`; the constrained rectangle
side is replaced with the half-plane boundary. Rectangle path joining and
ambient-set inclusion then finish the proof. No new explicit path construction
or unbounded-domain continuity proof is needed. All four orientations share
this implementation and the enclosure recipe.

The eight results add 21,696 exported / 33,861 generated steps and 269,496
certificate bytes. Each passes incremental and fresh-axiom generation,
independent checking and four-step saved-result reuse. All 511 definition
challenges pass; all 510 implemented proofs match the registry. The full-suite
checkpoint remains 392; subsequent results have individual fresh and incremental
checks.

These are ingredients for the exterior, not yet an exterior-component theorem.
Next combine the half-planes around a bounding square using their nonempty
corner overlaps, then relate that connected exterior to complements of bounded
sets. Grid-boundary coverage, parity, exactly-two-component separation and the
arbitrary-curve passage remain unfinished.

## Connected exterior of a closed rectangle

`rectangleExteriorC(X,Y)` is defined as the plane complement of the closed
rectangle with horizontal endpoints X0,X1 and vertical endpoints Y0,Y1.
`rectangle-exterior-halfplanes` identifies it with the union of the right,
upper, left and lower exterior half-planes. This is a set-extensionality proof:
point membership reduces to the four coordinate inequalities and Boolean
reasoning, with no assumption that the bounds are ordered.

`rectangle-exterior-connected` groups the right/upper and left/lower half-planes.
An explicit corner point belongs to each pair, and a third point belongs to both
groups. Three applications of connected union finish the proof. The same shared
coordinate-enclosure recipe supplies all corner coordinates. The additional
`rectangle-exterior-nonempty` theorem provides a point even for degenerate or
reversed bounds, so later component arguments can choose an exterior base point.

The three results add 17,707 exported / 24,850 generated steps and 224,547 bytes.
All pass fresh and incremental generation, independent checking, and four-step
saved-result reuse. Fresh nonemptiness testing exposed a preparation-order issue
hidden by saved theories: the coordinate-enclosure recipe must be prepared before
geometric folds are entered. Its preparation is now shared by the half-plane and
exterior proofs. The earlier right-half-plane proof was independently rechecked
on its archived incremental input: it still exports 4,015 steps, with 5,983
generated steps (two additional preparation calls).

All 514 definition challenges pass and 513 implemented proofs match the registry.
The full-suite checkpoint remains 392; later results have individual fresh and
incremental checks. The next exterior step is to put this connected region in
the complement component of a polygon or other closed set contained in the
rectangle. Uniqueness of the unbounded component, grid-boundary coverage, parity,
exactly-two-component separation and the arbitrary-curve passage remain open.

## The exterior component and the other components

`plane-complement-antitone` supplies the general inclusion reversal for plane
complements. `rectangle-exterior-component` now proves: if A lies in a closed
rectangle and its complement is open, there exists p in that complement whose
path component contains the entire rectangle exterior. It chooses p using the
nonempty-exterior theorem and applies the existing connected-subset component
lemma; it does not repeat the connectivity argument.

`rectangle-other-components-inside` proves that every component distinct from
one containing the exterior is contained in the closed rectangle. A point of
such a component outside the rectangle would lie in both components, forcing
them equal by `path-component-common-point`. This theorem needs only the exterior
inclusion and inequality of components, not an additional openness assumption.

The three results add 7,710 exported / 11,584 generated steps and 94,881 bytes.
All pass fresh and incremental generation, independent checking, and four-step
saved-result reuse. The consumer of the older component-subset lemma now accepts
both its named-component and expanded-selection forms through checked equalities;
the two forms appeared in fresh and saved-theory tests respectively. All 517
definition challenges pass, and 516 implemented proofs match the registry.
The full-suite checkpoint remains 392; later results have individual checks.

To finish uniqueness of the unbounded component, the remaining metric facts are
boundedness of a closed rectangle and unboundedness of its exterior. Bounding
polygons then follows from the existing compactness/boundedness machinery.
Grid-boundary coverage, parity, exactly-two-component separation and passage to
arbitrary simple closed curves remain unfinished.

## Bounded rectangles and the unique unbounded component

`closed-rectangle-bounded` puts any closed rectangle inside an origin-centered
ball, using the shared strict coordinate enclosures of its endpoint pairs.
`rectangle-exterior-unbounded` contradicts any proposed radius bound by choosing
a point farther to the right than both the rectangle and that radius. Both use
a shared origin-ball membership equation, reducing metric membership to the
absolute values of the two coordinates. Input normalization of absolute value
is handled separately from normalization of its output.

`rectangle-unbounded-component` now proves existence and uniqueness of the
unbounded path component of an open complement, assuming the removed set is
contained in a specified closed rectangle. It chooses the exterior component,
uses bounded-subset contraposition to make it unbounded, and uses containment
of every distinct component in the rectangle to make those components bounded.
The conclusion explicitly supplies a point in the complement, asserts its
component unbounded, and universally identifies every unbounded component with
it. No positivity or ordering restriction is imposed on the rectangle bounds.

The three results add 12,580 exported / 17,499 generated steps and 158,458 bytes.
Each passes fresh and incremental generation, independent checking and four-step
saved-result reuse. All 520 definition challenges pass, and 519 proofs match
the registry. The full-suite checkpoint remains 392; later results have
individual fresh and incremental checks.

Next remove the explicit enclosing-rectangle premise using boundedness, then
specialize to compact sets and polygon traces. This finishes the exterior
uniqueness part, not Jordan separation: grid-boundary coverage, parity, exactly
two components and the passage to arbitrary simple closed curves remain open.

## Compact complements have a unique unbounded component

`origin-ball-closed-square` encloses an origin-centered ball of radius r in
[-r,r] × [-r,r], without a positivity premise. `bounded-square-enclosure`
uses the radius already supplied by boundedness; it does not select another
bound or repeat the coordinate argument.

`bounded-unbounded-component` then applies the rectangle theorem to this square.
For an open complement of a bounded set, it supplies a point whose path component
is unbounded, and identifies every unbounded path component with that component.
`compact-unbounded-component` combines this with compact-closed and compact-bounded.
`grid-polygon-unbounded-component` specializes the compact result to polygon traces.
The latter two applications add only 99 and 92 exported steps respectively.

All five results pass fresh and incremental generation, independent kernel
checking, and saved-result reuse (four exported steps each). The increment is
8,022 exported / 10,756 generated steps, occupying 99,935 certificate bytes.
The cumulative measured topology chain is 1,760,778 exported / 2,558,081 generated
steps and 22,302,507 bytes. All 525 definition challenges pass; 524 implemented
proof names agree with the test registry. The full-suite checkpoint remains 392;
subsequent results have individual fresh and incremental checks.

This establishes exterior uniqueness, not Jordan separation. The next geometric
work is grid-boundary coverage and the finite separation/parity argument, followed
by exactly two components for simple polygons and passage to arbitrary curves.

## Closed-cell coverage of the complement

`grid-cell-boundary-joined` takes any point of the closed rectangle of a valid
grid cell, provided the point lies outside the polygon, and joins it to the
chosen interior representative. It applies the existing closure-component lemma
and the representative membership theorem. No distinction between an interior
point, a side point and a vertex is needed.

`grid-closed-cell-component` packages this as a subset theorem: the intersection
of the closed rectangle with the polygon complement lies in the component of
`cellPointC`. Thus the finite-cell analysis can cover closed cells rather than
leaving all grid lines untreated. `grid-cells-common-boundary-equal` identifies
the representative components of two cells whenever their closed rectangles
share a point outside the polygon. This includes shared vertices; it does not
assert that the two cells are side-adjacent in the adjacency graph.

The three proofs add 4,752 exported / 7,348 generated steps and 58,102 bytes.
The cumulative measured chain is 1,765,530 exported / 2,565,429 generated steps
and 22,360,609 bytes. Each passes fresh and incremental generation, independent
checking and four-step saved-result reuse. All 528 definition challenges pass,
and the 527 proof names match the implemented registry. The full-suite checkpoint
remains 392; later additions have individual fresh and incremental checks.

Still needed: a global finite-grid covering theorem, finite separation/parity,
exactly two polygon-complement components, and the passage to arbitrary Jordan
curves. The local closed-cell result does not itself prove that finitely many
cells cover an enclosing rectangle.

## Finite predicate propagation and adjacent crossings

`finite-predicate-chain` proves that a predicate true at index zero and preserved
by each successor step below a natural n is true at n. Values are obtained by
`graphApply` and rounded with `roundBool`; graph validity is unnecessary. Weak
natural induction carries the invariant only up to n, using ordinal successor
comparison to discharge the bound on each predecessor.

`finite-predicate-crossing` is the contraposition needed for grid coverage:
if the initial value rounds to true and the terminal value rounds to false,
there is an index k in n where the value is true and the successor value false.
Assuming there is no such witness makes every step preserve truth, contradicting
the endpoint via `finite-predicate-chain`. This is not a second induction, and
neither monotonicity nor real-valuedness is assumed.

The two results add 7,134 exported / 10,869 generated steps and 90,731 bytes.
The measured topology chain is now 1,772,664 exported / 2,576,298 generated steps
and 22,451,340 bytes. Fresh and incremental proofs, independent checks, and
four-step saved-result reuse all pass. All 530 definition challenges pass;
529 proof names match the implemented registry. The full-suite checkpoint remains
392, with later results individually checked fresh and incrementally.

Next specialize the predicate to “the coordinate is at most t” on a finite
coordinate walk. This supplies an adjacent interval containing t. Pairing the
two coordinate witnesses will cover points of an enclosing rectangle by closed
grid cells; the previously proved closed-cell component theorem then applies.
Endpoint equality and degenerate coordinate ranges must be handled explicitly;
the crossing theorem itself only addresses unequal endpoint predicate values.
Finite-grid coverage and Jordan separation are still unproved.

## Consecutive coordinate intervals cover thresholds

`finite-real-crossing` specializes predicate crossing by forming a graph of
labels “f(k) <= t” on the successor of the finite index domain. If f(0) <= t
and t < f(n), some k in n satisfies f(k) <= t < f(natSucc(k)). The result
requires only natural n: the sequence need not be monotone or a valid graph.
A shared helper transports the graph-label value through Boolean rounding,
using the proved proposition law of the comparison.

`coordinate-walk-crossing` adds the coordinate-walk edge property, yielding a
pair of consecutive grid coordinates bracketing the threshold. It reuses the
finite real crossing, without induction. `finite-grid-bracket` constructs a
coordinate walk between two supplied members a,b of a finite real grid, then
applies the crossing result whenever a <= t < b. The witness is a single pair,
not two nested existential binders.

The three results add 11,717 exported / 16,913 generated steps and 147,764 bytes.
The cumulative measured chain is 1,784,381 exported / 2,593,211 generated steps
and 22,599,104 bytes. All pass fresh and incremental generation, independent
checking and four-step saved-result reuse. All 533 definition challenges pass;
532 proof names match the implemented registry. The full-suite checkpoint remains
392; subsequent results are individually checked fresh and incrementally.

Next combine horizontal and vertical bracket witnesses to cover a point by a
closed grid cell. Enclosing grid bounds chosen strictly beyond the region of
interest avoid an extra outer-upper-endpoint case. This still requires proving
that the selected grid has those bounds and contains the polygon coordinates.
Finite-grid separation/parity and the arbitrary-curve passage remain open.

## Coverage by closed cells and their component representatives

`finite-grid-cell-cover` combines two coordinate bracket witnesses. Its hypotheses
say that both coordinate sets are finite subsets of the reals, that they contain
the corresponding rectangle endpoints, and that the point is in the open
rectangle. Its conclusion supplies a grid cell whose closed rectangle contains
the point. Thus internal grid lines and vertices are included in the coverage;
only the outer enclosing boundary is excluded. Choosing the enclosing bounds
strictly beyond the region of interest is sufficient for this use.

`finite-grid-component-cover` adds a grid polygon and membership of the point in
its complement. The supplied cell representative has exactly the same path
component as the point. This combines geometric coverage, the closed-cell
boundary joining law and equality of components of path-joined points.
Neither proof introduces an induction or a new axiom. The shared bounds
expression is a private definition builder, not an extra named predicate.

The two results add 6,704 exported / 9,008 generated steps and 84,144 bytes.
The cumulative measured chain is 1,791,085 exported / 2,602,219 generated steps
and 22,683,248 bytes. Both pass fresh and incremental generation, independent
checking and four-step saved-result reuse. All 535 definition challenges pass;
534 proof names match the implemented registry. The full-suite checkpoint remains
392, with subsequent additions individually checked fresh and incrementally.

Next give the finite combinatorics an explicit set of canonical cell records,
and establish the required bounding grid for a polygon. A valid `gridCellC`
predicate only constrains projections: it does not imply that an arbitrary
object equals the pair of its projections. The finite set should therefore
use explicit coordinate pairs, and coverage witnesses must be put in that
canonical form before claiming membership in that finite set. Separation/parity,
exactly two polygon-complement components and the arbitrary-curve passage remain
open.

## The finite set of canonical cells

`gridCellsC(G)` selects `gridCellC(c,G)` from
`cartProd(cartProd(G0,G0), cartProd(G1,G1))`. The products enforce all three
pair shapes explicitly. Membership is proved as the conjunction of product
membership and grid-cell validity (`grid-cells-membership`), and validity is
also available directly (`grid-cells-valid`). `grid-cells-finite` uses three
applications of finite-product and one finite-subset application; it needs only
finiteness of the two coordinate sets, not their real-valuedness.

The incremental costs are 2,420 / 27,146 / 144 exported steps respectively.
The middle figure includes newly required cardinality library preparation:
a separate finite-product build exports 26,193 steps, while grid-cells-finite
from that saved state exports 2,279 steps. These separate runs have different
sharing and pruning boundaries, so their sizes are not an additive decomposition
of the combined proof. The separately prepared-state proof is independently
checked as well; its expression alignment is tested explicitly.

The three results add 29,710 exported / 42,164 generated steps and 381,537 bytes.
The cumulative measured chain is 1,820,795 exported / 2,644,383 generated steps
and 23,064,785 bytes. All pass fresh and incremental generation, independent
checking and four-step saved-result reuse. All 538 definition challenges pass;
537 proof names match the implemented registry. The full-suite checkpoint remains
392; subsequent additions are individually checked fresh and incrementally.

Next canonicalize the cell records supplied by geometric coverage, preserving
their closed rectangles and representative components, and establish membership
in `gridCellsC`. Arbitrary projection-valid cells are not automatically elements
of this set. Bounding-grid construction, finite separation/parity and the
arbitrary Jordan-curve passage remain open.

## Canonical records complete the finite-cell coverage interface

`cellRecordC(X)` rebuilds `((X00,X01),(X10,X11))`. Its geometry theorem
preserves the closed rectangle and the chosen interior representative without
any assumption. The validity theorem preserves `gridCellC` exactly. Neither
asserts `cellRecordC(X) = X`: opaque pairing is still not assumed surjective.
The representative equality follows by rewriting equal open rectangles through
context lift, membership and choice, using kernel congruence.

`grid-cell-record-member` uses validity to obtain the four coordinate-membership
facts and introduces the three product memberships. It then folds the selection
membership law, proving that the rebuilt record lies in `gridCellsC`.
`finite-grid-set-cover` and `finite-grid-set-component-cover` strengthen the
previous coverage theorems: their existential witnesses now explicitly belong
to the finite cell set. One preserves containment of the point in the closed
rectangle; the other preserves equality with the representative's component.

The five results add 10,088 exported / 14,799 generated steps
and 126,533 bytes. The cumulative measured chain is 1,830,883
exported / 2,659,182 generated steps and 23,191,318 bytes.
All pass fresh and incremental generation, independent checking and four-step
saved-result reuse. All 543 definition challenges pass; 542 proof names match
the implemented registry. The full-suite checkpoint remains 392; subsequent
additions are individually checked fresh and incrementally.

Next establish a suitably bounded grid for a polygon, then prove the finite
separation/parity argument over these canonical cells. The geometric-to-finite
coverage interface is now available, but no exactly-two-component conclusion
has yet been proved. Passage to arbitrary simple closed curves also remains.

## Extending grids with outer coordinates

`next-coordinate-union` preserves a consecutive coordinate pair when adjoining
any set whose elements avoid the pair's open interval. It retains endpoint
membership and order and combines the old and new no-intermediate-point facts
under a single quantifier. No finiteness assumption is needed.

`next-coordinate-padding` specializes this to adjoining two coordinates lo,hi
with lo <= the lower endpoint and the upper endpoint <= hi. `grid-neighbor-padding`
then handles either orientation of an adjacent pair, assuming both endpoints
lie between lo and hi. Equality at a bound is allowed. These laws support adding
an outer frame without invalidating the polygon's existing grid edges.
The neighbor theorem costs only 861 exported steps after the ordered lemmas;
there is no new induction or finite enumeration in any of these proofs.

The three results add 7,658 exported / 10,977 generated steps
and 96,897 bytes. The cumulative measured chain is 1,838,541
exported / 2,670,159 generated steps and 23,288,215 bytes.
All pass fresh and incremental generation, independent checking and four-step
saved-result reuse. All 546 definition challenges pass; 545 proof names match
the implemented registry. The full-suite checkpoint remains 392; subsequent
additions are individually checked fresh and incrementally.

Next lift padding to plane-grid edges and polygons, while proving finiteness and
real-valuedness of the padded coordinate sets. Then choose outer bounds and
combine the canonical-cell coverage with the exterior component. The finite
separation/parity argument and passage to arbitrary Jordan curves remain open.

## Padding the plane grid preserves local geometry

`paddedGridC(G,R)` adds the horizontal endpoints of rectangle R to G0 and its
vertical endpoints to G1. `grid-vertex-padding` preserves any old grid vertex,
without an assumption about the bounds. `grid-edge-padding` preserves an old
grid edge when both its endpoints lie in the closed rectangle R. The fixed
coordinate uses inclusion into the enlarged coordinate set; the varying
coordinate uses `grid-neighbor-padding`. Horizontal and vertical cases share
one implementation. The original grid may have other coordinates outside R.

The two results add 5,967 exported / 8,991 generated steps
and 74,297 bytes. The cumulative measured chain is 1,844,508
exported / 2,679,150 generated steps and 23,362,512 bytes.
Both pass fresh and incremental generation, independent checking and four-step
saved-result reuse. All 548 definition challenges pass; 547 proof names match
the implemented registry. The full-suite checkpoint remains 392; subsequent
additions are individually checked fresh and incrementally.

Next lift edge padding to polygons whose traces lie in R. For a walk edge,
use `grid-edge-endpoints`, `walk-edge-in-trace`, the inclusion of the walk trace
in the polygon trace, and the given trace containment to obtain endpoint
bounds. For the closing edge, its trace is already the second union term of
`polygonTraceC`. Preserve the simple-walk and length conjuncts unchanged.
Finiteness/real-valuedness of the padded grid, choice of outer bounds and the
finite separation/parity argument still remain.

## Polygon preservation under grid padding

`grid-polygon-padding` proves that a grid polygon whose trace is contained in
`closedRectangleC(R0,R1)` remains a grid polygon on `paddedGridC(G,R)`.
For each walk edge, endpoint membership in its segment, inclusion in the walk
trace, and inclusion in the polygon trace supply the rectangle bounds needed
by `grid-edge-padding`. The closing edge uses the other part of the polygon
trace union. Simple-walk and length conditions are retained unchanged.
No finiteness assumption or global bound on the original grid is needed.

This result adds 6,518 exported / 8,932 generated steps and 81,636 bytes.
The cumulative measured chain is 1,851,026 exported / 2,688,082 generated steps
and 23,444,148 bytes. Fresh and incremental proofs pass independent checking;
saved-result reuse exports four steps. All 549 definition challenges pass,
and all 548 proof names match the implemented registry. The full-suite
checkpoint remains 392; subsequent additions are individually checked fresh
and incrementally. Measurements: `build/jordan/polygon-padding-costs.json`.

Next establish finiteness and real-valuedness of padded coordinates and choose
outer bounds. This will connect finite cell coverage with the exterior
component. Finite separation/parity and the passage from polygons to arbitrary
Jordan curves remain to be proved.

## Finite padded frames

`padded-grid-finite` proves that padding two finite coordinate sets preserves
finiteness, without assumptions on the rectangle bounds. `padded-grid-frame`
adds that if the original coordinates and four bounds are real, the padded
coordinates are real and contain those bounds. Its conclusion is exactly the
two-axis hypothesis used by `finite-grid-cell-cover` and the corresponding
finite-set component coverage theorems. Bounds need not yet be ordered.

The reusable cardinal theorem `finite-upair` proves finiteness of unordered
pairs from finite singletons and finite union. Set algebra now also exposes
`set_union_singletons` (the raw equation `{a} union {b} = {a,b}`) and
`set_upair_subset` (two membership facts imply pair inclusion). No new
induction or axiom is involved.

Incremental costs are 3,263 exported / 5,890 generated steps and 40,396 bytes
for `padded-grid-finite`, and 4,482 / 6,572 steps and 55,702 bytes for
`padded-grid-frame`. The first figure includes reusable cardinal/set library
preparation. In a separate experiment, `finite-upair` alone adds 2,993 exported
/ 4,569 generated steps; with that saved, `padded-grid-finite` needs only 277
exported / 1,332 generated steps. These separate export boundaries have slightly
different pruning/sharing, so their counts are not added to the main chain.

The cumulative chain is 1,858,771 exported / 2,700,544 generated steps and
23,540,246 bytes. Both topology results and `finite-upair` pass fresh and
incremental independent checking and four-step saved-result reuse. All 551
Jordan definition challenges and 46 cardinal definition challenges pass;
550 topology proof names match the registry. The full topology suite checkpoint
remains 392, with later additions checked individually. Measurements are in
`build/jordan/grid-frame-costs.json`.

Next choose real outer bounds for a polygon and combine its finite coordinate
grid, padded frame, preserved polygon and finite-cell coverage. This prepares
the finite separation argument; it does not yet prove that there are two
components, or Jordan's theorem for arbitrary curves.

## Strict outer-square enclosure

`origin-ball-open-square` puts the origin-centered ball of radius r in the
open square (-r,r) times (-r,r). The proof shares its implementation with
`origin-ball-closed-square`: the latter only weakens the strict coordinate
bounds at the end. `bounded-open-square-enclosure` supplies a positive real
radius for any bounded plane set, using the same existential assembly as the
closed-square enclosure. `grid-polygon-enclosure` specializes this through
polygon compactness and compact boundedness. The trace is strictly inside the
square, so it cannot touch the eventual outer frame.

`rectangle-open-in-closed` gives the unconditional inclusion of any open
rectangle in the corresponding closed rectangle. This connects the strict
outer enclosure to the closed-containment premise of `grid-polygon-padding`.
It prepares real-order linearity before entering geometry folds, so it also
works when started from bare axioms.

Incremental exported/generated steps and bytes:

| Result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| origin-ball-open-square | 2,037 | 2,846 | 25,521 |
| bounded-open-square-enclosure | 2,994 | 4,013 | 36,868 |
| grid-polygon-enclosure | 95 | 149 | 1,245 |
| rectangle-open-in-closed | 1,605 | 2,376 | 19,648 |

Together these add 6,731 exported / 9,384 generated steps and 83,282 bytes.
The cumulative chain is 1,865,502 exported / 2,709,928 generated steps and
23,623,528 bytes. All four pass fresh and incremental independent checking and
four-step saved-result reuse. Both existing closed-square proofs also pass
fresh regression checks after sharing their implementations. All 555 definition
challenges pass; 554 proof names match the implemented registry. The full-suite
checkpoint remains 392, with later additions checked individually.
Measurements: `build/jordan/open-enclosure-costs.json`.

The next assembly can use the strict square, its closed containment, and
`padded-grid-frame` to enclose a polygon on a finite grid. For an arbitrary
original grid, finiteness must not be assumed: the existing
`walk-coordinate-grid` supplies finite real vertex coordinates, but only proves
vertex membership, not preservation of the polygon's grid edges. A useful
remaining lemma is that removing coordinates preserves adjacency whenever both
endpoints are retained. This allows restriction to the finite vertex grid
before adding the outer frame, without refining the polygon or changing its
trace. Finite separation/parity and the arbitrary-curve passage remain open.

## Restricting grids without subdividing edges

`next-coordinate-restrict` preserves ordered adjacency after restricting a
coordinate set, provided both endpoints remain. The proof specializes the
original no-intermediate-point assertion to the smaller set using subset
elimination. `grid-neighbor-restrict` handles the two endpoint orders with this
one lemma. `grid-edge-restrict` then restricts both coordinate sets, assuming
both endpoints are vertices of the smaller grid. It retains the fixed-coordinate
equality and obtains moving-coordinate adjacency from the scalar result.
No finiteness assumption, arithmetic induction or edge subdivision is needed.

| Result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| next-coordinate-restrict | 2,281 | 3,365 | 28,450 |
| grid-neighbor-restrict | 819 | 1,182 | 10,766 |
| grid-edge-restrict | 1,546 | 2,104 | 20,358 |

The three add 4,646 exported / 6,651 generated steps and 59,574 bytes.
Cumulative topology: 1,870,148 exported / 2,716,579 generated steps and
23,683,102 bytes. All pass fresh and incremental independent checking and
four-step saved-result reuse. All 558 definition challenges pass; 557 proof
names match the registry. The full-suite checkpoint remains 392, with later
additions checked individually. Measurements:
`build/jordan/grid-restriction-costs.json`.

Next show that the coordinate grid of the polygon's finite vertex image is
contained in the original grid, and lift edge restriction to the whole polygon.
`walk-coordinate-grid` already supplies finiteness, real coordinates and vertex
membership in the smaller grid. Its subset relation to the original grid still
needs proof, using original grid-edge endpoints. Then the outer-square and
padding theorems can provide a finite framed polygon with unchanged trace.
The finite separation/parity proof and arbitrary-curve passage remain open.

## Containment of the finite vertex coordinate grid

`coordinate-grid-contained` proves that the coordinate grid of a set of grid
vertices is contained coordinatewise in that grid. It eliminates the witness
from each coordinate image and uses the assumed vertex membership. This lemma
has no walk, finiteness, or simplicity hypothesis.

`grid-walk-vertices` derives all indexed vertex memberships from natural walk
length, grid edges and the final vertex. An index is either below the length,
where its outgoing edge supplies membership, or equal to the length, where the
supplied final vertex applies. The final-vertex premise deliberately covers
zero-length walks. No induction is used.

`grid-polygon-vertex-image` obtains the final vertex from the closing edge,
then passes from indexed vertices to the function image using existing graph
range evaluation and the walk's domain equation. `grid-polygon-coordinate-contained`
is the short specialization of `coordinate-grid-contained`. It establishes
the coordinatewise inclusion needed for restricting polygon edges to their
finite vertex coordinate grid.

| Result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| coordinate-grid-contained | 3,118 | 4,641 | 39,180 |
| grid-walk-vertices | 4,780 | 6,758 | 60,221 |
| grid-polygon-vertex-image | 3,406 | 5,199 | 43,213 |
| grid-polygon-coordinate-contained | 99 | 133 | 1,271 |

Together: 11,403 exported / 16,731 generated steps and
143,885 bytes. Cumulative topology: 1,881,551 exported /
2,733,310 generated steps and 23,826,987 bytes. All four pass fresh
and incremental independent checking and four-step saved-result reuse. All 562
definition challenges pass; 561 proof names match the implemented registry.
The full-suite checkpoint remains 392, with later additions individually tested.
Measurements: `build/jordan/coordinate-contained-costs.json`.

Next combine this inclusion with `walk-coordinate-grid` and
`grid-edge-restrict` to retain every walk edge and the closing edge in the
finite coordinate grid. The simple-walk and length properties stay unchanged.
Then add the strict outer-square frame and apply finite cell coverage. The
finite separation/parity theorem and passage to arbitrary curves remain open.

## A finite framed grid for every grid polygon

`grid-polygon-finite-grid` retains the same walk on the coordinate grid of its
vertex image and supplies finiteness and real-valuedness of both coordinate
sets. For a walk edge, the two index bounds give vertex membership on the new
grid; `grid-edge-restrict` transfers the edge. The closing edge uses the existing
walk endpoint-image theorem and coordinate-grid membership. Simple-walk and
length facts are retained. The walk and its polygon trace are unchanged.

`grid-polygon-framed` chooses the positive real radius from the strict square
enclosure, pads this finite vertex grid with the two bounds on each axis,
and returns the following together under that one radius witness:

* the radius is real and positive;
* the polygon trace is contained in the open square (-r,r) times (-r,r);
* both padded coordinate sets are finite subsets of the original real set and
  contain -r and r;
* the same walk is a grid polygon on the padded grid.

The frame conditions spell out the coordinate unions directly, avoiding
projections of a newly constructed pair under the binder. Their reference to
the original real set is explicitly lifted. Definition tests check each axis's
finiteness, real-valuedness and endpoint memberships, in addition to the
preserved polygon and strict enclosure. No new axioms or induction are used.
The rectangle inclusion is aligned explicitly whether a loaded theorem exposes
named rectangles or their set definitions.

| Result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| grid-polygon-finite-grid | 6,191 | 8,902 | 78,859 |
| grid-polygon-framed | 6,604 | 8,542 | 83,366 |

Together: 12,795 exported / 17,444 generated steps and
162,225 bytes. Cumulative topology: 1,894,346 exported /
2,750,754 generated steps and 23,989,212 bytes. Both pass fresh
and incremental independent checking and four-step saved-result reuse. All 564
definition challenges pass; 563 proof names match the implemented registry.
The full-suite checkpoint remains 392, with later additions checked individually.
Measurements: `build/jordan/polygon-finite-costs.json`.

Next connect this finite framed grid to the canonical finite-cell component
cover and the exterior component. Points on the outer-square boundary need
explicit handling: strict containment excludes the polygon there, but the
existing finite-cell coverage theorem takes a point strictly inside the square.
After that, the finite separation/parity argument must show exactly two
components. The arbitrary-curve passage remains open as well.

## Nested squares avoid a separate outer-boundary path proof

`closed-rectangle-open-square-enclosure` follows directly by applying
`bounded-open-square-enclosure` to `closed-rectangle-bounded`. Its 73-step
specialization needs no new coordinate inequalities.

`bounded-nested-squares` gives a single pair-valued existential witness (r,R),
with both radii positive and real, such that the original bounded set is in the
closed square of radius r and that closed square is in the open square of
radius R. The proof first chooses an inner closed-square enclosure, then an
open-square enclosure of that closed rectangle, and packages both witnesses.
This uses the standard geometry folds to keep the established real/order
interfaces intact under quantifiers.

`plane-subset-complement-cover` is the general set fact
`A subset B -> complexes subset (B union cpxComplement(A))`.
It includes points on the outer-square boundary in the exterior alternative
when A is the closed inner square and B the open outer square. Thus later
component coverage can avoid a separate boundary-path argument.

| Result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| closed-rectangle-open-square-enclosure | 73 | 89 | 937 |
| plane-subset-complement-cover | 3,979 | 5,754 | 48,772 |
| bounded-nested-squares | 2,889 | 3,827 | 36,345 |

Together: 6,941 exported / 9,670 generated steps and
86,054 bytes. Cumulative topology: 1,901,287 exported /
2,760,424 generated steps and 24,075,266 bytes. All three pass fresh
and incremental independent checking and four-step saved-result reuse. All 567
definition challenges pass; 566 proof names match the implemented registry.
The full-suite checkpoint remains 392, with later additions tested individually.
Measurements: `build/jordan/nested-frame-costs.json`.

Next use the outer radius for finite grid padding, while using the inner
rectangle for its exterior component. The plane-cover lemma splits every
complement point into the open outer square (handled by finite-cell coverage)
or the inner exterior (handled by its one component). This finite component
cover is not yet assembled. The proof that the polygon has exactly two
components and the passage to arbitrary curves also remain open.

## Chosen frames and the exterior-component alternative

`grid-polygon-frame` accepts an externally chosen closed enclosing rectangle,
with real endpoints, and produces a finite real padded coordinate grid on
which the original walk remains a polygon. The theorem does not choose a
radius. Its proof and `grid-polygon-framed` now share the frame assembly,
so the outer radius from `bounded-nested-squares` can be used directly.
The frame statement exposes its two coordinate unions, avoiding an unnecessary
unfolding of the padded grid under coordinate projections.

`component-enclosure-cover` is independent of polygon geometry. Given
`S subset complexes`, `A subset B`, and
`cpxComplement(A) subset pathComponent(p,S)`, it proves, for every `z in S`,
`z in B` or `pathComponent(z,S) = pathComponent(p,S)`.
It combines the plane cover with component self-membership and the common-point
lemma. This is the exterior alternative needed to extend finite-cell coverage
to the whole complement, including the outer boundary.

| Result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| grid-polygon-frame | 680 | 929 | 8,902 |
| component-enclosure-cover | 4,007 | 5,892 | 49,902 |

Together: 4,687 exported / 6,821 generated steps and 58,804 bytes.
Cumulative topology: 1,905,974 exported / 2,767,245 generated steps and
24,134,070 bytes. Both results pass fresh and incremental independent checking,
and four-step saved-result reuse. The refactored `grid-polygon-framed` also
passes fresh and incremental checking; its incremental cost is unchanged at
6,604 exported / 8,542 generated steps and 83,366 bytes.
All 569 definition challenges pass, and all 568 proof names agree with the
implemented registry. The full-suite checkpoint remains 392; later additions
have been checked individually. Measurements: `build/jordan/chosen-frame-costs.json`.

Next combine these lemmas with nested-square witnesses, the rectangle exterior
component, and `finite-grid-set-component-cover`. This will give a finite list
of component representatives (cell representatives plus the exterior point).
That assembly, the exactly-two-components argument, and the arbitrary-curve
passage remain unfinished.

## Finite coverage of the whole polygon complement

`framed-grid-component-cover` combines finite-cell coverage inside the outer
open rectangle with the single component containing the exterior of the inner
closed rectangle. Its hypotheses are the finite real frame, a polygon on that
grid, containment of the polygon in the inner rectangle, and containment of the
inner rectangle in the open outer rectangle. It produces an exterior point p
in the complement; every complementary point has either p's component or the
component of a point from one of the canonical grid cells. This includes points
on and beyond the outer boundary.

`grid-polygon-component-cover` removes all the frame hypotheses. Starting only
with `gridPolygonC(X,Y)`, it chooses nested squares, pads the finite vertex
coordinate grid at the outer square, and applies the framed cover. It returns
a single pair-valued witness (grid,p), proves `finite(gridCellsC(grid))` and
membership of p in the complement, and proves the same component alternative
for every point of the complement. Thus the finite component coverage milestone
is now complete. The theorem does not assert that there are exactly two
components.

The assembly is in `component-cover.inc`. It reuses the existing geometric and
finite-set theorems, with a shared rectangle-inclusion alignment helper. The
padded coordinate pair is exposed once when passing from the framing theorem
to cell coverage, rather than repeatedly normalizing projections through the
padding definition.

Fresh replay also exposed an endpoint-alias mismatch in
`advance-coordinate-walk`: its definition could retain `walkEnd(X,X)` where an
instantiated append theorem used bare `walkEnd`. The proof now aligns that
argument explicitly through the following-coordinate and append operations,
and shares the aligned definition across validity and endpoint proofs. No walk
or arithmetic definition is expanded to resolve the alias.

| Result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| framed-grid-component-cover | 6,725 | 8,921 | 85,032 |
| grid-polygon-component-cover | 6,306 | 8,437 | 80,633 |

Together: 13,031 exported / 17,358 generated steps and 165,665 bytes.
Cumulative topology: 1,919,005 exported / 2,784,603 generated steps and
24,299,735 bytes. Both new theorems pass fresh and incremental independent
checking and four-step saved-result reuse. The changed advance-walk proof also
passes a standalone fresh replay and independent check. The square-frame
regression passes both fresh and incremental checking with its unchanged
6,604 / 8,542 incremental step count.
All 571 definition challenges pass; 570 proof names match the implemented
registry. The full-suite checkpoint remains 392, with later additions checked
individually. Measurements: `build/jordan/polygon-component-cover-costs.json`.

Next is the finite polygon separation argument: show that the represented
components form exactly two classes, using the existing unused-edge adjacency
and cell-component results together with a separation/parity argument. The
passage from polygons to arbitrary simple closed curves remains unfinished.

## Crossing-parity arithmetic

The next separation invariant will count polygon crossings modulo two. Its
arithmetic interface now lives in the arithmetic library, rather than in the
geometry implementation:

```
natParity X = roundBool (naturalRecursion (0, toNat X) (b. not (p1 b)))
```

The outer rounding supplies a Boolean interface without a separate induction
for Boolean-valuedness. The successor proof commutes rounding with negation;
it specializes the existing normalized recursion equation. All input
normalization is explicit, so the following equations are unconditional:

- `natParity(0) = false`;
- `natParity(toNat X) = natParity X`;
- `roundBool(natParity X) = natParity X`;
- `natParity(natSucc X) = not(natParity X)`;
- `natParity(natSucc(natSucc X)) = natParity X`.

The implementation is `prover/arithmetic/parity.inc`, using a small local fold
scope for natural normalization, successor, recursion, and parity. It does not
prepare the integer ring or order theories. Later crossing proofs can use the
stored exact equations, without opening recursion or roundedness each time.

| Arithmetic helper | Exported | Generated | Bytes |
|---|---:|---:|---:|
| nat-parity-normalize | 58 | 81 | 762 |
| nat-parity-rounded | 74 | 94 | 922 |
| nat-parity-zero | 119 | 149 | 1,474 |
| nat-parity-step | 1,149 | 1,728 | 14,091 |
| nat-parity-two-steps | 51 | 66 | 642 |

These are incremental costs after the polygon-component-cover checkpoint:
1,451 exported / 2,118 generated steps and 17,891 bytes in total. They are
reusable arithmetic preparation, recorded separately from the unchanged
1,919,005-step topology total. Fresh finitary proofs include the necessary
natural recursion preparation (the standalone successor law exports 115,225
steps), not just parity specialization.

Each new theorem passes incremental and fresh-finitary independent checking,
plus four-step saved-result reuse. The full arithmetic regression suite passes
all 127 challenges, including definition-only construction, unchanged axiom
prefixes, statement printing, and saved-theory continuation. No universe is
required for parity. Measurements: `build/jordan/parity-costs.json`.

Next connect parity to finite crossing sets, prove that a transverse polygon
edge toggles it and an unused edge preserves it, and use the cycle's local
incidence to establish the two global regions. The arithmetic alone does not
prove polygon separation or add another completed topology challenge.

## Finite-set parity and polygon crossing indices

`setParity(A) = natParity(card(A))` is now defined in the cardinal library.
Its reusable laws prove empty-set parity, roundedness, invariance under
equipotence, and the fresh-element toggle:

```
finite(A) && x not in A -> setParity(A union {x}) = not(setParity(A))
```

The toggle specializes `finite-insert`, normalizes its natural cardinal, and
applies the stored natural-parity successor equation. Transport through parity
uses the context-based congruence interface for the internal binder-based
recursion. The implementation is `prover/sets/parity.inc`.

The grid library now defines:

- `polygonEdgeC(w,k)`: the pair of consecutive vertices at index k, with the
  last index pointing back to the start of the walk;
- `rayCrossingC(edge,p)`: a vertical edge strictly to the right of p, whose
  vertical interval contains p's height with the lower endpoint included and
  upper endpoint excluded;
- `polygonCrossingsC(w,p)`: the subset of `natSucc(p0(w))` of crossing edge
  indices, including the closing-edge index;
- `polygonParityC(w,p)`: the parity of that finite set.

Indices retain crossing multiplicity if two edge values happen to coincide.
The half-open interval gives a consistent vertex-hit convention. The ray test
is unchanged on reversal of the endpoints; its proof transports the horizontal
comparison along the vertical-edge equality and swaps the two height cases.
Finiteness of the crossing set follows from finite natural index sets and
subset closure, without assumptions about the walk. Polygon parity is rounded
by specialization of the set-parity theorem.

| Reusable cardinal helper | Exported | Generated | Bytes |
|---|---:|---:|---:|
| set-parity-empty | 57 | 98 | 697 |
| set-parity-rounded | 22 | 39 | 299 |
| set-parity-invariant | 442 | 616 | 5,421 |
| finite-parity-insert | 3,959 | 5,505 | 48,580 |

Cardinal support added: 4,480 exported / 6,258 generated steps and 54,997 bytes.

| Topology result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| ray-crossing-symmetric | 667 | 1,048 | 8,780 |
| polygon-crossings-finite | 2,135 | 3,354 | 25,968 |
| polygon-parity-rounded | 10 | 26 | 131 |

Topology added: 2,812 exported / 4,428 generated steps and 34,879 bytes.
The cumulative topology total is 1,921,817 exported / 2,789,031 generated steps
and 24,334,614 bytes; arithmetic/cardinal support is kept separate.
Measurements: `build/jordan/crossings-costs.json`.

All seven new proofs pass incremental and fresh independent checking, plus
four-step saved-result reuse. Cardinal proofs use finitary axioms; the plane
statements use the existing one-universe base. All 50 cardinal definition tests
and all 574 Jordan definition tests pass, including explicit checks of the
crossing conventions. There are 573 implemented topology proofs. The topology
full-suite checkpoint remains 392, with later additions checked individually.

The broader cardinal regression checked all 50 proofs individually and in its
sequential chain, but then failed its pre-existing `natural-cardinal` performance
limit: 70,631 exported steps versus a limit of 58,000. A separate replay of the
old prefix ending at `natural-cardinal`, without invoking any new parity
challenge, reproduced exactly 70,631 / 101,485 steps and 919,913 bytes. The
unrelated limit was left unchanged; this is not a passing full-suite report.

Next establish the indexed-edge interface with the existing polygon walk and
closing edge, then prove the local crossing-set changes: a transverse polygon
edge toggles parity and an unused edge preserves it. Vertex incidence and the
global two-region argument remain unproved, as does arbitrary-curve Jordan.

### Indexed polygon edges

The crossing index now has a checked interface to the polygon walk:
`polygon-edge-step` identifies an ordinary successor edge, `polygon-edge-close`
identifies the closing edge, and `grid-polygon-indexed-edges` proves that every
index in `natSucc(length)` selects a grid edge. The closing identity is
unconditional; the ordinary identity only needs membership in the normalized
length. The combined proof splits successor membership into these two cases
and reuses the existing walk-edge and closing-edge premises.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-edge-close | 63 | 100 | 818 |
| polygon-edge-step | 1,209 | 1,913 | 14,861 |
| grid-polygon-indexed-edges | 5,400 | 7,650 | 68,404 |

Increment: 6,672 exported / 9,663 generated steps, 84,083 bytes.
Cumulative topology: 1,928,489 exported / 2,798,694 generated
steps and 24,418,697 bytes. Separate arithmetic/cardinal support is not
added to this topology total. Measurements: `build/jordan/indexed-edges-costs.json`.

Each new proof passes independent replay from bare one-universe axioms and from
the previous saved theory, and saved-result reuse takes four steps. All 577
Jordan definition checks pass, including the exact three new statements;
576 topology proof entries are registered. The full-topology-suite checkpoint
remains 392; later additions have been checked individually.

Next: local crossing-set changes and vertex cancellation, then the global
exactly-two-components argument. Jordan separation is not yet proved.

### Crossing predicate rewrite interface

`polygon-crossings-membership` identifies membership in the crossing-index set
with the conjunction of the index bound and its ray-crossing predicate.
`ray-crossing-origin-invariant` preserves that predicate when the two ray
origins have equal imaginary parts and equal strict horizontal side tests
against the edge. Neither lemma requires a polygon-validity premise. The
second is a conditional equality, intended for rewriting under cell-local
coordinate facts rather than unfolding the crossing definition again.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-origin-invariant | 2,174 | 3,567 | 27,320 |
| polygon-crossings-membership | 2,139 | 3,251 | 26,587 |

Increment: 4,313 exported / 6,818 generated steps, 53,907 bytes.
Cumulative topology: 1,932,802 exported / 2,805,512 generated
steps, 24,472,604 bytes (arithmetic/cardinal support remains separate).
Measurements: `build/jordan/crossing-interface-costs.json`.

Both certificates pass independent checking from fresh one-universe axioms and
from the previous saved theory; saved-result reuse takes four exported steps.
The 579 definition checks include exact printed statements for the two new
challenges. There are 578 registered topology proofs. This does not extend the
392-proof full-suite checkpoint; subsequent additions were verified separately.

Still needed: geometric crossing changes across edges, vertex cancellation,
and the global two-component argument, followed by arbitrary-curve separation.

### Geometric ray-crossing exclusions

`ray-crossing-horizontal-excluded` proves that equal endpoint heights prevent
a ray crossing. Each half-open height branch contradicts reverse weak order.
`ray-crossing-right-excluded` rules out crossings when the first endpoint's
real coordinate is at most the ray origin's. Both apply to arbitrary edge
records and origins, without polygon, grid, or typing premises. They reuse
the real-order interface and do not reopen the cut arithmetic.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-horizontal-excluded | 1,080 | 1,411 | 13,845 |
| ray-crossing-right-excluded | 242 | 301 | 3,057 |

Increment: 1,322 exported / 1,712 generated steps, 16,902 bytes.
Cumulative topology: 1,934,124 exported / 2,807,224 generated
steps and 24,489,506 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/crossing-exclusion-costs.json`.

Both proofs pass fresh and incremental independent checking and four-step
saved-result reuse. The definition suite contains 581 challenges, including
exact printed-statement checks of these exclusions; 580 topology proof entries
are registered. The historical full-suite checkpoint remains 392; later
additions were checked individually.

The crossing-change, vertex-cancellation, and global separation arguments
remain unfinished. These exclusions remove irrelevant edges in the forthcoming
local crossing-set comparison; they do not themselves prove a parity toggle.

### Rightward monotonicity of crossings

`ray-crossing-rightward` shows that, for equal-height origins a and b with
realPart(a) <= realPart(b), crossing from b implies crossing from a.
The height comparisons are transported once and the horizontal comparison uses
weak/strict transitivity. `polygon-crossings-rightward` lifts this result to
inclusion of crossing-index sets by their membership theorem. Neither requires
polygon validity. The set proof treats indexed edges as named terms.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-rightward | 2,072 | 3,495 | 25,968 |
| polygon-crossings-rightward | 1,392 | 2,087 | 16,950 |

Increment: 3,464 exported / 5,582 generated steps, 42,918 bytes.
Cumulative topology: 1,937,588 exported / 2,812,806 generated
steps, 24,532,424 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/crossing-rightward-costs.json`.

Both proofs pass independent checking from bare one-universe axioms and from
the saved theory, plus four-step saved-result reuse. All 583 definition tests
pass, including the exact statements; 582 topology proof entries are
registered. The full-suite checkpoint remains 392, with subsequent additions
checked individually. Fresh construction prepares real-order transitivity
before entering local fold scopes.

Next identify the removed indices for a local horizontal move, proving that a
transverse polygon edge removes exactly one index while unused edges remove
none. Vertex cancellation and global two-component separation remain unproved.

### Characterizing a lost ray crossing

`ray-crossing-lost` gives the conditional equation, for equal-height origins a,b,

    (rayCrossingC(edge,a) && !rayCrossingC(edge,b))
      = (rayCrossingC(edge,a) && realPart(p0(edge)) <= realPart(b)).

No ordering premise on a,b is necessary. In the forward direction the existing
crossing supplies the vertical and height predicates; if b were still left of
the edge, those predicates reconstruct its crossing, contradicting its absence.
The reverse direction reuses `ray-crossing-right-excluded`. The equation can be
transported into crossing-index set differences without repeating this argument.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-lost | 3,344 | 5,121 | 42,893 |

Cumulative topology: 1,940,932 exported / 2,817,927 generated
steps, 24,575,317 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/crossing-lost-costs.json`.

The proof passes independent checking from bare one-universe axioms and the
saved theory, with four-step saved-result reuse. All 584 definition tests pass,
including the exact new statement; 583 topology proof entries are registered.
The full-suite checkpoint remains 392; subsequent additions were checked
individually.

Next use grid-neighbor and polygon-edge uniqueness to identify a singleton lost
index for a transverse local move. The parity toggle, vertex cancellation, and
global two-component separation are not yet established.

### A geometric witness for each crossing

`ray-crossing-trace` proves that rayCrossingC(edge,p) places
cpxPair(realPart(p0(edge)),imagPart(p)) in the axis trace of the edge.
It needs no additional grid or typing premise. The crossing predicate supplies
verticality and one of two half-open height spans. Vertical-segment coverage
handles the ascending span; segment reversal handles the descending span.
This gives the geometric witness needed to use grid-edge intersection lemmas.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-trace | 2,019 | 2,673 | 25,892 |

Cumulative topology: 1,942,951 exported / 2,820,600 generated
steps, 24,601,209 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/crossing-trace-costs.json`.

Independent replay passes for incremental and fresh construction, and saved
reuse takes four exported steps. Fresh construction, including its segment and
arithmetic prerequisites, exports 557,245 of 990,503 generated steps; this is
not the incremental cost of the new lemma. All 585 definition checks pass,
including its exact statement; 584 topology proof entries are registered.
The full-suite checkpoint remains 392, with later additions checked separately.

The local singleton crossing change, vertex cancellation, and global separation
remain to be proved. The witness lemma connects the ray predicates to the
existing geometric intersection infrastructure; it does not yet show that
only one indexed polygon edge crosses a local move.

### Lost crossings intersect the horizontal move

`ray-crossing-lost-intersection` takes equal-height origins a,b and a crossing
from a that is absent from b. It proves that the point
cpxPair(realPart(p0(edge)),imagPart(a)) belongs to both the edge trace and the
axis trace from a to b. No grid premise or extra order premise is required.
The lost-crossing equation gives the weak upper coordinate bound; the original
crossing gives the strict lower bound. Horizontal-segment coverage and the
previous ray-trace witness finish the proof. This connects crossing changes to
the existing grid-edge intersection lemmas.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-lost-intersection | 1,834 | 2,450 | 23,202 |

Cumulative topology: 1,944,785 exported / 2,823,050 generated
steps, 24,624,411 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/crossing-intersection-costs.json`.

Fresh and saved-theory proofs pass independent replay; saved-result reuse takes
four steps. All 586 definition checks pass, including the exact common-point
statement; 585 topology proofs are registered. The full-suite checkpoint
remains 392, with later additions checked individually.

Next use trace-intersection restrictions to exclude irrelevant lost crossings,
then identify the singleton index change. The parity-toggle and two-component
separation arguments remain unfinished.

### Crossing invariance across a disjoint horizontal move

`ray-crossing-disjoint-move` proves equality of ray-crossing predicates at
equal-height origins when the edge trace is disjoint from the move trace.
A shared preservation helper assumes a crossing is lost and contradicts
disjointness using `ray-crossing-lost-intersection`. Reversing the move trace
with `axis-trace-symmetric` lets the same helper establish the reverse
implication. The final result is a conditional equality suitable for rewriting.
No grid-validity premise is needed.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-disjoint-move | 3,278 | 4,519 | 42,075 |

Cumulative topology: 1,948,063 exported / 2,827,569 generated
steps, 24,666,486 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/crossing-disjoint-costs.json`.

The fresh and saved-theory certificates pass independent replay, and saved
reuse takes four steps. All 587 definition checks pass, including the exact
invariance statement; 586 topology proof entries are registered. The full-suite
checkpoint remains 392; subsequent additions were checked individually.

Next lift these facts to indexed polygon edges and isolate the single crossed
edge. Local parity toggling, vertex cancellation, and the two-component
separation argument remain unfinished.

### Indexed traces lie in the polygon trace

`polygon-edge-trace-contained` proves that an index in natSucc(length) selects
an edge whose axis trace is a subset of polygonTraceC. It requires no polygon
validity: successor membership splits the index into an ordinary step or the
normalized closing index. The ordinary case reuses `walk-edge-in-trace`; the
closing case uses the closing summand in the polygon-trace union. This is the
interface needed to transport disjointness from the whole polygon to each edge.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-edge-trace-contained | 4,234 | 21,794 | 52,446 |

Cumulative topology: 1,952,297 exported / 2,849,363 generated
steps, 24,718,932 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/indexed-trace-costs.json`.

Fresh and saved-theory certificates pass independent replay, with four-step
saved-result reuse. All 588 definition checks pass, including the exact trace
containment statement; 587 topology proofs are registered. The full-suite
checkpoint remains 392, with later proofs checked individually.

Generation has substantially more work than export here. A direct pointwise
congruence replacement was tested and rejected by the prover: axis traces need
binder-aware propagation. The verified binder-aware implementation is retained;
the generation/export gap has not been eliminated.

Next combine indexed trace containment with disjoint-move crossing invariance,
then isolate a singleton crossing change. Parity toggling and global separation
remain unfinished.

### Polygon crossing-set and parity invariance

`polygon-crossings-disjoint-move` proves equality of crossing-index sets for
equal-height origins when the connecting axis trace is disjoint from the whole
polygon trace. It transfers disjointness to each bounded indexed edge using
`polygon-edge-trace-contained`, applies `ray-crossing-disjoint-move`, and proves
both subset directions by membership. Set extensionality concludes equality.
`polygon-parity-disjoint-move` transports that equality through setParity,
without repeating the geometry. Neither statement requires polygon validity.

The containment interface explicitly rewrites specialized expanded edges back
to the named indexed-edge terms before applying disjointness lemmas.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-crossings-disjoint-move | 3,571 | 5,097 | 45,625 |
| polygon-parity-disjoint-move | 603 | 745 | 7,881 |

Increment: 4,174 exported / 5,842 generated steps, 53,506 bytes.
Cumulative topology: 1,956,471 exported / 2,855,205 generated
steps, 24,772,438 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/polygon-invariance-costs.json`.

Both fresh and saved-theory certificates pass independent replay, and saved
reuse takes four steps each. All 590 definition checks pass, including exact
statements of both invariances; 589 topology proof entries are registered.
The full-suite checkpoint remains 392, with later additions checked individually.

This establishes horizontal disjoint-move parity preservation. It does not yet
establish the singleton toggle across an edge, vertical-move invariance, vertex
cancellation, or global two-component separation.

### The combinatorial singleton toggle

`polygon-crossings-single-loss` assumes one bounded index k crosses from a but
not b, and every other bounded index has equal crossing predicates at a,b.
It proves crossings(w,a) = crossings(w,b) union {k}. The proof splits an
arbitrary membership witness into equality with k or inequality, uses the
supplied universal equality in the latter branch, and finishes by set
extensionality. No geometry is unfolded.

`polygon-parity-single-loss` establishes that k is absent from crossings(w,b),
uses the already proved finiteness of crossing sets, and applies the cardinal
library's `finite-parity-insert`. It transports the singleton set equality to
obtain parity(w,a) = not(parity(w,b)). The shared definition builder gives both
challenges exactly the same guard.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-crossings-single-loss | 5,924 | 8,182 | 75,081 |
| polygon-parity-single-loss | 1,216 | 1,665 | 15,811 |

Increment: 7,140 exported / 9,847 generated steps, 90,892 bytes.
Cumulative topology: 1,963,611 exported / 2,865,052 generated
steps, 24,863,330 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/single-loss-costs.json`.

Both proofs pass fresh and saved-theory independent replay, and four-step
saved-result reuse. All 592 definition checks pass, including the distinguished
index, bounded universal guard, and singleton/toggle conclusions; 591 topology
proofs are registered. The full-suite checkpoint remains 392, with subsequent
additions verified individually.

The combinatorial parity toggle is now established. It is not yet the geometric
edge-crossing theorem: still show that a local move across a polygon edge
changes exactly that index and leaves all others fixed. Vertical movement,
vertex cancellation, and global separation also remain unfinished.

### Parity flip from geometric isolation

`polygon-parity-isolated-crossing` assumes equal-height origins, a bounded
index whose crossing is lost, and disjointness of the move trace from every
other bounded indexed edge trace. It proves that polygon parity flips.
The proof applies `ray-crossing-disjoint-move` under the bounded quantifier,
then invokes `polygon-parity-single-loss`; it does not redo the finite-set
parity argument.

The new definition `polygonEdgeTraceC(w,k)` names the axis trace of
polygonEdgeC(w,k). Keeping this operation named under binders avoids premature
projection expansion into graph applications and choice bodies. An explicit
defining equation connects it to the edge-level disjointness theorem.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-parity-isolated-crossing | 2,493 | 3,700 | 31,697 |

Cumulative topology: 1,966,104 exported / 2,868,752 generated
steps, 24,895,027 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/isolated-crossing-costs.json`.

Fresh and saved-theory proofs pass independent replay, with four-step
saved-result reuse. All 593 definition checks pass, including the named trace,
isolation quantifier, and parity-flip conclusion; 592 topology proofs are
registered. The full-suite checkpoint remains 392, with later proofs checked
individually.

This is conditional on geometric isolation. It remains to establish that
premise for an actual local move across a simple polygon edge, including
uniqueness of the indexed edge. Vertical moves, vertex cancellation, and the
global two-component argument remain unfinished.

### Explicit vertical crossing step

`vertical-ray-crossing-step` uses X=((l,u),c), Y=((a,b),t). Under
l <= t < u and a < c <= b it proves that the vertical edge from (c,l) to (c,u)
crosses the ray from (a,t), but not the ray from (b,t). Coordinates are built
with cpxPair. No typing premises are necessary because the coordinate and
comparison operations normalize their inputs. The half-open height convention
is preserved, including the lower endpoint and excluding the upper endpoint.

The proof uses the existing cpxPair coordinate equations and comparison
normalization, builds the positive crossing predicate, and reuses
`ray-crossing-right-excluded` for the negative one.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| vertical-ray-crossing-step | 1,056 | 1,283 | 14,269 |

Cumulative topology: 1,967,160 exported / 2,870,035 generated
steps, 24,909,296 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/vertical-crossing-costs.json`.

Fresh and saved-theory proofs pass independent replay; saved-result reuse takes
four steps. All 594 definition checks pass, including the exact coordinate and
half-open inequalities; 593 topology proofs are registered. The full-suite
checkpoint remains 392, with later additions checked individually.

This supplies the distinguished crossing change for an explicitly constructed
vertical edge. To apply the isolated-crossing parity theorem to a concrete
polygon, the local move still needs disjointness from every other indexed edge
and uniqueness of the distinguished index. Vertex cancellation and global
separation remain unfinished.

### Uniqueness of oriented indexed edges

`polygon-edge-first` identifies the first projection of polygonEdgeC(w,k) with
graphApply(p1(w),k), without premises. `polygon-edge-injective` uses this and
`vertex-simple-injective` to show that two bounded indices of a vertex-simple
walk with equal oriented edge records are equal. Its index domain is the same
ordinal successor domain as the existing vertex injectivity theorem.

The proof preserves explicit projection equations at the specialization
interface, then reuses vertex injectivity rather than repeating its ordinal
comparison argument.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-edge-first | 23 | 47 | 292 |
| polygon-edge-injective | 534 | 649 | 6,534 |

Increment: 557 exported / 696 generated steps, 6,826 bytes.
Cumulative topology: 1,967,717 exported / 2,870,731 generated
steps, 24,916,122 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/edge-injective-costs.json`.

Both proofs pass fresh and saved-theory independent replay, plus four-step
saved-result reuse. All 596 definition checks pass, including the exact
projection and injectivity statements; 595 topology proofs are registered.
The full-suite checkpoint remains 392, with later additions checked separately.

This establishes oriented uniqueness only. To obtain uniqueness of an
unoriented polygon edge, reversed endpoint records must still be excluded,
including the closing-edge case. Local geometric isolation, vertex
cancellation, and global separation remain unfinished.

### Ordinary edges cannot reverse each other

`simple-walk-no-reverse-edges` rules out reversed endpoint values for two
ordinary indices i,j in the length of a vertex-simple walk. Vertex injectivity
turns those endpoint equalities into i=natSucc(j), natSucc(i)=j. Natural-index
successor membership then gives i in j and j in i, contradicting the existing
membership-asymmetry theorem. No grid or geometric intersection proof is needed.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| simple-walk-no-reverse-edges | 4,120 | 9,392 | 52,068 |

Cumulative topology: 1,971,837 exported / 2,880,123 generated
steps, 24,968,190 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/no-reverse-costs.json`.

Fresh and saved-theory certificates pass independent replay, with four-step
saved-result reuse. All 597 definition checks pass, including the exact index
bounds and reversed endpoint formula; 596 topology proofs are registered.
The full-suite checkpoint remains 392, with later additions checked individually.

The closing-edge case is still separate: it returns to index zero rather than
the successor of the last index. Excluding reversed duplicates involving that
edge and combining the cases will yield unoriented indexed-edge uniqueness.
Local isolation and global Jordan separation remain unfinished.

### Closing-edge distinctness extracted from the geometric proof

`simple-walk-closing-distinct` assumes a vertex-simple walk, 1 in its length,
and an ordinary edge index. It excludes both direct and reversed endpoint
agreement with the closing edge. Direct agreement contradicts the ordinary
index bound. Reversed agreement forces the index to zero and the length to
natSucc(0)=1, contradicting 1 in the length.

This argument was extracted from `simple-grid-closing-edge-intersection`.
That theorem now invokes the standalone combinatorial result rather than
repeating its vertex-injectivity and successor reasoning. No grid premise is
needed for the extracted theorem.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| simple-walk-closing-distinct | 3,691 | 6,489 | 46,902 |

Cumulative continuation: 1,975,528 exported / 2,886,612 generated
steps, 25,015,092 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/closing-distinct-costs.json`.

The new theorem passes fresh and saved-theory independent replay and four-step
saved-result reuse. The refactored `simple-grid-closing-edge-intersection` also
passes a fresh independent check (697,064 exported / 1,231,073 generated steps,
including all its prerequisites); this is a regression check, not an addition
to the continuation total. All 598 definition checks pass; 597 topology proofs
are registered. The full-suite checkpoint remains 392, with later additions
checked individually.

Ordinary reversed edges and both orientations of closing-edge duplicates are
now excluded by separate lemmas. Combining them over cyclic index cases is
still needed for the full unoriented-edge uniqueness interface. Local
isolation, vertex cancellation, and global separation remain unfinished.

### Unoriented indexed-edge uniqueness

`polygon-edge-unoriented-injective` combines the ordinary and closing-edge
cases: for a vertex-simple walk of length n with 1 in n, indices i,j in
succ(n) representing the same endpoint pair in either orientation are equal.
The bound includes the closing edge. The length restriction excludes a walk
whose ordinary edge and closing edge simply traverse the same segment in
opposite directions. No grid premise is needed.

Direct endpoint agreement uses vertex injectivity. Reversed agreement splits
each index into an ordinary index or the closing index: two ordinary indices
are excluded by `simple-walk-no-reverse-edges`, mixed cases by
`simple-walk-closing-distinct`, and two closing indices are already equal.
This exposes a single uniqueness interface for the geometric isolation proof.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-edge-unoriented-injective | 7,309 | 12,660 | 94,527 |

Cumulative continuation: 1,982,837 exported / 2,899,272 generated steps,
25,109,619 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/unoriented-costs.json`.

Fresh-axiom and saved-theory certificates pass independent replay; reusing
the saved result takes four exported steps. All 599 definition checks pass,
including the exact nontriviality premise and cyclic index bounds; 598 topology
proofs are registered. The full-suite checkpoint remains 392, with later
additions checked individually.

Geometric single-edge isolation, vertical movement and vertex cancellation,
and global separation into exactly two components remain to be proved.

### Intersection control for indexed polygon edges

Two new theorems transfer the geometric grid-edge results to the cyclic index
interface. Their common premise is gridPolygonC(w,grid), two indices i,j in
natSucc(length(w)), and i != j. In particular the closing index is included.

* `polygon-indexed-intersection`: the intersection of their named edge traces
  is contained in the endpoint set of edge j.
* `polygon-indexed-interior-disjoint`: the trace of edge i is disjoint from
  the interior of edge j.

The first theorem uses indexed-edge validity and unoriented injectivity to
exclude matching endpoints, then applies `grid-edges-distinct-intersection`.
The second uses the first theorem and the existing interior-membership law:
a common point would be an endpoint and would also be excluded from the
endpoint set. Neither proof repeats the ordinary/closing index case analysis.
Explicit kernel equations preserve named traces during specialization.
The interior constructor is registered in the consumer as well as the lemma
builder, so loading a saved theorem does not depend on builder side effects.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-indexed-intersection | 4,602 | 6,694 | 58,257 |
| polygon-indexed-interior-disjoint | 2,590 | 3,943 | 32,021 |
| Total | 7,192 | 10,637 | 90,278 |

Cumulative continuation: 1,990,029 exported / 2,909,909 generated steps,
25,199,897 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/indexed-intersection-costs.json`.

Both certificates pass independent checking from fresh axioms and from the
saved theory; saved-result reuse takes four exported steps each. All 601
challenge-definition checks pass, including exact bounds and conclusions;
600 topology proofs are registered. The full-suite checkpoint remains 392,
with later additions checked individually.

The next local-isolation step is a neighborhood of an interior point avoiding
all the other indexed edges. The existing compact-point separation and
finite-family point-separation lemmas can supply this after assembling the
other-edge family. This neighborhood is not yet proved here. Vertical
movement, vertex cancellation, and global exactly-two-component separation
also remain unfinished.

### A neighborhood isolating an indexed edge interior

The definitions now name `polygonOtherEdgesC(w,k)`, the image of all cyclic
indices except k under the indexed-trace function, and `polygonOtherTraceC(w,k)`,
its union. These definitions also make sense for invalid walks and indices;
finiteness requires no polygon premise.

`polygon-edge-local-isolation` assumes a grid polygon, a cyclic index k, and
an interior point p of that edge. It proves
`pointSeparatedC(p, polygonOtherTraceC(w,k))`: there exists an open set
containing p and disjoint from every other indexed edge trace.

The proof uses the finite other-edge family, compactness of each axis trace,
and the preceding indexed interior-disjointness theorem. Compact-point
separation avoids each trace; finite-family separation then avoids the union.
It does not prove a new compactness theorem for the union or repeat any
ordinary/closing-edge case analysis. The implementation is in
`prover/jordan/edge-isolation.inc`.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-other-edges-finite | 2,177 | 3,413 | 26,505 |
| polygon-edge-trace-compact | 25 | 44 | 324 |
| polygon-edge-local-isolation | 5,326 | 7,915 | 67,610 |
| Total | 7,528 | 11,372 | 94,439 |

Cumulative continuation: 1,997,557 exported / 2,921,281 generated steps,
25,294,336 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/isolation-costs.json`.

All three certificates pass independent replay from fresh axioms and saved
theory. Saved-result reuse takes four exported steps each. All 604 definition
checks pass, including the other-edge family and the exact isolation premise;
603 topology proofs are registered. The full-suite checkpoint remains 392,
with later additions checked individually.

The next step is to choose a short horizontal crossing inside the open
isolating neighborhood and apply the existing isolated-crossing parity law.
Vertical movement and vertex cancellation, global exactly-two-component
separation, and passage from polygons to arbitrary simple closed curves
remain unfinished.

### Parity change from one other-edge-union disjointness fact

`polygon-other-trace-inclusion` proves that index j in natSucc(length(w)),
with j != k, has its edge trace contained in polygonOtherTraceC(w,k).
It introduces the selected index into the trace image and then into its union.
There is no polygon validity premise and no bound on the omitted index k.

`polygon-parity-other-trace-crossing` now accepts one geometric premise:
the horizontal move is disjoint from polygonOtherTraceC(w,k). Together with
equal endpoint heights, the bound on k, a crossing at the first endpoint and
no crossing at the second, this gives opposite polygon parities. The proof
restricts disjointness using the inclusion lemma and invokes the existing
quantified isolated-crossing theorem. It repeats no geometric case splits.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-other-trace-inclusion | 2,621 | 3,986 | 32,374 |
| polygon-parity-other-trace-crossing | 3,140 | 4,541 | 39,959 |
| Total | 5,761 | 8,527 | 72,333 |

Cumulative continuation: 2,003,318 exported / 2,929,808 generated steps,
25,366,669 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/other-crossing-costs.json`.

Both certificates pass independent replay from fresh axioms and saved theory;
saved-result reuse takes four exported steps each. Fresh replay also exposed
an order dependency in `polygon-parity-isolated-crossing`: a previously
registered indexed-edge constructor can leave projections intact. Its trace
conversion now handles either that form or the opened pair explicitly.
The original isolated-crossing challenge passes a separate fresh regression
check. All 606 definition checks pass; 605 topology proofs are registered.
The full-suite checkpoint remains 392, with later additions checked individually.

This connects the other-edge union to parity. Constructing a sufficiently
short horizontal segment inside the isolating neighborhood is still needed;
the new theorem assumes that segment and its crossing conditions. Vertical
movement, vertex cancellation, global separation, and arbitrary-curve passage
also remain unfinished.

### Positive-radius isolation and segment restriction

`point-separated-ball` converts an open avoiding neighborhood into a real,
strictly positive radius whose ball avoids the same set. It uses the existing
ball-basis definition of openness and disjointness under taking subsets.
`polygon-edge-isolating-ball` specializes this to the neighborhood supplied
by `polygon-edge-local-isolation`, retaining its exact polygon, cyclic-index,
and edge-interior premises.

`axis-trace-avoiding-ball` then restricts disjointness to an axis-aligned
segment whose endpoints lie in the ball, using `axis-trace-ball`. Neither
the point-separation lemma nor the segment lemma is specific to polygons.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| point-separated-ball | 4,261 | 5,753 | 53,928 |
| polygon-edge-isolating-ball | 56 | 82 | 728 |
| axis-trace-avoiding-ball | 181 | 237 | 2,325 |
| Total | 4,498 | 6,072 | 56,981 |

Cumulative continuation: 2,007,816 exported / 2,935,880 generated steps,
25,423,650 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/isolating-ball-costs.json`.

All three proofs pass independent replay from fresh axioms and saved theory;
saved-result reuse costs four exported steps each. All 609 definition checks
pass, including positivity and the disjointness orientation; 608 topology
proofs are registered. The full-suite checkpoint remains 392, with later
additions checked individually.

Choosing two points on opposite horizontal sides of a vertical edge inside
this ball remains to be proved. Once those endpoint inequalities and ball
memberships are available, the segment restriction supplies the disjointness
premise of `polygon-parity-other-trace-crossing`. Vertical movement, vertex
cancellation, global separation, and arbitrary-curve passage remain unfinished.

### Constructing a horizontal straddling segment

`horizontal-ball-straddle` supplies two real coordinates a,b with
 a < realPart(p) < b for any positive-radius ball about p. Both corresponding
points cpxPair(a,imagPart(p)) and cpxPair(b,imagPart(p)) belong to that ball.
The proof uses real density in the intervals (s-r,s) and (s,s+r), where
s=realPart(p), followed by the existing strict absolute-distance bounds and
ball-coordinate characterization. The two witnesses are packed in one pair.
There is no extra complex-typing premise on p.

`horizontal-avoiding-straddle` retains the real coordinates, strict side
inequalities, and ball memberships, and additionally proves that the entire
axis trace between these points avoids a set disjoint from the ball.
Equal imaginary coordinates give alignment; `axis-trace-avoiding-ball`
supplies the segment conclusion.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| horizontal-ball-straddle | 4,340 | 6,181 | 55,706 |
| horizontal-avoiding-straddle | 3,415 | 4,388 | 43,376 |
| Total | 7,755 | 10,569 | 99,082 |

Cumulative continuation: 2,015,571 exported / 2,946,449 generated steps,
25,522,732 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/straddle-costs.json`.

Both proofs pass independent replay from fresh axioms and saved theory;
saved-result reuse takes four exported steps each. All 611 definition checks
pass, including strict sidedness, shared height, and segment disjointness;
610 topology proofs are registered. The full-suite checkpoint remains 392,
with later additions checked individually.

The segment now exists. Next, specialize its center to an interior point of
a vertical polygon edge, transfer the endpoint inequalities to the crossing
predicate, and apply the other-edge-union parity theorem. The polygon-local
parity conclusion is not yet proved here. Vertical movement, vertex
cancellation, global separation, and arbitrary-curve passage remain unfinished.

### Constructed local parity change at an upward vertical polygon edge

`vertical-isolated-crossing` takes l<t<u and separation of cpxPair(c,t)
from an obstacle. It constructs real a<c<b for which the upward vertical
edge ((c,l),(c,u)) crosses the rightward ray from (a,t) but not from (b,t),
and the horizontal trace between these points avoids the obstacle. The proof
uses the avoiding-ball straddle and `vertical-ray-crossing-step`; coordinate
normalization is discharged by the complex-pair interface.

`polygon-vertical-local-parity` specializes this to an indexed polygon edge
which equals that explicit upward vertical endpoint pair. It assumes real
l,u,c,t, strict interior height, polygon validity, and the cyclic index bound.
The interior-point lemma supplies polygon isolation, then the constructed
crossing facts are transported through the indexed-edge equation and fed to
`polygon-parity-other-trace-crossing`. Its paired witness retains realness,
strict opposite sides, disjointness of the joining trace from all other
edges, and equality of one endpoint's parity with the negation of the other's.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| vertical-isolated-crossing | 4,558 | 5,824 | 58,160 |
| polygon-vertical-local-parity | 5,293 | 7,230 | 67,452 |
| Total | 9,851 | 13,054 | 125,612 |

Cumulative continuation: 2,025,422 exported / 2,959,503 generated steps,
25,648,344 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/vertical-local-costs.json`.

Both proofs pass independent replay from fresh axioms and saved theory;
saved-result reuse takes four exported steps each. All 613 definition checks
pass, including the real coordinate premises, index bound, strict interior
height, edge equation, and parity conclusion; 612 topology proofs are
registered. The full-suite checkpoint remains 392, with later additions
checked individually.

The local parity change is now proved for upward vertical edges. Membership
of the constructed endpoints in the full polygon complement remains to be
established; disjointness from the other-edge union alone is not that result.
Reversed orientation, vertical movement and vertex cancellation, global
separation, and arbitrary-curve passage also remain unfinished.

## Cyclic trace coverage

`polygon-indexed-containment` proves that containment of every cyclic edge in
one set implies containment of the full polygon trace. It handles the closing
edge explicitly, and obtains the initial vertex from that edge before applying
the reusable walk-containment theorem.

`polygon-trace-split-cover` specializes this to the union of one selected edge
and `polygonOtherTraceC`. The selected index need not be in range: every actual
edge either has that index or belongs to the other-edge union.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-indexed-containment | 5,212 | 7,709 | 66,175 |
| polygon-trace-split-cover | 4,485 | 6,590 | 55,742 |
| Total | 9,697 | 14,299 | 121,917 |

Cumulative continuation: 2,035,119 exported / 2,973,802 generated steps,
25,770,261 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/edge-coverage-costs.json`.

Both proofs pass independent replay from fresh axioms and saved theory;
saved-result reuse takes four exported steps each. All 615 definition checks
pass, with exact statements checked for the new challenges; 614 topology proofs
are registered. The full-suite checkpoint remains 392; subsequent additions
were checked individually.

The next local step is to exclude the selected vertical edge at the strict
side points, and combine this with other-edge avoidance and trace coverage to
prove polygon-complement membership. Global parity invariance, exactly two
components, and passage to arbitrary Jordan curves remain unproved.

## Opposite parity inside the polygon complement

`axis-trace-vertical-coordinate` proves that a point of an axis trace whose
endpoints have equal real coordinates has that same real coordinate. It needs
neither a grid assumption nor endpoint typing, and uses the existing vertical
segment coordinate theorem rather than reopening the parameterization.

`polygon-vertical-complement-parity` strengthens the local vertical-edge
construction: the two real side coordinates straddle the edge, the resulting
complex points both belong to `cpxComplement(polygonTraceC(w))`, and their
crossing parities are opposite. Its premises are those of
`polygon-vertical-local-parity`, including the valid grid polygon, bounded edge
index, real coordinates, strict interior height, and upward vertical edge
identity.

For each endpoint, strict horizontal displacement contradicts the selected
edge's fixed real coordinate. The horizontal connecting trace avoids the
other-edge union, so its endpoints do too. The cyclic trace-coverage theorem
then excludes the full polygon trace. Complex-pair validity supplies the
ambient-plane membership required by the complement definition.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| axis-trace-vertical-coordinate | 1,225 | 1,656 | 15,413 |
| polygon-vertical-complement-parity | 11,127 | 15,490 | 142,832 |
| Total | 12,352 | 17,146 | 158,245 |

Cumulative continuation: 2,047,471 exported / 2,990,948 generated steps,
25,928,506 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/complement-witness-costs.json`.

Both certificates pass independent checking from fresh axioms and saved theory.
Saved-result reuse takes four exported steps each. All 617 definition checks
pass, including exact printed statements; 616 topology proofs are registered.
The full-suite checkpoint remains 392, with subsequent additions verified
individually.

This proves existence of opposite-parity complement points beside an upward
vertical edge. It does not yet show they lie in different connected components:
that requires parity invariance along paths, including vertical movement and
vertex cancellation. Reversed edge orientation, global two-component
separation, and passage to arbitrary Jordan curves remain unfinished.

## Endpoint-height indicators

`ray-crossing-height-form` exposes the half-open convention as an XOR:

```
rayCrossingC((p,q),z) =
  (realPart(p) = realPart(q)) && (realPart(z) < realPart(p)) &&
  ((imagPart(p) <= imagPart(z)) xor (imagPart(q) <= imagPart(z))).
```

The equation is unconditional and preserves both edge orientations, including
the degenerate equal-height case. Its proof expands only strict comparison,
then uses a two-atom Boolean identity. This exposes the endpoint indicators
needed for cyclic vertex cancellation without changing the crossing definition.

`ray-crossing-height-invariant` states that equal horizontal origin coordinates
and unchanged endpoint-height indicators imply equal crossing predicates.
It uses the previous equation by congruence. Retaining the named crossing and
XOR constructors during specialization saves 449 exported steps relative to
unfolding them in this proof.

`polygon-crossings-invariant` lifts equality of the crossing predicates at every
bounded cyclic index to equality of the crossing sets. It needs no polygon
simplicity or geometry premise; future geometric movement lemmas can supply
only the pointwise premise and reuse the set-extensionality work.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-height-form | 781 | 1,083 | 10,458 |
| ray-crossing-height-invariant | 1,913 | 3,276 | 23,913 |
| polygon-crossings-invariant | 2,433 | 3,362 | 30,333 |
| Total | 5,127 | 7,721 | 64,704 |

Cumulative continuation: 2,052,598 exported / 2,998,669 generated steps,
25,993,210 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/height-indicator-costs.json`.

All three proofs pass independent checking from fresh axioms and saved theory;
saved-result reuse takes four exported steps each. All 620 definition checks
pass, including exact new statements; 619 topology proofs are registered.
The full-suite checkpoint remains 392; later additions were checked individually.

These are algebraic interfaces, not yet a proof of vertical path invariance.
One still has to establish indicator stability in vertex-free height gaps and
parity cancellation when vertex heights are passed. In the latter case the
crossing sets can change, so equality of sets alone cannot handle it.
Global component separation and arbitrary-curve passage remain unfinished.

## Vertical movement through a vertex-free height gap

`real-threshold-gap` proves that, for a <= b and t outside (a,b], the two
indicators t <= a and t <= b are equal. The forward implication is order
transitivity; the reverse is a Boolean consequence of exclusion from the
half-open gap. The statement uses totalized comparisons and needs no typing
premise.

`ray-crossing-vertical-gap` applies this at both endpoint heights and invokes
the endpoint-indicator theorem. `polygon-crossings-vertical-gap` quantifies
that argument over all cyclic edge indices and reuses crossing-set
extensionality. `polygon-parity-vertical-gap` follows by congruence. All four
preserve the exact half-open convention: the forbidden region is
(old height, new height], rather than the closed interval or its open interior.
No grid-polygon assumption is needed for these implications.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| real-threshold-gap | 1,599 | 2,499 | 20,150 |
| ray-crossing-vertical-gap | 364 | 498 | 4,740 |
| polygon-crossings-vertical-gap | 2,243 | 3,245 | 28,524 |
| polygon-parity-vertical-gap | 480 | 600 | 6,219 |
| Total | 4,686 | 6,842 | 59,633 |

Cumulative continuation: 2,057,284 exported / 3,005,511 generated steps,
26,052,843 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/vertical-gap-costs.json`.

The quantified proof exposed two shared infrastructure problems. Context
normalization now preserves the requested left endpoint when an imported
unary application is an older alias. Binder evaluation propagates through
p0/p1 while retaining folds in their operands, instead of expanding the
whole operand through the lower-level context normalizer. Focused regressions
cover the unary alias and both projections. No kernel or axiom change is used.

All four proofs pass independent checking from fresh axioms and saved theory;
saved-result reuse takes four exported steps each. All 624 definition checks
pass, including exact statements; 623 topology proofs are registered.
Context (156), first-order (180), indexed-union context (10), and quantifier
(397) checks pass. The previous complement-witness proof also passes fresh
independent replay: 1,247,340 exported / 2,146,608 generated steps, including
its prerequisites (the previous recorded fresh run was 1,229,783 / 2,142,307).
This infrastructure change is a correctness fix, not a claim of reduced cost
for that previous proof. The full-suite checkpoint remains 392; subsequent
additions were verified individually.

Vertical movement without endpoint-height transitions is now covered.
Crossing vertex heights still requires cancellation: the crossing sets may
change while their parity stays fixed. Global path invariance, component
separation, and passage to arbitrary Jordan curves remain unfinished.

## Parity addition and disjoint union

The next cancellation prerequisite is shared library algebra, outside the
topology module:

* Arithmetic `nat-parity-add` proves
  `natParity(intAdd(toNat X,toNat Y)) = xor(natParity X,natParity Y)`.
  Induction follows natural successor: successor toggles parity and XOR
  transports a toggle in either input. Normalization makes the final equation
  unconditional.
* Cardinal `finite-parity-disjoint-union` proves
  `finite X && finite Y && disjoint(X,Y)` implies
  `setParity(union2(X,Y)) = xor(setParity X,setParity Y)`.
  This transports the existing disjoint-union cardinality equation through
  natural parity; it does not repeat cardinal enumeration or finite induction.

| Shared support | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| nat-parity-add | 5,472 | 8,339 | 70,390 |
| finite-parity-disjoint-union | 1,078 | 1,369 | 13,779 |
| Total | 6,550 | 9,708 | 84,169 |

Measured after the vertical-gap theory. These are shared arithmetic/cardinal
support costs and are **not added** to the separate topology continuation
series. See `build/jordan/parity-union-costs.json`. Both proofs also pass
independent replay from bare finitary axioms, and saved-result reuse takes four
steps. The previous fresh vertical-gap topology proof still passes replay.

All 128 arithmetic definition/proof tests pass, including saved continuation;
all 51 cardinal definition tests pass. The cardinal proof suite independently
checked all individual and sequential certificates, then failed its existing
`natural-cardinal < 58,000` size bound at 71,435 exported steps. A comparison
binary without the recent projection-evaluation change also fails that bound,
at 70,631 steps. The threshold is unchanged; the broader cost regression is
not explained by that projection fix, and the whole cardinal suite must not be
reported as passing. This does not invalidate the independently checked new
parity certificates.

The new union law supplies parity composition for later cancellation of
incident-edge changes. Vertex cancellation itself, global path invariance,
component separation, and arbitrary-curve passage remain unproved.

## Symmetric difference and parity cancellation

The on-demand definition `symmetricDifference(X,Y)` (printed `X △ Y`) is
`union2(select(X,b. not(in(b,Y))), select(Y,b. not(in(b,X))))`.
It belongs to the shared auxiliary definitions and introduces no axiom.

Three new cardinal-library interfaces are proved:

* `symmetric-difference-membership`: membership in `X △ Y` is XOR of
  membership in X and Y, with no finiteness premise.
* `finite-parity-symmetric-difference`: for finite X,Y, their symmetric
  difference is finite and its parity is `xor(setParity(X),setParity(Y))`.
* `finite-parity-equality`: for finite X,Y, the proposition that their
  parities are equal is equal to `not(setParity(X △ Y))`.

The parity proof uses the disjoint decompositions
`X union Y = X union (Y minus X) = Y union (X minus Y)`.
The two differences are disjoint finite subsets. Solving the decomposition
parity equations and cancelling the repeated union parity proves the result;
no new induction or cardinal enumeration is performed. The final equality
criterion uses roundedness of set parity and the general Boolean equality
interface, rather than treating arbitrary Boolean values as propositions.

| Shared support | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| symmetric-difference-membership | 2,901 | 4,382 | 35,225 |
| finite-parity-symmetric-difference | 7,951 | 12,516 | 102,823 |
| finite-parity-equality | 1,176 | 1,918 | 14,482 |
| Total | 12,028 | 18,816 | 152,530 |

These measurements extend the saved parity-union theory. With that previous
phase, the new cancellation support totals 18,578 exported / 28,524 generated
steps and 236,699 bytes. It is tracked separately from topology continuation
costs in `build/jordan/symmetric-parity-costs.json`.

All three proofs pass independent replay both from bare finitary axioms and
saved theory; saved-result reuse takes four steps. All 54 cardinal definition
checks pass, including exact printed statements and definition-only/reuse
checks. The previously recorded cardinal-suite size-limit failure remains
unresolved; no passing claim is made for that whole suite.

To obtain geometric vertex cancellation, the changed crossing indices must
still be shown to have even parity. The new equality criterion then transfers
that to the two crossing sets. Global path invariance, component separation,
and arbitrary-curve passage remain unfinished.


### Two changed crossing indices

The shared cardinal library now proves `setParity(singleton X) = true`
and `X != Y -> setParity(upair(X,Y)) = false`. They use finite insertion
parity, rather than reevaluating cardinalities.

For a walk `X`, pack `Y = ((i,j),(a,b))`. The new polygon challenges assume
that `i,j` are distinct bounded edge indices and, for every bounded index
`k`, crossing at `a` differs from crossing at `b` exactly when
`k` belongs to `upair(i,j)`. `polygon-crossings-two-changes` identifies the
symmetric difference of the crossing sets with this pair.
`polygon-parity-two-changes` applies the shared finite-parity equality
criterion to conclude equal polygon parity.

| Incremental theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| set-parity-singleton | 2,924 | 4,566 | 35,893 |
| set-parity-distinct-pair | 3,006 | 4,609 | 36,902 |
| polygon-crossings-two-changes | 5,268 | 7,196 | 67,660 |
| polygon-parity-two-changes | 892 | 1,181 | 11,104 |

The first two extend the saved symmetric-parity library: 5,930 exported /
9,175 generated steps, 72,795 bytes. The polygon continuation costs 6,160
exported / 8,377 generated steps, 78,764 bytes. These are incremental costs,
not costs of rebuilding the prerequisite library. Reports are saved under
`build/jordan/{pair-parity,two-changes}-costs.json`.

All four proofs pass independent checking from fresh axioms and saved theory;
saved-result reuse exports four steps. Definition tests pass for all 56
cardinal challenges and 626 topology challenges. The full topology proof
suite was not rerun at this milestone.

This establishes conditional two-index cancellation, not the geometric
vertex-crossing premise. Proving that premise, global path invariance,
component separation, and passage to arbitrary simple closed curves remain.


### Endpoint changes during a vertical move

`real-threshold-change` proves, under `a <= b`,
`xor(t <= a, t <= b) = (a < t && t <= b)`.
`ray-crossing-vertical-change` then expresses the XOR of an edge's
crossings at vertically aligned origins of increasing height as
`verticalEdge && raySide && xor(endpoint0InGap, endpoint1InGap)`.
The gap is precisely `(oldHeight,newHeight]`; endpoint equalities are included
with the same convention as the original crossing definition. No polygon
simplicity or nondegenerate-edge premise is needed for this edge identity.

The proof uses order transitivity, the existing crossing height form, and
Boolean identities. Factoring the common edge conditions before rearranging
endpoint XORs reduced the combined certificate from 11,765 to 8,553 exported
steps (16,629 to 14,261 generated). These combined measurements include the
threshold helper; individually saved theorem boundaries give the following
incremental costs from the previous two-change state:

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| real-threshold-change | 1,868 | 3,429 | 24,040 |
| ray-crossing-vertical-change | 7,563 | 11,781 | 101,439 |
| Total | 9,431 | 15,210 | 125,479 |

Both pass independent replay from fresh axioms and from saved theory, as well
as four-step saved-result reuse. All 628 definition challenges pass the
scope, exact-statement, definition-only, reuse, stream and universe checks.
The full topology proof suite has not been rerun at this milestone.

For global vertical cancellation, a corner must not be treated as necessarily
toggling two incident edges: a horizontal run can connect the two changing
vertical edges. The endpoint formula exposes the terms to cancel, but the
geometric connection between endpoint side tests along horizontal runs and
a move disjoint from the polygon still needs proof. Global parity invariance,
exactly two components, and the passage to arbitrary curves remain open.


### Horizontal edges during vertical motion

`horizontal-edge-vertical-intersection` constructs the common point
`cpxPair(realPart(a),imagPart(u))` for an edge `(u,v)` and move `(a,b)`.
Its premises are horizontal/vertical alignment,
`realPart(u) <= realPart(a) < realPart(v)`, and
`imagPart(a) < imagPart(u) <= imagPart(b)`. Both trace-membership conclusions
follow from the existing segment-cover theorems; the proof does not add any
geometric assumption.

`horizontal-edge-gap-sides` proves that a horizontal edge disjoint from a
vertical move, with its height in the move's half-open gap, has equal side
tests `realPart(a) < realPart(u)` and `realPart(a) < realPart(v)`.
A failed implication gives the explicit intersection above, contradicting
disjointness. The same argument with reversed endpoints gives the other
direction; trace symmetry transports disjointness. This handles horizontal
runs in the forthcoming endpoint cancellation without assuming that a single
corner necessarily changes two vertical-edge crossings.

| Incremental theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| horizontal-edge-vertical-intersection | 2,438 | 3,189 | 30,997 |
| horizontal-edge-gap-sides | 4,110 | 5,535 | 52,945 |
| Total | 6,548 | 8,724 | 83,942 |

Costs extend the saved vertical-change theory. Both theorems pass independent
checking from fresh axioms and saved theory, and four-step saved-result reuse.
All 630 topology definition challenges pass. The full topology proof suite
has not been rerun. The measurements are recorded in
`build/jordan/horizontal-gap-costs.json`.

Next, combine the endpoint gap and side tests into one endpoint contribution.
For vertical edges, crossing change is the XOR of these contributions; for
horizontal edges disjoint from the move, the contributions agree. Their XOR
should then telescope around the cyclic walk. The finite cyclic parity lemma
and this assembly remain to be proved, followed by the global component and
arbitrary-curve arguments.


### A uniform edge endpoint law

The named definition `rayEndpointChangeC(v,(a,b))` is
`realPart(a) < realPart(v) && (imagPart(a) < imagPart(v) && imagPart(v) <= imagPart(b))`.
It records the side test and half-open height-gap test at a vertex. It is a
binary, nonbinding definition in `definitions/grid.c`, available independently
of the proofs.

`horizontal-edge-endpoint-change` proves equality of these contributions
at the endpoints of a horizontal edge disjoint from a vertical move. The
height-gap premise is no longer needed: each contribution already contains
it. The proof reuses `horizontal-edge-gap-sides` in each implication direction.

`ray-crossing-endpoint-change` combines the vertical and horizontal cases.
For an axis-aligned edge disjoint from an upward vertical move,
`xor(cross(edge,a),cross(edge,b)) = xor(endpoint(v0,(a,b)),endpoint(v1,(a,b)))`.
The vertical case factors the common side test. The horizontal case uses
equal contributions and excluded crossings. This theorem requires neither
polygon simplicity nor a separate nondegeneracy premise.

| Incremental theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| horizontal-edge-endpoint-change | 2,651 | 3,772 | 33,820 |
| ray-crossing-endpoint-change | 4,898 | 7,284 | 63,173 |
| Total | 7,549 | 11,056 | 96,993 |

The costs extend the saved horizontal-gap theory. Exporting the final result
without the intermediate saved-theorem boundary uses 6,469 exported / 9,491
generated steps. Both individual theorems pass independent replay from fresh
axioms and saved theory, plus four-step saved-result reuse. All 632 topology
definition challenges pass; the full topology proof suite was not rerun.
Reports are in `build/jordan/endpoint-law-costs.json`.

The next algebraic prerequisite is finite-sequence parity telescoping:
the parity of indices at which adjacent Boolean values differ equals the
XOR of the first and last values. A closed sequence therefore gives even
parity. Applying this to the named endpoint contributions will establish
vertical polygon-parity invariance; that assembly and the remaining global
Jordan arguments are still unproved.


### Finite-sequence parity support

`finite-parity-conditional-insert` proves, for finite `A` and `x` outside `A`,
`setParity(ite(C,union2(A,singleton(x)),A)) = xor(setParity(A),roundBool(C))`.
The variables are packed as `X=(A,x), Y=C`. It transports the existing
insertion parity law through the binder-aware `ite` interface, then applies
a two-atom Boolean equation. No case split or new axiom is used.

The named `sequenceChanges(n,F)` selects the indices below `toNat(n)` at
which `roundBool(graphApply(F,k))` and
`roundBool(graphApply(F,natSucc(k)))` differ.
`sequence-changes-membership` exposes precisely that bounded predicate.
No function-typing or Boolean-valuedness premise is required; graph application
is total and its values are rounded explicitly.

| Shared support | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| finite-parity-conditional-insert | 2,175 | 3,394 | 27,515 |
| sequence-changes-membership | 2,100 | 3,512 | 25,927 |
| Total | 4,275 | 6,906 | 53,442 |

These incremental costs extend the saved endpoint-law theory and are tracked
as reusable cardinal support, not geometric proof cost. Both pass independent
replay from fresh finitary axioms and saved theory, plus four-step saved-result
reuse. All 58 cardinal definition checks pass. The earlier full cardinal-suite
performance-limit failure has not been addressed here.

The sequence parity induction, its cyclic specialization, and its application
to polygon endpoint contributions remain to be proved. The new conditional
insertion law supplies the parity step once the selected-prefix decomposition
is established. No sequence-telescoping or Jordan theorem is claimed yet.


### Selected-prefix successor decomposition

The generic set-algebra API now has `set_select_insert(A,P,x)`:
`select(A union {x},P) = ite(let(x,P),select(A,P) union {x},select(A,P))`.
It derives the equation from indexed-union insertion and conditional
singletons, keeping the predicate body shared. No freshness premise is needed
for this set equation. The direct graph-function/binder suite passes all 146
checks, including the new equation.

`sequence-changes-step` specializes that equation to the selected index prefix.
Under `natural(n)`, the changes below `succ(n)` are the old changes, with `n`
adjoined exactly when the rounded graph values at `n` and `natSucc(n)` differ.
The proof normalizes the two prefix bounds using existing natural-successor
and `toNat` identity laws, then uses the generic set equation.

The incremental proof exports **7,723 steps** from **11,206 generated steps**,
occupying **97,138 bytes**, extending the saved sequence-membership theory.
This includes preparation of the generic selection-insertion support; it is
not a per-index cost. Fresh-finitary, saved-theory, and four-step saved-result
reuse certificates all pass independent checking. All 59 cardinal definition
checks pass. The full cardinal proof suite was not rerun; its earlier size
limit issue remains separate. Measurements are in
`build/jordan/sequence-step-costs.json`.

The selected-prefix step and conditional parity insertion law are now both
available. The full parity induction still needs its base, finite-prefix and
fresh-index facts, and the XOR cancellation with the induction hypothesis.
The cyclic application and global Jordan result remain unproved.


### Empty and finite change-index prefixes

`sequence-changes-zero` proves `sequenceChanges(0,F) = 0`. Its general
set-algebra support is `set_select_empty(P)`, derived by unfolding selection
once and applying the existing empty indexed-union law.

`sequence-changes-bounds` proves, under `natural(n)`, that
`sequenceChanges(n,F)` is finite and does not contain `n`. It uses the selected
set's inclusion in `toNat(n)`, the existing natural-cardinality theorem and
finite-subset theorem, and membership irreflexivity for the fresh-index fact.
Cardinality is kept folded during object substitution; the proof does not
reopen cardinal enumeration or choice.

| Incremental theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| sequence-changes-zero | 55 | 88 | 707 |
| sequence-changes-bounds | 3,119 | 4,548 | 38,312 |
| Total | 3,174 | 4,636 | 39,019 |

The measurements extend the saved sequence-step state. Both results pass
independent replay from fresh finitary axioms and saved theory, and four-step
saved-result reuse. All 148 graph-function/binder checks and all 61 cardinal
definition checks pass. This is not a full cardinal-proof-suite rerun.
Reports are in `build/jordan/sequence-bounds-costs.json`.

The induction prerequisites are now proved: empty prefix, selected-prefix
successor decomposition, finite/fresh-index conditions, and conditional
insertion parity. Closing natural induction with endpoint XOR cancellation
is the next step; no sequence-telescoping or global Jordan theorem is claimed.


## Former plan

# Jordan curve theorem: implementation and proof plan

Status: definitions and 623 metric/open-set/continuity/interval/path/rectilinear/polygon proofs are implemented
and independently replayed. **Plane connectedness is proved; Jordan is not proved yet.**
This document describes the remaining development; no axioms have been added.
See [README.md](README.md) for the proof commands and measurements.

## Build and inspect the statement

```sh
make build-axioms print-dump definitions/build-jordan-challenge
mkdir -p build/jordan
./build-axioms --universes 1 build/jordan/axioms.umd
./definitions/build-jordan-challenge jordan-curve \
  build/jordan/axioms.umd build/jordan/challenge.umd
./print-dump --math build/jordan/challenge.umd

./definitions/build-jordan-challenge --list
make check-jordan-definitions
```

The builder also accepts a developed theory dump, reuses definitions by metadata,
and supports `-` for input/output. The `--all` catalog contains 624 challenges:
metric laws, ambient and relative openness, constant/nonexpansive/real-axis
continuity, elementary connectedness and connected unions, closed-interval
membership/endpoints/nonemptiness/supremum containment, interval connectedness, local characterization of relative openness, continuous
preimages of open sets, the pairwise connected-subset criterion, real-axis connectedness and coordinate
curves, plane connectedness, interval compactness, indexed and relative-open covers,
canonical ambient open representatives, and compactness of continuous images.
Jordan remains statement-only.
490 are proved milestones, not a complete list of the lemmas Jordan needs.

One universe suffices to define the sets of reals and complexes. No assumption that
these sets belong to that universe is needed here: function graphs, power sets,
and families of subsets can be constructed in the ambient set theory. Universe
zero is rejected before an output dump is written.

## Representation and exact statement

`definitions/plane-topology.[ch]` contains the reusable topology interface;
`definitions/jordan.[ch]` contains the curve-specific definitions and challenge
catalog. Both use the definition library, with no prover dependency.

Functions are ordinary set graphs with the existing logical `pair` as their graph
entry constructor. `mapRC(F)` says `function(F)`, `domain(F) = reals`, and
`funImage(F) ⊆ complexes`. Evaluation is the existing `graphApply(F,t)`.
Consequently we quantify over a graph object, not over a new opaque operation or
an unexpressed class of functions. `functionGraph` remains the constructor for
specific functions given by a binder body.

The metric is

```text
realAbs(x) = realMax(x, realNeg(x))
d(z,w) = max(abs(realPart(z-w)), abs(imagPart(z-w)))
```

This is the sup metric on the plane. It avoids square roots, and its balls are open
squares. Metric laws on arbitrary objects use `toCpx`: zero distance means equality
of normalized inputs. All topological sets are explicitly subsets of `complexes`.
Proving equivalence with the usual Euclidean topology is a library milestone;
it can use squared Euclidean norm bounds without implementing square root.

`cpxBall(z,r) = {w ∈ complexes : d(w,z) < r}`. `openC(S)` says that `S` is a
subset of the plane and every member has a positive real-radius ball inside `S`.
`openInC(A,S)` means `A ⊆ S` and `A = S ∩ U` for some open planar `U`.
`connectedC(S)` excludes a partition of `S` into two nonempty disjoint relatively
open pieces. Empty sets are allowed to be connected.

`continuousAtRC(F,t)` is the usual epsilon–delta condition:

```text
forall real epsilon > 0,
  exists real delta > 0,
    forall real u,
      abs(u-t) < delta -> d(F(u),F(t)) < epsilon.
```

The local predicate deliberately contains no repeated graph typing premise;
`continuousRC(F)` supplies `mapRC(F)` once and requires the local condition at every
real point. Epsilon, delta, and u have genuinely alternating quantifiers. Independent
variables in injectivity and separation tests are quantified as pairs.

`simpleClosedCurve(F)` means:

* `continuousRC(F)`;
* `F(0) = F(1)`;
* `F` is injective on `[0,1)`.

`curveImage(F)` is the image of `[0,1]`. The graph is defined and continuous on
all of R, but injectivity is required only on the half-open unit interval. There
is no differentiability, polygonality, finite-length, or smoothness restriction.
The conventional interval formulation can be extended to this one by
`F(clamp(t,0,1))`; we must prove the extension lemma, including continuity at the
endpoints. Conversely restriction is immediate once the continuity library exists.
The half-open convention identifies only the two endpoints, not an additional
interior pair.

The exported challenge is:

```text
simpleClosedCurve(X) ->
  exists (p. twoComponentsC(cpxComplement(curveImage(X)), p))
```

`twoComponentsC(S,pair(A,B))` says:

* A and B are open and connected in C;
* both are nonempty;
* they are disjoint, and `A ∪ B = S`.

This really specifies exactly two connected components: a connected subset of S
cannot meet both open pieces, and each piece is already connected. We will prove
that characterization as a reusable theorem. The predicate only applies to open S;
it is not advertised as an encoding of components of an arbitrary nonopen set.
For Jordan the complement is open, since the curve image is compact and closed.
Bounded interior, unbounded exterior, and common boundary equal to the curve are
subsequent strengthened challenges, not silently part of the current statement.

## Research and choice of proof

**Recommendation: the Thomassen/Hales rectilinear polygon and planarity route.**
Hales's formal proof supplies a precedent with the needed generality. Its outline
is: prove separation for rectilinear polygons; establish that a simple arc does
not separate the plane; turn a counterexample to Jordan into an embedding of
K3,3; approximate that finite embedding rectilinearly and contradict polygon
separation. The arc and graph approximation steps are substantial. Hales also
reports expensive symmetry infrastructure, suggesting we should prefer direct
local coordinate lemmas. This is a reason to select the route, not an estimate of
Micromath's eventual certificate size.
[Hales, *The Jordan Curve Theorem, Formally and Informally* (2007), §§2–4](https://cse-robotics.engr.tamu.edu/dshell/cs625/Hales-Jordan-Curve.pdf).
The underlying paper is
[Thomassen, *The Jordan–Schönflies Theorem and the Classification of Surfaces* (1992)](https://doi.org/10.1080/00029890.1992.11995820).
We only need its planar separation part, not Schönflies or surface classification.

**Alternative: Tverberg's polygon-limit proof.** It has few analytic prerequisites:
compactness, uniform continuity and positive separation of disjoint compact sets.
Its two quantitative polygon lemmas prevent a bounded region disappearing in the
limit and control paths staying away from the boundary. Their proofs involve
maximal inscribed disks and a moving disk, respectively. These are potentially
awkward to formalize. Merely approximating a Jordan curve by simple polygons does
not justify passing the number of components to the limit. I would retain this as
an alternative if its quantitative lemmas turn out easier than the finite-graph
work, rather than attempt both complete proofs.
[Tverberg, *A Proof of the Jordan Curve Theorem* (1980)](https://www.maths.ed.ac.uk/~v1ranick/jordan/tverberg.pdf).

**Alternative: Maehara via fixed points.** The short proof uses Brouwer's fixed
point theorem and Tietze extension. Neither is currently provided by our library.
The short final argument would therefore hide considerable preliminary work.
This becomes attractive if fixed-point and extension theorems are independently
wanted, but is not the first route for this project.
[Maehara, *The Jordan Curve Theorem Via the Brouwer Fixed Point Theorem* (1984)](https://webhomes.maths.ed.ac.uk/~v1ranick/jordan/maehara.pdf).

A winding-number or homology route would likewise introduce a large new theory.
We should not use Green's theorem or a result whose proof already invokes Jordan.
No numerical computation or drawing can substitute for the general topological
arguments: the input curve is arbitrary.

## Library development order

The following is the Micromath decomposition. Stages 1, 2 and 5 are proved.
Stage 3 has coordinate curves and affine real parameter maps; stage 4 has
composition, clamping, binary gluing, reversal and concatenation. Stage 6 is
complete except for rectangles. Stage 7 includes uniform continuity on compact
real domains, compact metric separation and inverse continuity of injective
compact parametrizations. Stage 8 now includes coordinate segments, ball path
connectedness, path connectedness of open connected sets, and finite rectilinear
reachability in open connected sets. Continuous paths in open sets also admit
finite rectilinear replacements. Stage 9 has component openness and maximality in open
ambient sets, disjointness of distinct path components, and the conversion of
two covering path components into the exported two-piece predicate. Stages 10 onward remain. Add each next challenge together with its
precise hypotheses before implementing its proof.

| Stage | Reusable result / deliverable | Depends on |
|---|---|---|
| 1 | Absolute value laws; sup metric symmetry, zero, triangle inequality | Real order and complex coordinate algebra |
| 2 | Ball membership equations; balls open; unions and finite intersections open; relative-open calculus | 1, existing set algebra |
| 3 | Typed graph evaluation and extensionality adapters; epsilon–delta introduction/elimination; constants and affine maps continuous | 1, existing functionGraph library |
| 4 | Restriction, composition, clamping, finite gluing, reversal and concatenation of paths | 2–3 |
| 5 | Closed real intervals connected, using real supremum; continuous images connected | 2–3, real completeness |
| 6 | Compactness of closed intervals and closed rectangles; continuous image compact; compact sets closed and bounded | 2–5, finite sets and completeness |
| 7 | Uniform continuity on compact domains; positive distance between disjoint nonempty compact sets; continuity of an injective compact parametrization's inverse | 6 |
| 8 | Segments/rectangles convex and path connected; polygonal reachability inside open sets; open connected sets are path connected | 2–5 |
| 9 | Components as maximal connected subsets; component partition and openness for open sets; equivalence with the exported two-piece predicate | 2, 5, 8 |
| 10 | Finite paths/cycles on a rectangular grid, incidence and local routing; parity bookkeeping | Integer/natural arithmetic, finite functions, 8 |
| 11 | Rectilinear polygon separation with an explicit two-region certificate | 9–10 |
| 12 | Simple-arc nonseparation and the associated accessibility lemmas | 7–11 |
| 13 | The finite-graph obstruction and approximation interface needed for arbitrary curves | 7–12 |
| 14 | Exclude connected complement and three distinct complementary components; assemble `jordan-curve` | 9, 11–13 |
| 15 | Strengthen to bounded/unbounded components and common boundary; connect to conventional circle/interval formulations | 4, 6–9, 14 |

At stages 12–13, first write a detailed finite set of lemma statements and audit
the dependency graph for circular use of Jordan. Do not implement a general graph
planarity library if a fixed six-vertex graph interface is enough. Similarly, do
not require a full abstract topology framework before proving elementary plane
facts. Generalize a lemma when the real/complex instances actually share a proof.

Compactness should be represented with set-sized families of open subsets, not
quantification over an unrepresented collection of class functions. Finite sequences
should reuse set functions on natural initial segments and the existing recursion
results. A family of paths lives inside a power set of a graph space. This avoids
silently needing another universe for “the set of all paths.”

The library now supplies algebra, real completeness, set functions, finite
cardinality, recursion, interval compactness, continuity calculus, and the
component results for open plane sets described above. These do not yet imply
polygon separation or Jordan; stages 10–14 remain.

## Prover organization and step efficiency

Keep shared analysis/topology in `prover/topology/`. Reserve
`prover/jordan/` for curve, polygon, approximation and final assembly proofs.
The initial proofs live in `prover/topology/`, with `prover/prove-topology` as
the entry point. It reports the unimplemented challenges as statement-only.
The challenge builder links no prover objects.

For the first implementation pass:

* Prove named context-propagation laws once for the new definitions. Fetch existing
  real/complex, graph and set lemmas from a loaded theory rather than rebuilding them.
* Keep representation lemmas at module boundaries: graph evaluation, ball membership,
  and connectedness/separation conversion. Downstream proofs should use these
  lemmas rather than repeatedly unfold graphs, real encodings or epsilon–delta terms.
* Carry typing and positivity facts once per proof environment. Use normalized
  arithmetic unconditionally where available, with explicit type premises only
  when returning to set membership or graph evaluation.
* Prove a local geometric calculation in coordinates, then reuse it. Benchmark
  finite case enumeration against a symmetry lemma before building a general
  transformation theory. Avoid exponential repetition of sign cases.
* Keep important mathematical lemmas in named theorem metadata. Recycle temporary
  instantiations, conjunction rearrangements and local arithmetic steps after the
  enclosing result has been proved.
* For each completed stage record generated kernel calls, exported dependency steps,
  proof bytes, peak theorem slots and time. Report library preparation separately
  from the incremental theorem cost. Independently replay each milestone.

There is no honest kernel-step estimate for Jordan yet. `check-jordan-definitions`
checks construction and scopes; `check-topology` generates and independently replays
the one hundred and sixty-eight available proofs, both fresh and incrementally, and verifies saved-theorem
reuse. Next are positive compact separation and affine/finite-path tools.

## Interval connectedness: completed proof

The proof uses the local-neighborhood, real-axis ball and strict absolute-value
interfaces in the following order, without introducing a second topology on reals:

1. Given a nontrivial separation of an interval, take one point in each half.
   Use totality of real order to orient the points as `p <= q`, swapping the
   halves when necessary. Restrict the separation to `[p,q]`.
2. Let `s` be the supremum of the restricted half containing `p`. Its nonemptiness
   and containment in `[p,q]` put `s` in that interval by `interval-supremum`.
3. If `s` belongs to the half containing `p`, it differs from `q`. A positive
   relative neighborhood and real density give a larger member still below `q`,
   contradicting the supremum's upper-bound property.
4. If `s` belongs to the other half, take its positive relative radius `r`.
   Every member of the first half is at most `s-r`: a larger member would be
   at most `s`, hence within the radius and in both halves. Thus `s-r` is an
   upper bound, contradicting leastness and `r>0`.

The one-sided proximity inequalities, strict translation, and a larger nearby
point below a given bound use named real operations. The two supremum cases
share a saved endpoint-separation lemma; the final proof reuses separation restriction.

## Continuous images: completed boundary

The local characterization of relative openness, the open-preimage theorem and
connected continuous images are now proved. The preimage is explicitly restricted
to reals. The connected-image proof pulls back the ambient open witnesses of a
proposed image separation, restricts to the connected domain, and uses image
witnesses to show that an empty preimage half has an empty image half. This step
uses set and separation algebra, not a further metric or Dedekind-cut argument.
Closed-interval images and the unit-interval `curveImage` are proved corollaries.

## Connectedness of the plane: completed

Connected intervals show that the entire real axis is connected: any two
points in opposite separation halves lie in a connected closed interval inside
the reals. This is packaged as a reusable criterion: a set is connected when every
pair of its points lies in a connected subset of that set.

Horizontal and vertical coordinate curves are isometries of the real line, so
continuity needs no multiplication estimate. Their images are connected by the
continuous-image theorem. For two plane points, a horizontal line through one
and a vertical line through the other have a common coordinate-pair point.
Their union is connected and contains both points, proving plane connectedness
by the criterion above. This gives reusable coordinate-line tools before the more general segment and
affine-map library. The general coordinate membership laws are saved recipes,
so their graph evaluation and image witnesses are not reconstructed for each
endpoint and intersection point.

The next boundaries are compactness of closed intervals, continuous images of
compact sets, and the affine/finite-path operations. Plane connectedness alone
does not establish any separation theorem for a curve, so no Jordan conclusion
has been inferred from this milestone.

## Compactness: current boundary

`openCoverC`, `finiteSubcoverC` and `compactC` are defined with set-sized families
of ambient open sets. The empty-set and singleton cases are proved, as is
restriction of an existing finite subcover to a smaller domain. Finite-empty and
finite-singleton cardinal-library preparation is measured separately. Definitions
and scope checks also cover the unproved closed-interval and continuous-image
compactness challenges.

Finite-union closure in the cardinal library, combination of finite subcovers,
and compact binary unions are now proved. Interval compactness uses a supremum
of endpoints whose initial subinterval has a finite subcover: openness extends a
cover near that supremum. Prove those cover-extension lemmas before assembling
the completeness argument. No sequential compactness or countable choice is needed.

The cover-extension interface now includes a finite subcover supplied by one
member of a cover, adjoining that member to an existing finite subcover, and
restriction to a smaller subset. Degenerate intervals are proved to be singletons.
The real library now provides `real-sup-approximation`: below the supremum of a
nonempty bounded real set, there is a larger member of that set. Then a covering neighborhood at the supremum
extends a finite subcover from a nearby left endpoint, first to the supremum and
then, unless it is the final endpoint, beyond it.

## Interval compactness: completed

For an open cover F of a nonempty interval [a,b], select the endpoints t in that
interval for which [a,t] has a finite subcover. The normalized left endpoint
belongs to this set: one member of F covers it, and its degenerate interval is a
singleton. The set therefore has a supremum s in [a,b].

Choose a covering open set at s and a positive ball radius r inside it. Supremum
approximation supplies a covered endpoint t with s-r < t. A saved interval-extension
lemma combines its finite subcover with this covering open set, proving that [a,s]
has a finite subcover. If s is short of b, a nearby point beyond s still lies in
the same ball. The same extension lemma then produces a covered endpoint beyond
the supremum, a contradiction. Finally restrict the finite subcover of [a,s] to
[a,b]. Empty intervals use compact-empty.

The extension lemma treats an order window around the ball center uniformly, so
its proof is reused for extension to and extension beyond the supremum. It is
stored as a seven-parameter theorem with balanced tuple packing. The proof does
not inspect the cut encoding of reals.

The relative-open-cover formulation and indexed-cover transfer are now proved,
and the continuous compact-image theorem uses them. Finite witness selection and
finite-image facts stay in the reusable set/cardinal layer.

## Finite selection for compact images: completed

The cardinal library now proves `finite-image-section`:

```text
finite(B) && B subset image(A,F)
  -> exists G. finite(G) && G subset A && image(G,F) = B.
```

The source A need not be finite, and F need not be injective. Choose one preimage
of each member of B, then take the image of B under that choice. Finiteness uses
the existing finite-image theorem; image membership and extensionality prove
that the resulting set is contained in A and maps onto B. The proof handles F
as an arbitrary binder body, including dependence on the outer context.

The challenge uses X0=B, X1=A and the binder argument Y=F. On the developed
interval-compactness state this adds 7,967 exported steps (10,962 generated),
101,687 certificate bytes. This is reusable cardinal preparation, not a cost
charged to a particular continuous map or cover. Fresh and saved-state proofs
are independently checked; saved theorem reuse takes four steps.

The next cover interface can use this lemma to retain finite **indices**, rather
than only finite image values: from a finite subcover of image(I,F), select a
finite G subset I with the same image. For relative-open covers, use the existing
local-open family to obtain ambient open representatives, and transfer the
finite selected indices back to the original cover. This avoids assuming that
an inverse image of a finite set is finite, or repeatedly rebuilding the choice
argument inside the topology proof.


## Compact continuous images: completed

`finite-subcover-indexed` retains a finite set of original indices of an image
family. It is stronger than the compact-space application: its only premise is
that the image family has a finite subcover. The cardinal finite-section lemma
supplies the indices; equality of their image transfers the coverage.

`openEnvelopeC(A,S)` is the union of all open U with U intersect S subset A.
It is always open. If A is relatively open in S, its trace on S is exactly A.
The existing local-openness proof already used this family; the named envelope
makes it available as an opaque operation with its own proved context law.

`compact-relative-cover` replaces each relative-open member of a covering family
by its envelope. Compactness supplies a finite ambient subcover; indexed selection
returns a finite family of the original relative-open sets, whose traces cover S.

`continuous-image-compact` applies that theorem to the family of preimages of a
cover of the image, restricted to S. Continuity proves relative openness once
through the existing preimage theorem. Indexed selection retains the original
covering sets, which cover the whole image. There is no new epsilon--delta argument
or choice axiom in this proof.

The next topology prerequisites are positive compact separation and the finite-path/planar separation
infrastructure from the dependency table above. Jordan remains unproved.


## Point separation: completed

`distance-positive` converts inequality of normalized points into positive
distance. Together with the triangle inequality, `balls-disjoint` proves that
balls are disjoint whenever the sum of their radii is at most their center
distance. This statement needs no positivity hypotheses on the radii.

`plane-hausdorff` takes two distinct complex points and supplies a pair of
open neighborhoods containing them and disjoint from one another. Density picks
0 < r < d; the radii are r and d-r. This avoids division and uses the existing
order/translation lemmas and metric triangle inequality.

`pointSeparatedC(p,A)` means that p has an open neighborhood disjoint from A.
The empty-set, subset, and binary-union rules are proved. For a binary union,
intersect the two avoiding neighborhoods; do not return to metric estimates.
The finite-family extension now specializes the shared finite-union closure
theorem, with the binary rule as its premise. A compact open cover of locally
avoidable sets supplies a single neighborhood avoiding the whole compact set.

`closedC(A)` and `compact-closed` are now proved interfaces. The finite-family
extension and compact closedness are completed below; boundedness, uniform
continuity and planar separation remain.


## Finite-family separation and compact closedness: completed

The set library now proves `bigunion(A union {x}) = bigunion(A) union x` as a
saved exact equation. `point-separated-finite` specializes the general finite-union
closure theorem, whose induction uses this equation. The empty case uses the
plane neighborhood and the binary case uses the neighborhood intersection theorem.
It introduces no further metric estimates or choice principles.

`compact-point-separation` covers a compact set S by open sets V that can each
be avoided near the outside point p. Hausdorff separation supplies such a V at
every point of S. Compactness gives a finite subcover. Finite-family separation
avoids its union, hence also S by the previously proved subset rule.

`compact-closed` uses this neighborhood to prove the complement open: an open
neighborhood U of p avoiding S is contained in the complement, and the ball
inside U supplied by openness is therefore inside the complement as well.
This reuses the existing open-set characterization and radius interface.

The new proof costs include preparation of the general bigunion insertion law
in the finite-family milestone. They exclude the earlier finite-cardinal and
recursion prerequisites, which remain in the separate preparation total.


## Boundedness and shared finite-union induction: completed

`boundedC(A)` means that A is contained in a positive-radius ball about zero.
The empty, subset, binary-union, ball and finite-union rules are proved. The
binary union uses the maximum of the two radii. A ball about x of radius r fits
in a zero-centered ball of radius max(1, r+d(x,0)), by the triangle inequality.
This handles empty balls and unnormalized inputs without a separate case split.

`compact-bounded` covers the compact set by all open bounded subsets of the
plane. Unit balls supply the cover. A finite subcover has bounded union, and the
subset rule bounds the original compact set.

The cardinal theorem `finite-union-closure` now owns the finite induction shared
by separation and boundedness. It allows arbitrary predicates and rounds their
values. The old topology-specific induction was removed; both specializations
only prove the empty and binary-union conditions. Its cost is reported separately
as cardinal preparation, including the bigunion insertion equation.

## Uniform continuity on compact domains: completed

`uniformRC(f,S)` now states epsilon--delta uniform continuity of a set graph on
S. It includes `mapRC(f)` and `S subset reals`. Epsilon and delta have separate
binders; the two input points share a paired quantifier. The challenge
`compact-uniform` asserts that a continuous curve is uniformly continuous on
every compact real subset. This challenge is now proved.

Three supporting results are proved:

* `positive-radius-split`: a positive epsilon admits a positive real r with
  r+r <= epsilon. Density chooses 0<t<epsilon and r=min(t,epsilon-t).
  This uses order and addition without constructing a quotient or evaluating
  numerals.
* `uniform-nonexpansive`: a nonexpansive graph is uniformly continuous on any
  real subset, with delta=epsilon.
* `finite-positive-lower-bound`: every finite set of positive reals has a
  positive real common lower bound. This specializes the saved finite-set
  induction theorem. The empty case uses 1; adjoining x replaces r by min(r,x).
  The theorem does not require a nonempty family or enumerate its elements.

`continuous-local-oscillation` packages the metric estimate: for a positive
tolerance e and real center p, continuity gives a positive r such that any two
real points in the ball of radius r+r about p have images less than e apart.
It first splits e, applies continuity at p, and splits the resulting input
radius. The triangle inequality combines the two output estimates.

`compact-uniform` selects the subset of S times reals consisting of positive
radii and centers whose doubled balls satisfy that estimate. Their ordinary
balls form an open cover of S. The indexed finite-subcover theorem retains a
finite set of center/radius pairs. Its radius image is finite and positive, so
the lower-bound theorem supplies delta. If x is in a selected ball and y is
within delta of x, both are in that center's doubled ball. The local estimate
finishes the proof. Empty domains are covered without a separate case split.

`continuous-interval-uniform` and `continuous-curve-uniform` specialize this
result using interval compactness and the existing equation identifying the
unit interval. They do not repeat the finite-cover argument.

Next: affine/finite-path tools. Jordan
itself remains unproved.

## Positive metric separation: completed

`metricSeparatedC(A,B)` includes that A and B are subsets of the complex plane,
and asserts the existence of a positive real r with r <= d(a,b) for every
(a,b) in A times B. The endpoints share one paired quantifier. This definition
handles empty sets; the separation theorem does not need nonemptiness.

`closed-point-ball` obtains a positive radius at any point in a closed set's
complement, such that the doubled ball still lies in the complement.
`ball-complement-gap` proves that every point of the smaller ball is at least
that radius from every point of the closed set. Its contradiction argument
uses the metric triangle inequality; it needs only the complement inclusion
and the set's plane typing, not closedness itself.

`compact-closed-separation` covers the compact set by these smaller balls.
The shared `compact-ball-cover-radius` theorem retains a finite collection of
center/radius indices and supplies a positive lower bound on their radii.
The local gap estimate then yields one bound for every cross-distance.
`compact-metric-separation` follows by compact closedness.

The common ball-cover theorem now also serves `compact-uniform`. It owns the
openness of the image family, finite indexed selection, and the finite radius
image. Neither downstream proof reconstructs those steps. The cover's selected
index set and lower bound are returned in one existential pair. Preparation of
this theorem is measured separately from both applications.

## Compact subspaces and inverse continuity: completed

`compact-remove-open` proves that A minus U is compact whenever A is compact
and U is ambient open. Given a cover of A minus U, adjoin U to cover A. After
finite selection, remove U from the selected family. Every point of A minus U
is still covered; this also handles U already occurring in the original cover.

`compact-relative-complement` uses an ambient-open representative of a
relatively open subset. The exact set equation
A minus (B intersect A) = A minus B is now a shared set-algebra lemma, so this
specialization does not repeat the finite-cover argument.

`graphInjectiveOn(f,S)` is a general set-theory definition: graphApply(f,.) is
injective on S, expressed with one paired universal quantifier. Graph typing
is separate. `inverseContinuousRC(f,S)` includes mapRC(f), S subset reals,
and that injectivity condition; it asserts that direct images of relatively
open subsets of S are relatively open in f(S). This is continuity of the
inverse of the injective restriction, with the two subspace topologies. It
does not define an inverse outside f(S).

`compact-curve-inverse` proves this for continuous f and compact S. For a
relatively open U in S, the set S minus U is compact. Its image is compact and
therefore closed. Injectivity identifies f(U) with the intersection of f(S)
and the ambient complement of f(S minus U). This supplies an explicit ambient
open witness for relative openness. No metric lower-bound argument is needed.

Next: general affine curves and finite-path operations (restriction, clamping,
reversal and concatenation), followed by polygonal reachability and planar
separation. Jordan remains unproved.

## Parameter maps: clamping and reversal

`unitClamp(x) = min(1,max(0,x))` is real-valued, lands in the unit interval,
and fixes every point already in that interval. `unitReverse(x) = 1-x` is
real-valued, preserves real distance, and is involutive up to toReal. Their
set graphs on the real line, `clampCurve` and `reverseParameter`, are proved
nonexpansive and hence continuous. These are parameter maps; composition with an arbitrary continuous curve is
now implemented below. Path concatenation remains to be implemented.

The estimate for maximum uses lattice upper bounds and ordered addition, with
no cases. Minimum follows through negation duality. Clamping composes these
two bounds. The graph-level interface is the binder theorem
`real-graph-nonexpansive`: a real-valued nonexpansive body on real inputs gives
a nonexpansive functionGraph on reals. Its two-input estimate uses a single
paired quantifier and the existing ctxKeep transport for applying the body to
either projection. This avoids redoing graph typing and the metric/quantifier
wrapping for each parameter operation.

Initial separate graph proofs cost roughly 13.5k steps per parameter. The
shared theorem plus its two applications reduces that combined cost; the
README records the measured preparation and applications separately. The old
per-parameter graph proof path has been removed. The same interface can serve
further real-valued parameter maps, and could also replace the older special
real-axis graph proof when reorganizing those dependencies.

## Reparametrizing continuous curves

`reparamCurve(f,F)` is the graph on reals of `t -> graphApply(f,F(t))`.
Its second argument binds the parameter; it need not itself be supplied as a
set graph. `clampedCurve(f)` specializes F to unitClamp, and `reversedCurve(f)`
specializes it to unitReverse.

`continuous-reparam-nonexpansive` assumes continuousRC(f), real-valuedness of F
on reals, and the scalar estimate abs(F(u)-F(v)) <= abs(u-v). The proof first
establishes the graph's domain and range. At t and epsilon, continuity of f at
F(t) supplies delta; the same delta works for the composition by the scalar
estimate. Graph evaluation is rewritten at the two input points, without
expanding either F or f.

The real-valuedness and nonexpansiveness hypotheses for each concrete parameter
map are saved as named lemmas. Both the existing graph theorem and the new
composition theorem use them, including after dump/load. Only these reusable
facts are published; the epsilon--delta witnesses remain temporary proof work.
The composition application does not require proving the parameter's separate
graph-continuity theorem.

Next: affine maps and finite-path restriction/gluing/concatenation, then polygonal
reachability and planar separation. Reparametrization by nonexpansive maps is
sufficient for clamping and reversal; arbitrary affine rescaling still requires
a positive Lipschitz constant or the general continuous-composition theorem.

## Parameter values, endpoints and images

`reparam-value` isolates graph evaluation at a real parameter, with the curve
and parameter packed together and the parameter body in the second, binding
argument. This theorem does not assume continuity or typing of the original
graph: graphApply is total. The continuity proof now uses this named theorem
at its two evaluation points rather than deriving graph evaluation again.

Clamping fixes curve values on the unit interval. Reversal evaluates a curve
at 1-t, preserves the unit interval, and swaps the values at 0 and 1. The range
proof uses ordered addition on the two interval bounds. No sign cases or
negation-antitonicity proof is required.

`clamped-image` and `reversed-image` identify the unit-interval image of the
modified curve with the original image. They again hold without a continuity
hypothesis. The two inclusions use image witnesses: clamping keeps the witness;
reversal maps it to 1-t, and the reverse inclusion uses the involution law.
Together with continuity of these constructions, these are the path algebra
needed before gluing and concatenating paths. They do not yet prove those
operations or the Jordan theorem.

## Positive Lipschitz bounds

`lipschitzRC(f,K)` includes mapRC(f), real(K), K>0 and the bound
`distance(f(u),f(v)) <= K * abs(u-v)` for real u,v. A positive bound can also
be used for constant maps; the interface does not require an optimal constant.

`positive-radius-scale` proves that for positive K and epsilon there is a
positive real delta with K*delta <= epsilon. The witness is epsilon*inv(K).
Its positivity uses strict multiplication and its upper bound uses cancellation.
`continuous-lipschitz` applies this radius at every input point; multiplying
abs(u-t)<delta by K gives the required strict output bound.

The reusable ordered-field interfaces live in `prover/reals/ordered-product.inc`:
weak order under nonnegative multiplication, strict order under positive
multiplication, and cancellation of (a*c)*inv(c) for positive c. Weak order
reuses the existing positive-part multiplication theorem. Strictness follows
by assuming the reverse weak inequality and cancelling with the positive
inverse; there is no repeated sign case split. Their preparation precedes
client folding scopes, and the regression accounts for the existing real
multiplication/reciprocal theorems separately from topology.

The existing shorter nonexpansive proof remains independent of this additional
ordered-field preparation. Next, affine parameter graphs should use a bound
such as abs(slope)+1. Their scalar estimate and graph typing can then specialize
this theorem; path concatenation will additionally need a gluing argument.

## Affine real parameter maps and shared graph facts

`affineParameter(a,b)` is functionGraph(reals, t. a*t+b), using totalized real
arithmetic. Its evaluation theorem assumes only that t is real; a and b need
no typing hypothesis. It has the strictly positive Lipschitz bound abs(a)+1,
and hence is continuous, including when the normalized slope is zero.

The scalar estimate uses `absolute-product-upper`. A helper first proves
abs(a*b) <= abs(a)*abs(b) when b is nonnegative, using the two upper bounds
on a and -a. A single split on the sign of b then uses that same helper on b
or -b. The affine difference (a*u+b)-(a*v+b)=a*(u-v) is a separate shared ring
recipe, with explicitly normalized atoms. No cut representation is unfolded.

Two graph interfaces now separate unrelated work:

- `real-graph-map`: a real-valued binder on real inputs defines a real-to-complex
  graph. This owns graph functionality, domain, range and output typing.
- `real-graph-value`: a real-domain graph evaluates its body at a real input.
  No output typing or continuity is assumed.

The nonexpansive graph theorem uses both; reparametrization and affine evaluation
use the latter. The affine Lipschitz theorem supplies its scalar bound and real
output typing, then uses the graph and metric interfaces. Preparation and
applications are measured separately in the README.

Next is continuity of composition with real-valued continuous parameter maps,
so affineParameter can reparametrize arbitrary curves. This extends the existing
nonexpansive-only composition theorem. Path gluing and concatenation follow.

## Composition with continuous real parameter maps

`continuousRR(g)` means continuousRC(g), together with real(graphApply(g,t))
for every real t. It uses evaluator typing directly, without needing an image-set
characterization. `composeCurve(f,g)` is reparamCurve(f, t. graphApply(g,t)).
Its value theorem needs only that the input is real, not continuity of either
supplied graph.

`continuous-compose` assumes continuousRC(f) and continuousRR(g). At t, the
outer curve's continuity at g(t) supplies a positive intermediate tolerance;
the parameter map's continuity supplies an input radius for that tolerance.
Real-valuedness turns the metric estimate on g(u),g(t) into the absolute real
difference needed by the outer curve. The stored composition-value theorem
rewrites the two final evaluations.

The separate `reparam-map` theorem requires only mapRC(f) and real-valuedness
of the parameter body on reals. It owns graph domain, functionality and range
typing. Both this general composition proof and the previous nonexpansive
composition proof use it. Its implementation shares the map-output helper with
other topology proofs; continuity is no longer an unnecessary hypothesis of
that helper.

`affine-real-continuous` combines affine continuity with its real-valued output
law. `continuous-affine-reparam` then applies general composition to arbitrary
slope and intercept inputs (normalized by real arithmetic). Thus rescaling by
2*t or 2*t-1 is available for arbitrary continuous curves.

Next: a pasting theorem for two continuous curves that agree at a real cut,
then concatenation with the two affine parameter maps. Its value and image laws
should use the existing graph-evaluation and parameter-image interfaces.

## Pasting at the joining point

`glueCurve((f,g),c)` is the graph on reals of
`u -> ite(u <= toReal(c), graphApply(f,u), graphApply(g,u))`.
Its evaluator and real-to-complex graph typing are separate interfaces. Neither
requires continuity. `continuous-glue-cut` assumes only continuity of f and g
at toReal(c), and equality of their values there; it does not assume global
continuity or graph typing. For epsilon, take the minimum of the two positive
radii. The selected value at a nearby point is one of the two original values,
and either continuity estimate is relative to the same center value.

To finish full pasting, prove local branch stability away from c. Below c use
a radius bounded by c-t; above c use t-c. Absolute-value bounds then keep a
nearby parameter on the same side. Combine this with the stored cut theorem
and `glue-map`, without repeating either graph construction or the cut proof.
Then construct concatenation by pasting f(2t) and g(2t-1) at 1/2; the existing
affine-composition interface supplies their continuity. Endpoints, image union,
and connectedness of concatenated paths should use the stored evaluation and
continuous-image interfaces.

## Full pasting and concatenation

`continuous-glue` completes pasting. Off the cut, choose the minimum of the
original continuity radius and the distance to the cut. The absolute difference
bound implies a strict difference bound; cancellation of a common translation
(and sign reversal for the right side) keeps nearby points on the same side.
These order manipulations are shared proof recipes. The remaining case has
parameter equal to the cut and uses `continuous-glue-cut`. `glue-map` supplies
graph typing independently.

`concatCurve(f,g)` pastes `composeCurve(f,affineParameter(2,0))` and
`composeCurve(g,affineParameter(2,-1))` at 1/2. In the definition, 2 is realAdd(1,1)
and 1/2 is its real reciprocal. `continuous-concat` requires continuousRC(f),
continuousRC(g), and graphApply(f,1)=graphApply(g,0). Positive inverse cancellation
shows that the two affine parameters reach 1 and 0 at the join. The proof uses
the stored affine-continuity, evaluation, composition and pasting theorems.
Affines, compositions and pasted graphs remain folded during matching: unfolding
these graphs was a large avoidable cost even though the final argument is short.

Next: concatenation endpoint and image-union laws, then a path-in-a-set predicate
and its reversal/concatenation rules. Coordinate paths and concatenation can
build rectilinear paths in balls/open sets. This supplies the local-to-global
component machinery needed before the Jordan separation argument.

## Concatenation evaluation and endpoints

`unit-midpoint` records real(1/2), 0<1/2<1, and 2*(1/2)=1. It is shared by
continuity and evaluation, instead of duplicating positive inverse cancellation.
`concat-value` rewrites evaluation at any real t to
`ite(t <= 1/2, f(2*t), g(2*t-1))`. It assumes neither continuity nor matching
endpoints. `concat-endpoints` unconditionally gives concat(f,g)(0)=f(0) and
concat(f,g)(1)=g(1).

For the image-union theorem, matching endpoints is essential: the left branch
owns t=1/2, so the right branch's start g(0) is represented by f(1). Prepare
shared scalar interval lemmas for t=s/2 and t=(s+1)/2 before the witness-based
image proof. The forward image inclusion needs no matching assumption; the
reverse inclusion uses it only for the right starting endpoint. Keep these
order and scalar computations independent of the graph image witnesses.

## Concatenation image union

The scalar transport theorems are now implemented separately from graph
reasoning. `concat-parameters` sends each half of the unit interval to the unit
interval. `concat-half-left` supplies q=s/2, with q<=1/2 and 2*q=s.
`concat-half-right` supplies q=(s+1)/2 and 2*q-1=s; it additionally proves
s=0 or 1/2<q. All these facts use the stored midpoint theorem and ordered
multiplication; no real representation unfolds.

`concat-image` assumes only f(1)=g(0), not continuity. Its forward inclusion
splits by the branch selected by the evaluation theorem and introduces the
corresponding original image witness. Conversely, each original witness is
transported through the stored scalar half-preimage theorem. For the right
zero endpoint, the witness is 1/2 and the matching-endpoint equality is used.

Next define `pathInC(f,S)` as continuousRC(f) and curveImage(f) subset S. Prove
image containment, reversal and concatenation from the stored image laws.
A relation joining two points by such a path can quantify over a graph and use
a paired argument for the endpoints. Its reflexivity, symmetry and transitivity
will support path components of open sets. Path connectedness implies connectedness
by the existing connected-subset criterion and continuous interval images.

## Paths in a containing set

`pathInC(f,S)` is continuousRC(f) together with curveImage(f) subset S.
`pathJoinedC(pair(a,b),S)` existentially quantifies a graph f satisfying
pathInC(f,S), f(0)=a and f(1)=b. The endpoints use one paired parameter rather
than an iterated quantifier. The containing set need not itself be a plane
subset; the continuous graph already ensures that its path image is complex.

Implemented path rules: enlarge the containing set; reverse; concatenate with
matching endpoints; connectedness of the image. Joining is symmetric by reversal
and transitive by concatenating the existentially supplied graphs. Constant
curve evaluation is a separate stored theorem. A complex point belonging to S
supplies a constant path in S, proving reflexivity on plane subsets. These proofs
use the existing graph evaluation/image/endpoint theorems and keep the graph
operations folded.

The `curveImage` definition now lives with reusable plane topology definitions,
not in the Jordan challenge catalog. Its metadata key and defining expression
are unchanged, so existing theory snapshots continue to load it.

Next: endpoint membership for paths, path joining monotonicity, and the set of
points joined to a fixed point (the path component). Show path connectedness
implies connectedness using the existing connected-by-subsets theorem. Then
construct short coordinate paths inside balls to prove that path components
of open sets are open, and relate them to connected components.

## Basic path-component laws

`pathComponentC(a,S)` selects the points p in S for which pathJoinedC((a,p),S).
`pathConnectedC(S)` asserts S subset complexes and universally quantifies one
pair of points in S, requiring path joining of that pair. The library now proves
endpoint membership, monotonicity of path joining with the ambient set, component
containment, membership of a complex base point, and equality of the components
of joined points. Path connectedness implies connectedness by selecting each
joining curve's connected image in the connected-by-subsets criterion.

These component laws alone do not yet prove that a path component is path
connected: a path joining two of its points is initially only known to lie in
the ambient set. Next use affine reparametrization t -> s*t, for s in [0,1], to
restrict a path to a prefix. A reusable unit-interval product bound gives image
containment of the prefix; endpoint evaluation gives its original start and
value at s. Consequently every point on a joining path is joined to its start,
so its image lies in that start's component. This will supply path connectedness
(and hence connectedness) of components without assuming a property of paths
not yet proved. Local coordinate paths in balls can then show openness of
components of an open plane subset.

The enlargement witness proof explicitly prepares context constancy of its real
domain, complex codomain and unit interval before local folding; fresh-state
replay must not rely on earlier continuity theorems having prepared these.

## Prefix paths and connected components

`prefixCurve(f,t)` is composeCurve(f,affineParameter(t,0)). Its continuity is
an 18-step application of the existing affine-composition theorem. The scalar
unit-product theorem proves that a product of unit-interval parameters stays
in the unit interval. Together with stored evaluation, this gives prefix image
containment and the endpoint equations prefix(f,t)(0)=f(0),
prefix(f,t)(1)=f(t) for real t.

For a point in a path image, choose its unit-interval parameter and use that
prefix as a joining path. Hence every path image lies in the component of its
start. To prove a component path connected, join its two points in the ambient
set by symmetry/transitivity, then restrict that path's containing set using
its image-component inclusion and equality of components of joined points.
This avoids a circular assumption that the chosen joining path already lies
inside the component. Component connectedness follows from path connectedness.
Only that the ambient set is a plane subset is assumed; an invalid/outside
base point causes no additional case split.

Next: local paths in metric balls, using horizontal and vertical coordinate
curves and affine reparametrization. A reusable affine interval bound should
keep each coordinate traversal between its endpoints. Concatenation then gives
paths within a ball. This supplies openness of path components of open plane
sets, followed by the identification of those path components with connected
components needed for the Jordan complement.

## Affine segments

`segmentParameter(a,b)` is the real-valued graph with value `(b-a)*t+a`.
Its continuity and endpoint equations reuse the affine parameter API. For
`t` in the unit interval, the value belongs to `[min(a,b),max(a,b)]` without
requiring typed endpoints: real arithmetic normalizes both automatically.

The range argument rewrites the value as `a*(1-t)+b*t`, scales the two
endpoint bounds by nonnegative weights, adds them, and uses
`u*(1-t)+u*t=toReal(u)`. Both algebraic identities are reusable proof recipes;
no ordering case split is needed. The real polynomial engine now eliminates
multiplication by one using the stored field theorem and atom normalization.
This prepares the horizontal and vertical segments needed for paths in balls.

## Coordinate segments

`horizontalSegment((a,b),h)` composes the horizontal coordinate curve at h with
`segmentParameter(a,b)`; the vertical version swaps the coordinate roles. Their
endpoint statements use `cpxPair(a,h)` and `cpxPair(b,h)` (or the swapped pair),
so callers need not carry redundant real-normalization terms. A reusable complex
pair input-normalization recipe justifies this directly in the complex library.

Coordinate evaluation, segment continuity, segment evaluation, and endpoints
are proved for both directions by the same C proof construction. Evaluation
uses a named `real-continuous-value` theorem: extracting a graph's real-valuedness
is prepared once on an arbitrary graph rather than repeating binder processing
for each concrete segment. The segment evaluation costs fell from 2,121/2,076
exported steps to 282/270; the shared extraction theorem costs 1,918.

The next containment argument should use coordinate bounds of a sup-metric
ball. Its horizontal and vertical sections are intervals. The affine range
lemma keeps the varying coordinate in the endpoint interval, while the other
coordinate is fixed. Connect two ball points via their mixed-coordinate corner,
then use concatenation and its stored image-union theorem. This avoids estimates
that enlarge the radius or require a separate sign case split.

## Segments stay in balls

The sup-metric ball has a coordinate characterization for `cpxPair(a,b)`:
`|a-realPart(c)|<r && |b-imagPart(c)|<r`. The pair constructor already normalizes
its coordinates, so the characterization does not require separate real or
complex typing hypotheses. It follows from the stored metric coordinate law,
complex projection laws, and the strict maximum bound.

The real interval estimate says that if p lies between min(a,b) and max(a,b),
and both endpoints are within r of c, then p is within r of c. It converts the
endpoint distances to c-r and c+r bounds, applies the shared interval bound,
and converts back. It does not evaluate affine arithmetic or split on endpoint
order at each use. The maximum strict-bound recipe is also used by the existing
absolute-value bound, avoiding a second copy of that proof.

For either coordinate segment, eliminate a witness of its image, apply the
segment parameter's interval range, and use the interval estimate for the
varying coordinate. The fixed coordinate retains its endpoint bound. The ball
characterization then proves image containment. Combining this with the stored
continuity law proves `pathInC` in the ball in a small application step.

Remaining: given two arbitrary ball points, show their mixed-coordinate corner
is in the ball, construct the horizontal and vertical paths through that corner,
and concatenate them. Their endpoint and image equations are already available.
This yields ball path connectedness and then openness of path components of an
open plane set.

For arbitrary ball points p,q, choose the corner
`cpxPair(realPart(q),imagPart(p))`. Their ball membership gives the two coordinate
bounds needed for that corner. Horizontal endpoints are p and the corner;
vertical endpoints are the corner and q. Coordinate reconstruction and complex
normalization justify using the original points. Package each concrete path as
a `pathJoinedC` witness and reuse joining transitivity (whose concatenation proof
is already stored). Thus the new proof need not reconstruct the concatenated
graph or redo its image theorem. Finally universally close the paired points to
obtain `pathConnectedC(ball)`.

Fresh-state interval estimates must prepare the additive ordered-field lemmas
before installing local folding boundaries. Incremental theory states have
those prerequisites already, so fresh-from-axioms checks are essential here.

## Ball paths and open components

Every ball point supplies separate real and imaginary coordinate bounds. For
p,q in the ball these bounds place `cpxPair(realPart(q),imagPart(p))` in the
same ball. The horizontal segment from p to that corner and the vertical
segment from the corner to q are paths in the ball by the previous milestone.
The endpoint laws and complex reconstruction identify their endpoints with the
original p,q. A shared concrete-path witness recipe packages each segment into
`pathJoinedC`; joining transitivity then handles their concatenation.

Ball path connectedness universally closes the paired endpoint variables and
adds the ball's plane-subset property. Connectedness follows immediately from
the existing path-connected-implies-connected theorem. No radius positivity or
center typing hypothesis is needed: balls with no points satisfy the statements
without separate case branches.

For a path component of an open set, choose a ball around each component point
contained in the ambient open set. Every point of that ball is joined to its
center in the ball, hence in the ambient set. Transitivity with the center's
joining path from the component root puts the entire ball in the same component.
This proves that path components of open plane sets are open, including empty
components for arbitrary roots.

Next: identify these with maximal connected subsets of the open ambient set.
Prove openness of the relative complement of a path component (or its union-of-
other-components characterization), and use the connectedness separation
criterion to show that a connected subset meeting a component lies inside it.
These facts will let the Jordan separation argument work with concrete path
components rather than a new notion of maximal component.

## Components and connected open subsets

If p is outside a's path component in S, p's entire component lies in the
relative complement. Otherwise a common point would give a path from a to p by
symmetry and transitivity. This uses no openness or typing premise on S.

For open S, every point of that complement has its own open component as a
neighborhood contained in the complement. The existing neighborhood-enlargement
interface therefore proves the complement open without repeating the ball-path
construction. A shared set-library recipe supplies `(A minus B) subset A`.

Let T be a connected subset of an open S and p belong to T. The component of p
and its relative complement are relatively open, disjoint, and cover S.
Restricting this partition to T gives a separation of T. Its component half
contains p and is nonempty; hence the other half is empty. The stored set-lattice
equations then give T contained in p's component. No new choice of paths or
pointwise subset proof is needed in this final step.

Applying that theorem with T=S and universally quantifying the paired endpoints
proves that an open connected plane subset is path connected. Combined with the
previous component connectedness and openness results, this identifies path
components of open sets as their maximal connected subsets. The theorem is also
valid for the empty open set.

This completes the ordinary-path part of development stage 8. Polygonal
reachability still needs an explicit finite-chain representation or a proof
that compact paths admit finite coordinate-path replacements. The subsequent
rectilinear polygon and planar-separation stages have not been proved.

## Interface to the exported two-piece statement

`twoPathComponentsC(S,(p,q))` says p,q belong to S, are not joined by a path in S,
and every point of S is joined to p or q. It is a definition, not a new axiom.
For open S, the two actual path-component sets are nonempty, open, connected,
disjoint, and cover S. This gives the existing `twoComponentsC` predicate directly.
The disjointness theorem also applies without openness: distinct path components
cannot intersect, by joining symmetry/transitivity.

The image of [0,1] under a globally continuous curve is compact by the stored
interval and continuous-image theorems. Consequently its plane complement is
open. These interfaces give the checked conditional `jordan-from-path-components`:
if a simple closed curve has a pair of complementary path-component representatives
satisfying `twoPathComponentsC`, then its complement has the two pieces demanded
by the original Jordan challenge. This does **not** prove existence of those
representatives, and `jordan-curve` remains unimplemented.

The remaining separation obligation is therefore precise: produce two complement
points that cannot be joined there, and show every complement point can be joined
to one of them. No further component-set or compact-complement assembly should
be needed at the end of the polygon/separation development.

### Finite rectilinear walks

Use a pair (n,F), with n a natural number and F a set-function on ordSucc(n)
whose values are complexes. Consecutive values must share a real or imaginary
coordinate. Thus a walk has n edges and n+1 vertices, including the zero-edge
case. Keep graph evaluation and domain/range lemmas abstract; arithmetic on the
index is the existing natural/integer interface. Define the trace from the
coordinate segment images and the start vertex, so a zero-edge trace is a
singleton. Closed walks can require F(n)=F(0); simple polygon vertices can be
injective on n. This avoids a modulo operation for the final edge.

First prove zero-edge and single-edge walks, append and reversal, trace
containment, and connection of the endpoints. Then establish finite polygonal
reachability in an open set. Stage 10's rectangular-grid and parity bookkeeping
should build on that explicit finite representation, not on an unproved claim
that an arbitrary continuous path already has a polygonal presentation.

The representation is now in `definitions/rectilinear.c`. Axis curves have proved
continuity, endpoint, connected-trace, compact-trace and path-joining laws.
Their endpoints are normalized with `toCpx`, so no separate complex typing
premise is needed; endpoint claims require the axis-alignment predicate.
The zero-walk validity and singleton-trace challenges are now proved.
The main Jordan challenge remains unproved. The one-edge constructor is
established below; finite walk composition remains to be proved. The persistent function-graph interface
provides functionality, domain, range and evaluation without rebuilding its
generic proof for each walk construction.

Zero-walk endpoints, membership of the start in every walk trace, membership
of the start in the ambient set for a contained walk, and reflexivity of
rectilinear joining are proved. The latter uses the stored zero-walk laws as
its existential witness; it does not need to unfold the vertex graph again.
The walk proof scopes register the body of `functionGraph` as a binder.

The one-edge constructor `edgeWalkC(X,Y)` is now a pair of the edge count one
and a graph on succ(1), selecting toCpx(X) at zero and toCpx(Y) at one.
Its endpoint and rectilinear-validity laws are proved; validity assumes only
axis alignment. The index proof uses successor and singleton membership
interfaces, without unfolding the natural-number definition. Next identify
its trace with axisTraceC, obtain the corresponding rectilinear joining
witness, and then develop finite walk composition.

The one-edge trace is now identified with axisTraceC under axis alignment,
and supplies a finite-walk witness for rectilinear joining. Both walk containment
and rectilinear joining are monotone in the ambient set. The general set lemma
`iunion(singleton(a),F) = let(a,F)` is retained for subsequent index arguments.

For finite composition, first append a single vertex to a valid walk. Extend the
vertex graph at its fresh successor index, using the existing graph-extension
interface, and prove that the trace gains exactly one axis segment. This avoids
introducing index addition and shifting for two arbitrary walks at once. General
concatenation can follow by induction over the appended walk. None of these
append/composition laws is assumed by the results already established.

`appendWalkC` is now defined by inserting a new vertex at natSucc(edge count).
Functionality, preservation of old vertex values and the new endpoint are
proved. Freshness uses the old domain equation and membership irreflexivity.
Domain and range preservation, and full rectilinear validity under alignment
of the last edge, are also proved. The index argument uses ordinal successors
directly. The trace-union law and ambient-set append closure are now also proved.
Concatenation and polygonal reachability remain.

A lazy matching correction handles projections of newly defined pair values,
as well as unary aliases, by proving the canonical application equality before
unfolding. This prevents an environment reduction from starting at the wrong
alias; it introduces no additional trusted rule.


The trace append proof uses two persistent indexed-union laws: insertion of one
index, and extensionality of bodies restricted to their common index set. Its
statement normalizes the new endpoint explicitly:
`valid(W) -> trace(append(W,p)) = trace(W) union axisTrace(end(W),toCpx(p))`.
This equation needs no alignment hypothesis; alignment is separately used by
walk validity. Appending in an ambient set combines the trace identity with
union inclusion. These are kernel-checked theorems, not new assumptions.


For polygonal reachability, the next interface is extension of a joining witness
by one aligned segment. Two such extensions connect nearby points through a
coordinate corner inside a ball. This suffices to show that the set of points
reachable from a fixed point by finite rectilinear walks, and its relative
complement, are open in an open ambient set. Connectedness then gives polygonal
reachability. Thus the critical path can use local append closure directly;
arbitrary walk concatenation can be developed separately when needed. The
complement argument appends from a hypothetical reachable nearby point to the
unreachable point, using the same local ball construction.


Local geometry milestone: joining witnesses can be extended by an aligned
segment in the ambient set, axis-aligned segments between ball points stay in
the ball, and ball points admit a finite rectilinear joining walk through a
coordinate corner. These three results are now proved. The next interface must
extend an *existing* route through a ball; the standalone ball-joining theorem
alone does not supply that without a concatenation theorem. Package the common
corner alignments and segment bounds for reuse by both constructions, then use
two append steps. After that, establish openness of the reachable region and
its relative complement and apply connectedness.


Reachability-region milestone: `rectilinearComponentC(a,S)` is now the selection
of points of S joined to a by a finite rectilinear walk. Its ambient inclusion,
self-membership for complex points, openness in open S, and openness of its
relative complement in open S are proved. The two openness proofs share their
radius argument and use `ball-rectilinear-extension` in opposite directions.
The common corner geometry is retained as `ball-corner-edges` and is reused by
both ball joining and route extension.

Next apply connectedness to these two disjoint open pieces, using the existing
separation-restriction and no-separation interfaces. The corresponding path
component argument is already implemented in `topology/open-components.inc`;
factor its common clopen-containment argument so the two developments can use
one mathematical lemma. This should yield finite rectilinear joining in open
connected plane sets. After that the remaining planar-separation/grid work for
Jordan is still substantial.

A possible later library optimization: `set_select_subset` currently constructs
its witness proof at each use. The region-inclusion proof exposes this cost.
Test a persistent generic selection-inclusion lemma before changing the core;
compare total preparation plus applications, not merely an isolated warm call.


## Polygonal reachability completed; next finite geometry boundary

Connected subsets of an open ambient set stay in one rectilinear reachability
region. In particular, two points of an open connected set have a finite
rectilinear joining walk. A continuous path in an open set also admits such a
walk with the same endpoints, by applying the connected-subset result to its
image. Both use a persistent separation lemma shared with the earlier path
component proof: a connected set meeting one side of a separation equals that
side. No grid or polygon-separation assertion is assumed here.

The next stage needs finite **embedded** paths and cycles, not merely the walks
just constructed. Repeated vertices can be removed by a minimal-length finite
walk argument, but that alone does not remove geometric self-intersections.
First refine axis segments at the finitely many real and imaginary coordinates
of the vertices. Distinct unoriented adjacent-coordinate grid edges then intersect only
at shared vertices. This makes vertex-simple graph paths/cycles suitable for geometric
arguments. Keep real coordinates arbitrary; no numerical mesh-size assumption
or integer-coordinate normalization should be hidden in the definitions.

Before implementing polygon separation, state and check the finite-coordinate
ordering, edge-subdivision, grid-edge intersection, and simple-path extraction
interfaces. Reuse existing finite cardinality, set-function and natural-recursion
machinery. Define the graph-specific objects in a separate definitions module
and place their proofs under `prover/jordan/`; do not assume that distinct opaque
logical pairs themselves have a geometric interpretation.

### Coordinate adjacency interface

`definitions/grid.c` now separates directed consecutive coordinates
`nextCoordinateR((a,b),S)` from undirected `gridNeighborR((a,b),S)` and plane
edges `gridEdgeC((p,q),(A,B))`. Consecutive coordinates are real members of S,
strictly ordered, with no member of S strictly between them. A vertical edge
has a shared real coordinate in A and adjacent imaginary coordinates in B;
a horizontal edge uses the dual condition. Both endpoints are complex numbers.
These local definitions intentionally do not require A or B to be finite.

The first three lemmas establish undirected symmetry, the endpoint property
for a coordinate of S lying in [a,b], and axis alignment of grid edges. The
endpoint lemma does not claim that the real interval has no interior points:
it only excludes interior points belonging to the chosen coordinate set S.

Next, derive the undirected endpoint property and the coordinate descriptions
of grid-edge traces. At a crossing of a vertical and horizontal grid edge,
the intersection coordinates belong to A and B respectively. The endpoint
property in each coordinate will force the intersection to be an endpoint of
both edges. Collinear overlaps require the same endpoint argument plus order
linearity. Only after this local geometric step do finite-coordinate ordering
and subdivision need finiteness. Their construction should use the existing
finite-cardinal and natural-recursion library, with explicit bounds and
termination, rather than an informal sorting algorithm.

### Coordinate bounds and unoriented spans

The coordinate interface now also has `gridVertexC(p,(A,B))`, requiring p to
be complex and its coordinates to belong to A and B. Grid-edge endpoints
satisfy this predicate. Undirected neighbors are real members of their
coordinate set, and a coordinate-set member in the span
`[min(a,b),max(a,b)]` of adjacent coordinates equals one of the endpoints.
This version matches the existing affine-interpolation range theorem directly.

The general topology module exposes vertical/horizontal segment-coordinate
bounds: a point in the trace has the fixed coordinate (normalized with toReal)
and its other coordinate lies in the endpoint span. These proofs use the
stored segment-value and segment-range theorems; they do not redo interpolation
arithmetic or order induction. Projection operations are kept folded during
congruence, avoiding expansion of the complex representation.

The next geometric target is that a grid vertex on a grid-edge trace is one
of its endpoints. First derive that adjacent coordinates are unequal; this
also makes the two orientations of a grid edge exclusive and aligns them with
the axis-curve selector. For a transverse crossing, the two fixed-coordinate
identities then show that the intersection is a grid vertex. For collinear
edges, compare adjacent coordinate intervals to prove disjoint interiors or
identical unoriented edges. Do not claim that arbitrary collinear intersecting
grid edges intersect only in endpoints: an edge intersects itself in its whole
trace. The final statement must explicitly allow identical unoriented edges.

### Grid vertices cannot lie inside a grid edge

`grid-edge-vertex-endpoint` now states the main local geometric endpoint fact:
if `(p,q)` is a grid edge, z is a vertex of the same coordinate grid, and z
belongs to the edge trace, then z=p or z=q. It assumes no finiteness of the
coordinate sets. Directed adjacency first gives distinctness. This rules out
an ambiguous orientation in the axis-curve selector. The proof then uses the
stored segment-coordinate bounds and the unoriented adjacent-span theorem.
Finally, equality of both coordinates gives equality of the complex points.

That last step is a separate reusable theorem, `complex-coordinate-equality`,
in the general topology module. It reconstructs complex points only once;
the four endpoint/orientation cases in the grid proof use its stored theorem.
The measured endpoint certificate, including first-time preparation of this
lemma, fell from 6,290 to 5,729 exported steps (9,733 to 8,191 generated).
This is a same-input comparison, distinct from the incremental catalog costs
where the coordinate-equality theorem has already been stored.

Next: expose the fixed-coordinate identity of a grid edge's trace. For a
vertical/horizontal crossing, the two such identities and coordinate membership
of the endpoints make the intersection a grid vertex. Apply the new endpoint
result twice. Parallel edges need an interval-ordering lemma: adjacent spans
have disjoint interiors unless they are the same unoriented interval. The
result must permit identical unoriented edges; it cannot simply assert that
all intersecting edges meet only at endpoints.

### Transverse grid intersections

The fixed-coordinate interface is now explicit. A grid edge has exactly one
orientation: equal real coordinates and unequal imaginary coordinates, or the
reverse. For a point on its trace, the corresponding fixed-coordinate equality
holds. Axis traces consist of complex points, obtained cheaply from their
already proved connectedness theorem.

`grid-transverse-intersection` takes two grid edges of the same grid, the first
vertical and the second horizontal, and a point on both traces. The fixed
real coordinate from the first edge and fixed imaginary coordinate from the
second put the point in `gridVertexC`. Applying `grid-edge-vertex-endpoint` to
each edge proves it is an endpoint of both. No further interpolation arithmetic
or quantifier-heavy geometric argument is needed at this application stage.

Parallel edges are still outstanding. A suitable scalar interface is:
two adjacent-coordinate spans meeting at a point either have equal unordered
endpoints, or their intersection point is an endpoint of both. One route is
to orient both pairs increasingly, prove uniqueness of the next coordinate
from a fixed lower endpoint, then compare the lower endpoints. If the first
lower endpoint is strictly smaller, adjacency forces the first upper endpoint
to be at most the second lower endpoint; overlap forces equality. Keep the
scalar order argument separate from the plane-coordinate reconstruction.
After combining transverse and parallel cases, proceed to finite subdivision
and simple graph paths/cycles.

### Ordered adjacent intervals

Three scalar theorems now isolate the remaining interval geometry.
`next-coordinate-upper-bound` states that if b is the next coordinate after a,
then every coordinate-set member x greater than a satisfies b <= x. It follows
by instantiating the no-intervening-coordinate condition, without induction.
Applying this in both directions proves `next-coordinate-unique` from order
antisymmetry.

`next-coordinate-overlap` says that increasing adjacent intervals [a,b] and
[c,d], meeting at w, either have a=c and b=d, or w is an endpoint of both.
Compare a and c. When a<=c, interval membership gives c<=w<=b, so c lies in
[a,b]. The earlier endpoint lemma gives c=a or c=b. In the first case use
uniqueness of the next coordinate; in the second use antisymmetry to obtain
w=b=c. The reverse order uses the same reasoning with the intervals exchanged.

The proof explicitly repacks a projection-defined interval argument only after
opening nextCoordinateR. It does not assume opaque pair eta (`pair(p0 X,p1 X)=X`).

Next normalize an undirected neighboring pair to its min/max endpoints, apply
the ordered overlap theorem, and translate back to unordered endpoint equality.
These scalar results, combined with fixed-coordinate equality at a common
point, will supply the parallel-edge case. Keep the coincident-interval branch:
it is essential, not an exceptional degeneracy to discard.

### Unoriented adjacent spans

`grid-neighbor-ordered` orients an undirected adjacent pair with min/max and
proves directed adjacency of the resulting pair. `grid-neighbor-same-span`
proves that adjacent pairs with equal minima and maxima have the same endpoints
up to reversal. It puts each endpoint of the first pair in the second span,
applies the stored endpoint theorem, and invokes a small equality-only recipe
for matching two distinct endpoints to two candidates. This recipe is persistent
and can be reused without any real-order or grid assumptions.

`grid-neighbor-overlap` now gives the full scalar intersection result: two
adjacent spans with a common point either have equal unordered endpoints, or
the common point is an endpoint of both. It applies ordered overlap to the
min/max pairs. In the endpoint branch, one endpoint equality puts the common
point back in the coordinate set; the stored unoriented span endpoint theorem
then applies to both original pairs. This avoids a four-way orientation split
in the overlap proof itself.

The remaining plane step is to apply this scalar theorem to the moving
coordinates of parallel edges. The fixed-coordinate theorem identifies their
common coordinate. In the matching branch, use complex-coordinate-equality
to reconstruct the same or reversed endpoint pair. In the point-endpoint
branch, reconstruct the common point as an endpoint of each edge. Combine
this with transverse crossings to finish grid-edge intersection before starting
finite subdivision.

### General grid-edge intersection completed

The general intersection theorem now permits exactly the necessary alternatives:
two grid edges of the same coordinate grid containing w have equal endpoint
pairs in one of the two orders, or w is an endpoint of both. No finiteness
assumption is used in this local theorem.

The vertical/horizontal trace interfaces expose the moving-coordinate adjacency,
fixed-coordinate identity, and moving-coordinate span. Parallel intersections
apply scalar span overlap. Matching scalar endpoints are reconstructed through
the stored complex-coordinate-equality theorem. In the boundary branch, the
point is a grid vertex and the earlier endpoint theorem applies. The final
general theorem splits only on the two orientations and calls the parallel
or transverse theorem; it does not repeat their geometric arguments.
These plane-level proofs are in `prover/jordan/grid-intersections.inc`.

The next boundary is constructive finite subdivision. The existing library has
finite-set induction (`finite-induction`), cardinal enumeration, graph builders,
natural recursion, and the walk append theorem. It does not yet provide sorted
finite real-coordinate enumeration or a theorem refining every rectilinear walk
into edges of its vertex-coordinate grid. Establish a finite real-set minimum
(or maximum) theorem with the extremum attained in the nonempty set; the earlier
finite-positive-lower-bound theorem is weaker and does not supply attainment.
Then build consecutive-coordinate chains and their graph-walk witnesses, keeping
endpoint and trace preservation explicit. Finally refine all edges of a walk
and remove repeated vertices. The intersection theorem just proved is what
allows a vertex-simple grid path/cycle to be treated as geometrically embedded.

### Attained finite real minima

`leastReal(x,S)` records that x is real, belongs to S, and is below every
member of S. `realSetMinimum(S)` chooses a witness of that predicate; no
least-element claim is made for sets without one. These are reusable order
definitions, independent of the plane or grid.

The library proves singleton leastness, uniqueness, and the insertion law:
if m is least in S and x is real, then min(m,x) is least in S union {x}.
Finite-set induction then proves that every finite, nonempty subset of the
reals has a least element. The induction includes the empty alternative,
rather than trying to choose from the empty set. A separate choice theorem
turns existence into leastness of realSetMinimum. With both stored, the final
finite-minimum theorem exports 29 steps.

This supplies attainment, which the earlier positive lower-bound theorem
did not. The next construction is a finite consecutive-coordinate chain:
repeatedly select the least remaining coordinate, prove progress using finite
cardinality, and retain endpoint and trace preservation when constructing its
graph walk. Apply this to each rectilinear edge before extracting simple
embedded paths and cycles. Neither this subdivision nor Jordan is proved yet.

### Following coordinates and exact tail removal

`upperCoordinatesR(a,S)` selects the members of S strictly above a.
`followingCoordinateR(a,S)` takes their chosen least element. The general
least-element-to-adjacency lemma needs no finiteness: a real member a of S
and a least member b of its upper tail imply nextCoordinateR((a,b),S).
The finite theorem supplies that least member when the upper tail is nonempty.
Given another member c>a, the bounded version proves both adjacency of the
chosen successor and successor<=c. Membership of c witnesses nonemptiness.

The membership characterization is a persistent kernel-equality recipe, so
clients need not unfold selection and its binder. `next-coordinate-tail`
proves, for S a real set and b next after a,

```text
upperCoordinatesR(a,S) = upperCoordinatesR(b,S) union {b}
b notin upperCoordinatesR(b,S)
```

The exact disjoint insertion identity supplies a finite-induction step rather
than merely an inequality between counts. The next graph construction must
still prove termination, preserve endpoint values, and identify the union of
its adjacent segments with the original interval. A suitable reusable route
is to apply the existing `finite-insert` theorem to the tail identity,
obtaining card(old tail)=ordSucc(card(new tail)), then induct on this natural
count. This uses the already packaged insertion theorem rather than rebuilding
the disjoint-union/singleton calculation. No sorted
enumeration or finite grid-walk refinement is claimed yet.

### Finite tail measure and interval coverage

`finite-upper-coordinates` packages finiteness of any upper tail of a finite
set. `next-coordinate-cardinality` combines it with exact tail removal and
the existing `finite-insert` theorem: if S is finite and real and b follows a,
then card(upperCoordinatesR(b,S)) is natural and

```text
card(upperCoordinatesR(a,S)) = succ(card(upperCoordinatesR(b,S))).
```

Here succ is the ordinal successor, so the measure decreases in precisely the
shape used by natural-number induction. This theorem exports 539 steps once
the earlier library results are stored; it does not redo cardinal arithmetic.

`interval-split` separately proves [a,c]=[a,b] union [b,c] under a<=b<=c.
It uses interval membership, linearity, and transitivity; endpoint realness is
unnecessary because the interval and order interfaces normalize their inputs.
The splitting equality is intended to establish interval coverage as adjacent
segments are appended.

The next proof should generalize its induction hypothesis over an existing
partial walk, so that advancement can use the stored append-walk laws. A
naive recursive call from the next coordinate back to the target would instead
produce a suffix and require a new prepend operation. Keeping the partial
walk in the induction hypothesis avoids that detour. Establish the scalar
adjacency invariant first, then transport the resulting coordinate chain to
a horizontal or vertical grid walk. Neither walk construction nor its coverage
is yet established by these measure and interval lemmas.

For the graph invariant, reuse `fun_insert_projections` from
`prover/sets/graphs.h`: it already states that inserting a graph pair adjoins
the corresponding singleton to its domain and image. The existing
`append-walk-range` proof uses this interface. Coordinate-range preservation
should specialize it to the coordinate set, not rederive graph image membership.
The universal edge invariant can use `append-walk-old-value` for old indices
and `append-walk-end` for the new edge, with the same ordinal-index split as
`append-walk-valid`.

### Universal edge invariants and coordinate walks

`walkEdges(W,P)` quantifies P over the pairs of successive vertices of the
existing finite graph walk. Its second argument binds one pair; the definition
uses ctxKeep when moving that binder past the vertex-index quantifier.
`zero-walk-edges` needs no predicate premise. `append-walk-edges` preserves
the invariant if P holds on (old endpoint,toCpx(new point)). Its proof handles
the old/new index split once, reusing the stored append graph-value and endpoint
theorems. Explicit projection equations expose the walk length; no full graph
normalization is used for those projections.

`coordinateWalkR(W,S)` strengthens rectilinearWalkC(W) with S subset reals,
the vertex image contained in S, and walkEdges(W, b. nextCoordinateR(b,S)).
The zero-coordinate-walk theorem starts this chain at any member of S. The
append-coordinate-walk theorem extends it by the next coordinate, reusing the
general edge invariant. Its range proof applies fun_insert_projections, while
alignment follows from the imaginary coordinate of each real being zero.
It does not repeat the universal index argument.

This is the partial-walk invariant required for the planned natural induction
on the upper-tail cardinality. The termination argument, existence of a chain
to every larger endpoint, interval coverage of the complete chain, and transport
to plane grid walks still remain. The generic edge theorem can also support
later predicates such as gridEdgeC without another copy of the graph/index
reasoning.

The earlier alignment-specific `append-walk-valid` still has its own index
proof. It can later be refactored to specialize the general edge theorem:
`append-walk-edges` depends only on old-value and endpoint lemmas, so this
would not create a dependency cycle. Measure that refactoring against the
existing incremental costs rather than retaining two preparations silently.

### Endpoint membership and packaged advancement

`walk-endpoints-range` places both endpoints in the image of the finite
vertex graph. It uses functionality and domain membership to obtain graph
edges, then the projection-to-image law. The named graphApply is opened only
at that interface; its choice implementation is not compared by expansion.
`coordinate-walk-endpoints` specializes this via the stored range inclusion.

`advanceCoordinateWalkR(W,S)` appends followingCoordinateR(walkEndC(W),S).
Under finiteness of S, coordinateWalkR(W,S), and a nonempty upper tail, its
proof packages preservation of the coordinate-walk invariant and start,
adjacency of the actual new endpoint, and the natural cardinality decrement.
The measure theorem is applied to the actual new endpoint, avoiding a further
rewrite through its cardinality expression. This packaged theorem exports
3,047 steps after its prerequisites.

For the termination induction, fix S and quantify over a pair (partial walk,
target), with the natural induction variable equal to the cardinality of the
upper tail at the partial walk's endpoint. Require the target to belong to S
and the endpoint to be at most the target. Split on target<=endpoint: in that
branch antisymmetry gives equality and the current walk is already a witness.
Otherwise endpoint<target, so the target witnesses a nonempty upper tail.
Advance, use the next-coordinate upper-bound theorem to stay below the target,
and apply the induction hypothesis at the decreased count. Transport only the
start equality when returning the completed witness. Use `nat-induction`
(strong natural induction) and `successor-membership` to put the new count
in the old count. Start the final existence theorem from the zero walk.
This induction, complete-chain coverage, and Jordan remain unproved.

### Finite coordinate-walk existence proved

`complete-coordinate-walk` now proves the planned strong natural induction.
For a fixed finite coordinate set, its induction predicate quantifies over a
pair (partial walk,target), with the upper-tail cardinality equal to the
induction variable. If target<=endpoint, antisymmetry finishes with the current
walk. Otherwise the target lies in the upper tail. The packaged advancement
theorem gives the next walk and a successor equation between the two counts;
successor membership places the new count below the old count. The induction
hypothesis supplies a completed witness, and transitivity of the start equality
returns it to the original start. The statement promises the same start and
the chosen end; it does not separately assert that the original vertex graph
is a prefix of the witness.

The induction uses 9,404 exported steps after stored prerequisites. Its final
statement conversion stays inside the named folding scopes, avoiding a deep
normalization of walk/cardinality definitions.

`finite-coordinate-walk` starts at zeroWalkC(a), normalizes its real endpoint
back to a, and applies completion to b. It adds 3,743 exported steps. Thus any
a<=b in a finite subset S of the reals admit a finite coordinate walk whose
successive values are adjacent in S and whose endpoints are exactly a and b.

This closes the existence/termination part of scalar coordinate refinement.
Still needed: a usable order/coverage theorem for these walks, transport to
horizontal and vertical plane grids, refinement of a whole rectilinear walk,
and simple-path/cycle extraction. Interval splitting is available, but no
claim of complete-chain trace coverage has yet been proved.

### Vertex monotonicity and range bounds

`coordinate-walk-step` extracts strict increase from the consecutive-coordinate
predicate. `coordinate-walk-monotone` then proves F(i)<=F(j) whenever
i belongs to succ(j) and j belongs to succ(n), where n is the edge count.
These ordinal membership conditions express valid natural indices directly;
there is no conversion to integer arithmetic. Weak natural induction on j
splits only the newly adjoined index from the preceding indices. Old bounds
compose with one increasing edge by real-order transitivity.

The graph library now provides `fun_apply_range`: a function evaluated on its
domain lies in its image. It is a persistent two-argument recipe, derived
from the graph-edge and projection-image theorems. `walk-vertex-range` bridges
this to the named graphApply interface and the walk domain. The new graph
recipe is covered by the existing graph-function tests, including repeat-use
slot checks.

`coordinate-walk-vertex-bounds` applies monotonicity at indices 0, i, and n,
normalizes the endpoint index once, and obtains realness through the vertex
image and coordinate-set inclusions. `coordinate-walk-range-bounds` packages
this pointwise result as containment of the entire vertex image in the closed
interval between the endpoints. Its image witness is converted to a graph
value using the stored edge-description theorem. No prefix-graph reconstruction
is needed for either induction or range containment.

Intermediate-vertex bounds are now established. Segment-trace coverage and
transport of scalar coordinate chains to horizontal/vertical plane grids remain.
The vertex inclusion is available for preserving the original segment's bounds
when constructing those plane walks; it is not yet an equality of geometric
traces.


### Intervals between intermediate vertices

`interval-between-members` is the general containment lemma
`a,b in [c,d] -> [a,b] subset [c,d]`. It uses two applications of
order transitivity after opening interval membership. No endpoint order is
needed; the conclusion also covers an empty reversed interval.
`coordinate-walk-spans` applies this to any two valid vertex indices, using
the stored vertex bounds. In particular, it applies to consecutive vertices
without reconstructing the walk or its initial segments.

The first proof costs 1,832 exported steps, including its first-use helpers;
the coordinate specialization costs 295. These are containment results, not
yet a surjectivity or coverage assertion.

For the next geometry interface, the existing `segment-parameter-range` and
horizontal/vertical segment coordinate laws give only the forward direction.
Complete trace equality needs the reverse direction too: every point between
the endpoint coordinates has a parameter in [0,1]. A reusable affine-parameter
surjectivity lemma can supply that using `(z-a)/(b-a)` when the endpoints
differ, and parameter zero when they coincide. It should be proved once and
then transported through the coordinate-curve value laws. This keeps that
arithmetic out of every later grid-refinement edge proof. Chain coverage can
then use `interval-split` and index induction; vertex-span containment already
provides the other inclusion. Neither coverage direction should be inferred
merely from vertex membership.


### Affine and coordinate-segment coverage

`segment-parameter-inverse` proves the explicit inverse parameter
`t=(z-a)*inv(b-a)` lies in [0,1] and evaluates to z, under a<b and
z in [a,b]. The proof uses order translation, multiplication by a positive
reciprocal, and the stored positive-product cancellation law. It never opens
Dedekind cuts or graph-choice definitions. First incremental use costs 2,095
exported steps.

`segment-parameter-covers` removes strictness: for every z in [a,b] there is
a unit parameter evaluating to z. When a<b, it selects the inverse above.
Otherwise interval bounds and antisymmetry give z=toReal(a), and parameter
zero supplies the witness. This is valid even for untyped endpoint inputs,
because the interval and arithmetic totalize them. Its existential predicate
lifts the outer unit interval into the parameter context, rather than silently
recomputing the carrier in that extended context. Cost: 2,123 exported steps.

`horizontal-segment-covers` and `vertical-segment-covers` transport that
witness through the respective segment-value laws and introduce it into the
curve image. Costs: 1,951 and 1,884 exported steps. These statements cover an
ordered endpoint interval [a,b]; they do not yet assert an image equality
with [min(a,b),max(a,b)] for arbitrary endpoint orientation.

For the grid-refinement construction, a complete union-of-chain-intervals
identity may be unnecessary: the vertex spans already lie in the original
endpoint interval, and these new coordinate coverage laws place every point
of each refined segment in the original geometric segment. A mapped vertex
graph can therefore establish the needed endpoint-preserving walk whose trace
stays inside the old segment without first proving equality of the traces.
The next reusable interface should map a finite walk's vertex graph and
transport its edge predicate, using functionGraph domain/value lemmas. For a
horizontal or vertical coordinate embedding, the coordinate-set membership,
strict adjacency, and the fixed other coordinate then give grid edges.


### Generic mapping of walk vertices

`mapWalk(W,P)` retains the edge count and builds a functionGraph on
natSucc(p0 W), whose value at k is `let(graphApply(p1 W,k),P)`. P binds a
vertex value; the graph body independently binds an index. The definition
uses ctxKeep to transport P across that index binder while preserving its
own argument. It neither normalizes the mapped values to complex numbers
nor assumes their geometry.

The graph interface proves length preservation, functionality, and the exact
domain unconditionally (355 exported steps). The value theorem requires only
membership of the index in that domain (499 steps). Endpoint transport assumes
only that the edge count is natural and proves that the new start and end are
P applied to the old start and end (1,316 steps). This uses the existing
zero/successor membership lemmas and the stored map-value theorem, not a
walk-specific graph reconstruction. Keeping toNat folded lets the endpoint
index be transported through length equality directly.

Horizontal/vertical embeddings can now instantiate P with cpxPair of the
bound coordinate and the fixed other coordinate. Still needed before claiming
mapped-walk validity: transport the universal edge predicate, show the image
is complex-valued, and specialize these to grid adjacency. The generic graph
and endpoint theorems intentionally make no such geometric claim.


### Mapped ranges, validity, and coordinate embeddings

The shared graph library now has `fun_graph_range_subset`: an allImpl giving
pointwise target membership implies containment of the functionGraph image.
It uses the cached graph-range equality and image witnesses, retaining neither
per-vertex intermediates nor additional assumptions. The graph/binder test
suite checks it for arbitrary bodies and repeated calls (138 checks total).

`map-walk-range` specializes this to the mapping body. Its hypothesis is over
the vertex indices, and its conclusion contains the entire mapped vertex
image in the target set. It costs 2,287 exported steps including first-use
preparation of the general range-inclusion recipe.

`map-walk-valid` requires a natural edge count, pointwise complex membership
of mapped vertices, and walkEdges for alignment of their mapped endpoint
pairs. It combines the range law with map-walk-graph and map-walk-value,
transports each endpoint through alignment, and closes the index quantifier.
It does not require the source graph itself to be a valid rectilinear walk.
Cost: 5,408 exported steps.

`horizontalWalkC(W,c)` and `verticalWalkC(W,c)` specialize mapWalk to
cpxPair(bvar0,c) and cpxPair(c,bvar0). Both are valid whenever p0 W is natural,
even for arbitrary source values, because cpxPair normalizes its inputs.
Validity uses cpxPair closure and equality of the fixed projection; it does
not unfold the graph representation. Incremental costs: 2,568 and 2,562 steps.
All four proofs also reconstruct successfully from bare one-universe axioms.

These give valid plane walks, not yet grid walks: adjacency in a chosen finite
grid still has to be transported from the coordinateWalk predicate. Endpoint
transport is already available through the generic map theorem. The subsequent
trace-containment argument should use the stored vertex-span and segment
coverage laws, rather than opening graph choices or redoing affine inversion.


### Edge transport and coordinate-grid walks

`map-walk-edges` transports an arbitrary endpoint-pair predicate through a
vertex map. Its source predicate applies the map body separately to the two
endpoints, then evaluates the destination predicate on that pair. The proof
uses map-walk-value at both valid indices and a single predicate congruence
on their pair. It assumes only a natural edge count. The existing
map-walk-valid proof now specializes this shared law to alignment instead of
repeating the index and substitution argument.

`horizontal-grid-edge` and `vertical-grid-edge` turn a gridNeighborR pair
into a plane grid edge, assuming the fixed coordinate is real and belongs
to the other coordinate set. Complex pair projections identify the varying
coordinates, while the fixed projections give equality and membership in
the stationary coordinate set. There is no finiteness premise in these local
facts, and both orientations allow either direction of scalar adjacency.

`horizontal-grid-walk-edges` and `vertical-grid-walk-edges` apply this to a
coordinateWalkR. The coordinate predicate supplies nextCoordinateR on each
old edge; introducing it into gridNeighborR permits the local embedding law.
The generic mapping theorem transports the resulting predicate to the actual
mapped vertex graph. Thus the previously constructed consecutive-coordinate
walks now embed into valid plane walks whose every edge belongs to the
specified grid. No per-edge graph reconstruction is used.

The source walk's endpoint preservation follows from the stored map endpoint
law. Still needed for the refinement witness: package those endpoint formulas
for the coordinate embeddings, prove the mapped trace stays in the original
segment, and combine refinements across a whole walk. The grid-edge statement
alone does not assert trace containment or simple-path/cycle extraction.


For trace containment, prefer the existing grid-horizontal-trace and
grid-vertical-trace coordinate interfaces to unfolding the selected axisCurve.
They supply the fixed coordinate and moving-coordinate interval for an edge
trace point. Endpoint bounds and interval containment place that point in the
coarse segment interval; segment coverage and complex coordinate reconstruction
then place it in the coarse geometric segment. A general walk-trace containment
lemma can combine start membership with these per-edge inclusions, leaving
only indexed-union bookkeeping to do once. This avoids proving a separate
axisCurve representation equality merely to establish containment.


### Trace containment interfaces

`walk-trace-containment` combines a natural edge count, membership of the
start point in S, and walkEdges asserting each axisTrace is contained in S.
The singleton start and indexed union are handled once here, independently
of plane geometry. The index membership is transported through toNat using
the natural-count premise; no full walk-validity premise is needed.

`horizontal-walk-endpoints` and `vertical-walk-endpoints` specialize the
shared map endpoint law to complex coordinate pairs (375 and 371 exported
steps). `horizontal-segment-contains` and `vertical-segment-contains` give the
converse coordinate interface for segments: a complex point with the fixed
coordinate equal to toReal(c), and the moving coordinate in [a,b], belongs
to the segment image. These use scalar coverage and complex reconstruction,
not a second affine inversion (1,125 and 1,101 exported steps).

`horizontal-grid-trace-containment` and `vertical-grid-trace-containment`
place an entire aligned grid-edge trace inside a coarse coordinate segment
when both moving endpoint coordinates belong to its interval. They use the
stored grid trace-coordinate theorem, bound its min/max interval by the
coarse endpoints, and apply segment containment. The weak minimum lower-bound
rule is a shared recipe derived by negation duality from the maximum upper
bound; no extra order case split is needed. Complex membership comes from
the existing axis-trace-complex theorem.

The coarse segment's fixed coordinate in these local laws is the first edge
endpoint's fixed projection. For an embedded coordinate walk, this normalizes
to the chosen fixed coordinate. The remaining whole-embedding proof should
combine these local inclusions with indexed vertex bounds, the endpoint law,
and walk-trace-containment. No equality of entire traces is needed to obtain
a refinement witness inside the old segment.


### Whole coordinate-embedding containment

`horizontal-coordinate-walk-containment` and
`vertical-coordinate-walk-containment` now prove that a coordinate walk
embedded at a fixed real coordinate stays inside the coarse segment joining
its embedded endpoints. This includes a walk with no edges: start membership
is proved separately, then supplied to `walk-trace-containment`.

For an edge at index k, stored vertex bounds apply at k and natSucc(k).
The source next-coordinate invariant gives a grid neighbor; a singleton grid
in the stationary coordinate suffices. The local grid-edge trace inclusion
then applies. Generic map-walk edge transport closes the universal invariant
without rebuilding the mapped graph. The two incremental proofs cost 7,353
and 7,300 exported steps.

Next, package a refinement witness for two ordered members a,b of a finite
real coordinate set S, at a real fixed coordinate c belonging to T:

1. Apply `finite-coordinate-walk` to obtain W with endpoints a,b.
2. Choose horizontalWalkC(W,c), or verticalWalkC(W,c).
3. Combine embedding validity and whole-trace containment into walkInC.
4. Rewrite the two source endpoints using the witness equalities.
5. Apply the stored grid-walk-edge theorem with the supplied stationary set T.
6. Introduce the refinement existential, retaining endpoints, containment,
   and grid-edge membership together.

This packaging should only specialize the stored interfaces. It must not
repeat the vertex induction, finite-coordinate construction, or pointwise
trace argument. Reversal is still needed to remove the ordered-endpoint
restriction before refining arbitrary rectilinear walks.


### Finite ordered segment refinements

`finite-horizontal-grid-refinement` and `finite-vertical-grid-refinement`
package a finite walk with all the data needed by later grid subdivision.
For X=(a,b) and Y=(S,(c,T)), the hypotheses are that S is a finite real set,
a,b belong to S, a<=b, and c is real and belongs to T. The witness W satisfies:

* walkInC(W, the coarse coordinate segment from a to b at c);
* start and end equal the corresponding complex coordinate pairs;
* walkEdges(W, gridEdgeC in (S,T)), with axes swapped vertically.

Only S must be finite. T may be any stationary-coordinate set. Equality of
a and b is allowed: the zero-edge walk retains its start in the trace.
The segment argument is explicitly pair(a,b); the ambient kernel does not
assert pair eta for arbitrary objects.

The proofs specialize `finite-coordinate-walk`, apply the named embedding
interfaces, transport the two endpoint equalities through the coarse segment,
and introduce the existential. Keeping walkInC folded during introduction
avoids expanding graph validity and indexed trace unions. Horizontal and
vertical applications cost 3,894 and 3,763 exported steps, respectively.

To cover arbitrary oriented axis-aligned segments, add finite-walk reversal
with endpoint exchange, trace preservation, and transport of edge predicates
under endpoint swapping. Grid-neighbor symmetry should discharge that swap.
Then remove the a<=b premise by order linearity, and concatenate the
refinements for a finite walk. These operations should be general walk
interfaces, rather than specialized repetitions inside the Jordan proof.


### Reversed finite indices: graph and endpoints

`reverseWalk(W)` retains the edge count n=p0(W) and builds functionGraph on
natSucc(n), with value graphApply(p1(W), intSub(n,k)) at index k. There is no
implicit complex normalization of vertex values. The graph and evaluation
laws are unconditional apart from the queried index belonging to this domain.
The endpoint-exchange law requires natural(n), but does not require full
geometric walk validity.

The graph interface costs 357 exported steps and evaluation costs 316.
Endpoint exchange costs 3,254. The latter uses the zero and final indices,
the stored graph law, n-0=n and n-n=0, and the existing natural normalization
facts. The integer library's existing subtraction-as-addition proof is now
available through `arithmetic_difference_as_sum`; topology does not duplicate
that arithmetic normalization.

Remaining index work should be shared independently of plane geometry:

* For natural n and k in succ(n), n-k is natural and in succ(n).
* Reflecting twice returns k.
* For k in n, j=n-natSucc(k) belongs to n, and natSucc(j)=n-k.

Use the existing integer comparison/ordinal-membership bridge and translation
laws for these bounds. They then support reversed graph range, reversed edge
predicates, validity, and trace preservation without unfolding integer
arithmetic at each geometric use. These properties, not merely endpoint
exchange, are required before reversing the grid-refinement witnesses.


### Reflection bounds and involution

For natural n and k in succ(n), `reflected-index-bounds` proves that n-k is
natural and belongs to succ(n). `reflected-index-involution` proves
n-(n-k)=k under the same premise. No new induction is needed.

The reusable integer interface `arithmetic_natural_difference_bounds` proves
that natural n,k with not(n<k) give natural(n-k) and not(n<n-k).
Translation and cancellation reduce the two bounds to not(n<k) and
not(k<0), respectively. The topology-facing ordinal-index theorem uses the
existing natural comparison/membership bridge and successor membership to
enter and leave this integer formulation. Involution is an unconditional
integer group identity n-(n-k)=toInt(k), followed by natural normalization.
Its proof does not depend on the interval-bound theorem.

The remaining adjacency law uses j=n-natSucc(k) for k in n. Show j in n
and natSucc(j)=n-k, then transport any old edge predicate after swapping the
endpoint pair. This will supply both axis alignment and grid-edge membership
for reverseWalk. Together with reflected vertex range and the existing graph
law, it yields validity. Trace preservation can use the same adjacency
transport and the singleton start/end membership interfaces.

Testing this extension exposed two infrastructure issues. Positive-part
normalization now preserves explicit unary aliases in loaded definitions by
proving the alias equality at its input boundary when needed. Also, adding
a recipe constructor validates the symbol but is a no-op without an active
recipe scope, as required by the existing --no-recipes mode. Neither change
adds assumptions or alters the kernel.


The reflection milestone passes the complete 332-proof topology regression
and all 333 definition checks. With nonnegative-integer preparation recorded
separately (1,637 exported steps), the interval-bound proof costs 5,635 and
involution costs 1,523. All 122 arithmetic challenges and 863 recipe checks
also pass, including disabled-recipe mode and independent replay. Earlier
recorded topology and algebra proof costs are unchanged.


### Reflected adjacency and reversal validity

For natural n and k in n, put j=n-natSucc(k). The adjacency theorem proves
natural(j), j in n, and natSucc(j)=n-k. Reflected interval bounds first place
j in succ(n). The equality case j=n would give natSucc(k)=0 by involution,
contradicting k in succ(k), so j belongs to n. The successor equation uses
the shared integer group identity (n-(k+1))+1=n-k and the natural-successor
bridge. No additional order induction is involved.

`reverse-walk-edges` transports an arbitrary edge predicate. The old walk
must satisfy the predicate with its endpoint pair swapped; the reversed walk
then satisfies the original predicate. The index correspondence is applied
once at a generic edge. Predicate substitution uses ctxKeep to retain the
endpoint-pair binder correctly.

`reverse-walk-range` transports an arbitrary carrier for indexed vertex
values. It uses the stored reflected-index bound and functionGraph range
inclusion. `reverse-walk-valid` combines this with the reversed graph laws
and edge transport. Axis alignment is symmetric by equality symmetry on the
two complex coordinates, stored as a reusable recipe.

Trace preservation remains separate. A promising next route is to prove
coordinate-segment image invariance under exchanging its endpoints using
affine parameter reversal, then axis-trace symmetry under axis alignment.
These avoid ordering case splits on the coordinate endpoints. The generic
edge transport and whole-trace containment theorem can then establish the
inclusion of a reversed trace in the original trace. The opposite inclusion
needs either reverse-walk involution on valid graphs or a direct use of the
involutive index correspondence. Only after trace preservation is available
should reverseWalk be used to remove the ordering restriction from grid
refinement witnesses.


The adjacency/reversal-validity milestone passes the full 336-proof topology
regression, all 337 definition checks, and the 122-challenge arithmetic
regression. Its incremental cost is 17,546 exported / 26,673 generated steps
and 221,870 bytes. Earlier topology and algebra measurements are unchanged.
The natural-successor/addition bridge now checks and proves equivalence to a
loaded unary-alias statement before instantiating it; theorem names alone
still provide no logical evidence.


### Segment reversal without endpoint ordering

The next trace-building interface is now proved: `segment-parameter-reversal`
identifies the traversal from a to b at t with the traversal from b to a at
`unitReverse(t)`, for real t. It reuses the stored convex-weight identity
`a*(1-t) + b*t`, the reverse involution, and addition commutativity.
The shared arithmetic recipe is prepared before geometric fold scopes, so
both fresh axioms and loaded theories follow the same proof path.

`horizontal-segment-reversal` and `vertical-segment-reversal` identify the
whole image sets after exchanging endpoint coordinates. Each inclusion maps
an image witness t to 1-t and uses the parameter theorem; no endpoint-order
case split is needed. Neither proof assumes pair eta for the endpoint data.

Incremental certificates: 888 / 4,294 / 4,297 steps, respectively (9,479 total).
Next combine these with axis alignment to prove axis-trace symmetry, then
use the generic reversed-edge theorem and whole-trace containment for walk
trace preservation. This does not yet remove the ordering premise from the
grid-refinement theorem, and Jordan remains unproved.

The segment-reversal milestone passes all 339 topology proofs (fresh axioms,
saved state, independent replay, and four-step reuse) and all 340 definition
checks. Earlier topology costs and algebra preparation are unchanged.


### Whole-walk trace reversal

`axis-trace-symmetric` now transports the coordinate-segment reversal laws
through the defining horizontal/vertical choice. Its only premise is axis
alignment; no endpoint-order split is required. The coordinate fixed by the
chosen segment is transported using the appropriate coordinate equality.

`walk-edge-in-trace` is unconditional except for the index bound
`k in toNat(length)`: each edge's trace is included in the full trace by
indexed-union introduction. `walk-end-in-trace` adds walk validity and proves
that its final vertex lies in its trace. The zero-length case uses the start
singleton. Otherwise the reflected-adjacency law at index zero supplies the
last edge, and the stored endpoint/range interfaces supply membership and
complex normalization. No induction or graph unfolding is needed here.

`reverse-walk-trace-subset` uses generic reversed-edge transport, axis-trace
symmetry and whole-trace containment. The reversed start is the old end,
whose membership was proved separately.

For the opposite inclusion, `reverse-walk-reflected-edge` recovers the
original edge k -> k+1 at reversed index n-(k+1). Its two vertex evaluations
follow from the stored index bounds, adjacency and reflection involution.
`reverse-walk-trace` combines these with edge inclusion and trace containment,
then set extensionality. It does not assert pair eta or require equality
between a walk and its double reversal. `reverse-walk-in` is the short
corollary transporting arbitrary ambient-set containment.

Next prove grid-edge symmetry from grid-neighbor symmetry, and apply generic
reversed-edge transport to grid-edge predicates. This will remove the
ordering premise from finite horizontal/vertical grid-refinement witnesses:
use real-order linearity, the existing ordered witness, and reverse it in
the opposite-order case. Segment trace reversal identifies the target set.
Then concatenate walks to refine arbitrary finite rectilinear walks; simple
path/cycle extraction and the polygon/separation work still follow.

The whole-walk trace milestone passes all 346 implemented topology proofs
(fresh axioms, saved state, independent replay and four-step reuse) and all
347 definition checks. Earlier topology and algebra measurements are unchanged.


### Orientation-independent grid refinement

`grid-edge-symmetric` derives reverse traversal from coordinate-adjacency
symmetry, swaps the endpoint type facts and transports the fixed-coordinate
membership through its equality. `reverse-grid-walk-edges` specializes the
generic reversed-edge-predicate interface; it needs only a natural length and
the original grid-edge predicate, not an extra proof of walk validity.

The horizontal/vertical `finite-*-grid-refinement-any-order` challenges now
remove the scalar order premise. Real-order linearity supplies one split.
The forward branch reuses the ordered construction. The reverse branch reverses
its witness, transports its ambient containment and grid-edge predicate, swaps
its endpoints, and identifies the coarse trace by segment reversal.

`finite-axis-grid-refinement` is the orientation-independent interface for
an aligned pair of grid vertices, with finite real coordinate sets. It gives a
finite grid-edge walk between the original complex points, contained in their
axis trace. Horizontal/vertical choice is internal; complex reconstruction
and normalization transport the coordinate endpoints to the original points.
The two grid coordinate sets may overlap, and endpoints may coincide.

A persistent kernel-equality recipe identifies gridEdge(P,(Y0,Y1)) with
gridEdge(P,Y). This is an observation about that predicate, not pair eta for
arbitrary data. Applying it to the bound edge predicate avoids expanding the
whole witness formula when packaging the existential result.

Next define concatenation of finite graph walks, with lengths added using
integer addition on natural lengths. Prove graph/domain, indexed value,
endpoint, generic edge-predicate and trace-union interfaces separately.
The graph can choose the first walk below its length and the second walk at
and above the join (with the index shifted by the first length). Matching
endpoints handles the boundary value. Reuse these interfaces to concatenate
single-edge grid refinements, then proceed to simple path/cycle extraction.

The orientation-independent refinement milestone passes all 351 implemented
topology proofs (fresh axioms, saved state, independent replay and four-step
reuse) and all 352 definition checks. Earlier topology and algebra costs are
unchanged. Jordan remains unproved.


### Concatenation graph and index interfaces

`concatWalk(W,V)` is now defined. Its edge count is the integer sum of the
normalized natural lengths. Its graph has domain successor(total length).
At index k below the first length it evaluates W; otherwise it evaluates V
at k minus the first length. Thus V supplies the shared vertex at the join.
No axiom is added, and this total definition does not itself claim that either
input or the result is a geometrically valid walk.

The checked interfaces now cover the function graph, exact domain, natural
length, general piecewise evaluation, strict prefix evaluation, and translated
suffix evaluation including its initial vertex. The final endpoint equals the
second walk's endpoint unconditionally. When the first endpoint matches the
second start, the inclusive-prefix law also covers the shared vertex, and the
start theorem is a short specialization of this law. Zero-length inputs are
included without requiring either input to be geometrically valid.

Index bookkeeping reuses `natural-add-interval`. Its specialization to the
successor of the second length gives a disjoint decomposition of the closed
vertex-index domain into the strict first prefix and the translated closed
suffix. `sum-index-left` and `sum-index-shift` give the required inclusions;
the latter also proves nonmembership in the first prefix and inverse
translation. A shared integer-group equality `(n+k)-n = toInt(k)` lives in
the arithmetic library, rather than reopening signed-number definitions here.
The preparation cost of `natural-add-interval` is reported separately.

Remaining concatenation work: transport vertex carriers using the domain
partition, prove validity, transport arbitrary edge predicates across the
join, and prove the trace-union/ambient-containment interfaces. The inclusive
prefix and suffix laws should handle the join boundary without repeating the
zero-length split. Then concatenate the already-proved single-edge grid
refinements to refine whole walks. Jordan is still not proved.

All 362 implemented topology proofs pass fresh-axiom proofs, saved-state
proofs, independent checking and four-step reuse. All 363 definition checks
and all 122 arithmetic challenges pass. Earlier topology costs and earlier
algebra preparation are unchanged; natural-add-interval is additional,
separately measured arithmetic preparation.


### Concatenation carrier milestone

Vertex-carrier preservation is now checked (`concat-walk-range`), using the
closed index partition and a reusable arbitrary-function range lemma. There
are 363 independently replayed topology proofs and 364 challenge definitions.
See README for the incremental cost; all previous measurements are unchanged.

For generic edge transport, partition the strict edge-index domain using
`natural-add-interval`. In the prefix, use the inclusive-prefix evaluation
law at k and natSucc(k); its endpoint premise covers the shared vertex.
In the suffix, use translated evaluation at j and natSucc(j), with a shared
natural successor/translation equality. Transport the endpoint pair through
an arbitrary binder predicate. Specialize this once to axis alignment for
validity, and later to grid edges and trace containment. Avoid re-expanding
the piecewise graph or duplicating these proofs for each geometric predicate.


### Concatenation geometry milestone

The successor-translation lemma, generic edge-predicate transport, geometric
validity, trace-to-edge containment and common ambient-set containment are
implemented and independently checked. There are 368 checked topology proofs
and 369 challenge definitions. The five new proofs were checked incrementally
from the last full regression and separately from bare axioms; each saved
result replays in four steps. README records their costs.

This completes the previously planned edge transport: the strict index
partition handles two branches, while the inclusive-prefix theorem handles
the join boundary without an extra zero-length case split. Validity reuses
the same predicate law for alignment. Ambient containment reuses it for
edge-trace inclusions, then applies the existing trace-containment interface.

The exact trace-union identity remains. For the reverse inclusion, embed each
source edge into the concatenation using prefix/suffix evaluation and the
strict index partition; transport its axis trace by endpoint equality. Then
use whole-trace containment for each source. In the forward direction the
new ambient-containment theorem applies to the union of the two source
traces. After that, combine the existing single-edge grid refinements along
a finite walk by natural induction and the concatenation interfaces.


### Exact trace union and whole-walk refinement statement

The trace-union identity and both source-trace inclusions are now checked.
There are 370 implemented topology proofs and 372 challenge definitions.
The latest two proofs pass fresh-axiom and developed-state independent replay,
with four-step reuse. README records their incremental costs.

`finite-walk-grid-refinement` is defined but not yet proved. For the induction,
keep the original walk W and grid fixed. At index k in successor(length W),
maintain existence of a grid-edge walk from start(W) to graphApply(W1,k),
contained in trace(W). The base witness is a zero walk. If successor(k) is
in the closed domain, then k is an edge index. Its endpoints are grid
vertices and its edge is aligned; `finite-axis-grid-refinement` supplies the
next finite grid path. The edge trace lies in trace(W), so ambient weakening
and `concat-walk-in` join it to the induction witness. `concat-walk-edges`
preserves grid-edge predicates, and the endpoint laws identify the new ends.
Finally specialize at length(W). Use the existing `nat-weak-induction` and
ordinal successor comparison interfaces, not an expansion of the walk graph.
Jordan itself remains unproved.


### Whole-walk grid refinement completed

The bounded natural induction described above is implemented and checked.
It obtains a grid-edge walk from the start to each indexed vertex, and
specializes at the original length. The zero-length walk is covered by the
base case. This raises the implemented topology count to 371; Jordan is
still not proved. The new proof passes fresh-axiom and saved-state independent
checking, with four-step reuse. README records the cost.

Next consolidate the finite-grid input for later planar arguments: obtain
finite real coordinate sets from the vertices of a finite walk, and extend
to finitely many walks so that their refinements share a grid. Refined paths
stay inside the original traces, so disjointness is preserved without a new
metric estimate. Then develop finite grid-path simplification and the
rectilinear polygon separation lemmas required by the Thomassen/Hales route.
Do not confuse this combinatorial grid refinement with approximation of a
general continuous embedding; that later stage still needs its compact
separation and local endpoint arguments.


### Coordinate-grid construction

Defined `coordinateGridC(S)` from the real/imaginary coordinate images and
proved finiteness, real-coordinate typing, and membership for source complex
points. These are general finite-point-set results, not walk-specific ones.
There are 374 checked proofs and 375 challenge definitions; the three new
proofs pass fresh-axiom and developed-state replay with four-step reuse.
README records the costs.

For automatic walk grids, use the existing vertex image `funImage(W1)`.
Prepare a general finite-domain/function-image lemma, preferably via the
identity of the image with the image of domain under graphApply. A valid
walk has domain natSucc(length), so its domain is finite by natural
cardinality. This gives a finite vertex set without creating another vertex
representation. The grid-member law then supplies the universal grid-vertex
premise of `finite-walk-grid-refinement`. Finite unions of these vertex
images will give common grids for finite families of walks.


### Automatic individual-walk grids completed

The function-image-by-evaluation equation is proved in the shared graph
library. Natural cardinality plus finite-image preservation makes the vertex
image of a valid walk finite. Applying coordinate-grid membership to each
indexed vertex supplies all premises of whole-walk refinement; the final
automatic-grid theorem is a short specialization (212 exported steps).
There are 377 checked topology proofs and 378 challenge definitions. The
three new proofs pass fresh-axiom and saved-state independent replay, and
144 graph-library checks pass. README gives the cost breakdown.

For a common grid, collect the vertex images of a finite family using
indexed union. Their finiteness should use the existing finite-union-closure
library rather than a new induction on the walk family. The grid's coordinate
sets contain each individual vertex image, so the existing membership and
whole-walk refinement interfaces apply without modifying adjacency proofs.
This is needed before analyzing intersections between independently refined
paths on one grid.


### Common finite grids completed

The union of vertex images of a finite valid walk family is now proved finite.
Every member's vertices lie in that union, and each member admits a refinement
on its coordinate grid, preserving endpoints and staying in its own trace.
The finite-union closure instance is a reusable proof recipe, with no new
family induction. There are 380 checked topology proofs and 381 definition
checks. The new results pass fresh-axiom and saved-state independent replay;
README records their incremental costs.

The next phase is finite path simplification. A useful concrete route is to
prepare restriction/reindexing of a vertex graph to a contiguous index
interval, with validity, endpoints, edge-predicate and trace-subset laws.
Then repeated vertices permit deletion of the intervening subwalk using
concatenation. A least-length witness proves that distinct endpoints admit
a vertex-simple path. Closed walks need a separately stated cyclic version;
do not silently apply path simplicity to a closed polygon. Combine these
results with the existing common-grid and edge-intersection theorems before
attempting polygon separation or the later K3,3 argument.

### Slice reindexing interface

Four unconditional slice laws are now checked (384 proved challenges total):
graph/domain, natural length, evaluation, and endpoints. `sliceWalk` takes an
offset and an edge count, normalized with `toNat`. The next milestone is to
prove interval bounds and use them to preserve validity, arbitrary edge
predicates and trace inclusion. Loop deletion then combines two slices using
the existing concatenation laws. No simplicity or Jordan conclusion is claimed.

### Bounded slices preserve geometry

The index inclusions, edge-predicate transport, vertex-range inclusion,
validity, vertex-in-trace, trace inclusion and ambient containment are now
proved (392 topology results). All slice geometry requires the endpoint bound
`toNat(offset) + toNat(count) ∈ succ(originalLength)`; a zero count needs no
special geometric case. The next unproved step is repeated-vertex deletion:
retain `(0,i)` and `(j,n-j)`, concatenate at equal vertices, and establish
strictly smaller length. Reuse arbitrary edge-predicate preservation to keep
both slices and their concatenation in the same grid. Then choose a
minimum-length witness and exclude repeated vertices. This does not yet
supply the separate cyclic simple-polygon or Jordan separation arguments.

### Repeated-vertex deletion

`eraseWalkLoop` and its strict index-shortening theorem are proved. The result
has the original endpoints, stays in the original trace and has smaller natural
length. Next preserve an arbitrary edge predicate through this operation,
using the existing slice and concatenation predicate laws. Select a minimum
length among walks satisfying the endpoint, trace and edge conditions using
`membershipMinimum`; the predicate over lengths need not first be collected
as a set. Deletion contradicts minimality whenever two vertices repeat.
Use paired vertex indices in the no-repetition predicate. Finally combine
vertex simplicity with the grid-edge intersection classification; do not
identify vertex simplicity with a geometric arc before that step.

Verification checkpoint: the full regression through 392 topology proofs
passed, matching the accumulated cost totals. The two loop-deletion proofs
extend that checkpoint to 394 with fresh/incremental independent checks and
four-step saved-result reuse.

### Minimum-length simple walks

Loop deletion now preserves arbitrary edge predicates. `walk-simple-reduction`
uses membership-minimal length among candidate witnesses to rule out repeated
vertices. It preserves endpoints, containment in the original trace and the
edge predicate. Composing with coordinate-grid refinement proves
`walk-simple-grid-refinement`. All three new results are checked, bringing the
topology catalog to 397 proved results and 398 statements.

Next expose vertex simplicity as injectivity of the indexed vertex values,
then use the grid intersection classification to prove that nonadjacent edges
cannot meet. Parametrize the resulting nontrivial walk as an injective
continuous curve (with distinct endpoints). Handle the zero-edge case as a
singleton and keep closed polygons in a separate cyclic formulation. A
vertex-simple grid walk is not yet a formally proved topological arc.

### Intersection control for simple grid walks

Vertex equality now implies index equality on the closed vertex domain.
Grid edges with disjoint endpoint sets have disjoint traces, independently of
any walk. Combining these gives disjoint traces for edges of a simple grid
walk whenever their two endpoint-index sets are disjoint (400 checked topology
results). Still needed: the natural-index characterization of nonadjacency,
and exact singleton intersection for consecutive edges. Then build and prove
the injective continuous parametrization. The zero-length and cyclic closed
cases remain separate; Jordan is not yet established.

### Complete local edge intersection cases

Consecutive edges of a simple grid walk meet exactly at the shared vertex.
Ordered nonadjacent edges (`natSucc(i) ∈ j`) have disjoint traces. Both results
assume their indices are edge indices. The generic shared-endpoint geometry
and natural successor-pair disjointness are separately stored. Five new
checked results bring the catalog to 405 proofs and 406 statements.

Next reuse `concatCurve` to construct arcs inductively. First prove that
concatenation preserves injectivity when its two input arcs meet only at their
joined endpoint. Maintain exact image equality with the appropriate prefix
walk trace, then use the edge-intersection results at the induction step.
No equal-duration parametrization or integer-part operator is required.
The zero-edge case is a singleton, and a simple closed polygon needs the
separate endpoint-identification/cyclic form. Jordan remains unproved.


### Arc concatenation proved

Four additional checked results establish affine parameter recovery, the
shared joined-curve parameter lemma, concatenation injectivity, and arc
concatenation. There are now 409 proofs and 410 statements. All four were
checked fresh and incrementally, including independent checking and saved
result reuse. See README for measured costs. Next establish segment arcs and
exact-image arc parametrization of nontrivial simple grid walks; the cyclic
case and Jordan separation theorem remain outstanding.


### Segment arcs and reversal proved

Five checked additions provide inverse affine parameter recovery, scalar
injectivity on all reals for strictly increasing endpoints, horizontal and
vertical segment arcs, and preservation of arcs under reversal. There are now
414 implemented proofs and 415 definition challenges. Fresh and incremental
proofs, independent checking, and four-step saved-result reuse all pass.
The cost is recorded in `build/jordan/segment-arc-costs.json` and the README.

For a directed grid edge, use an increasing segment or its reversal. Package
its exact endpoints and image as one interface before the simple-walk induction.
That induction still needs the prefix/last-edge trace-intersection lemma. The
cyclic endpoint-identification case and Jordan separation remain unproved.


### Exact directed edge interface proved

`grid-edge-arc` now proves arc status, exact endpoints, and exact image for the
existing directed axis curve. It uses scalar/coordinate segment injectivity
in either strict endpoint order and a separately stored neighbor separation
lemma. There are now 419 implemented proofs and 420 definition challenges.
All five additions passed fresh/incremental proving, independent checking,
and four-step saved-result reuse; the two original coordinate arc proofs
also passed fresh regression checks after their shared routine changed.

Next show that the trace of a simple grid walk restricted to a prefix meets
the next edge only at the prefix endpoint. Maintain exact image equality in
the subsequent induction constructing a nontrivial simple-walk arc. No new
curve evaluator is required; the cyclic case still needs separate treatment.


### Prefix intersection premise proved

Three checked results give the endpoint-exclusion edge lemma, its earlier-edge
specialization for a simple walk, and the whole-prefix intersection bound.
The prefix uses `walkTraceC((j,F))` with the original full vertex graph; no
restricted graph or new validity proof is needed. The result is containment
in the joining singleton, exactly as required by `arc-concat`. All three pass
fresh/incremental proving, independent checking, and four-step saved reuse.
There are 422 implemented proofs and 423 definition challenges.

Next prove the trace successor identity by `set_iunion_insert`, then use
natural induction to construct arcs for nonzero prefixes. Keep the original
walk and grid fixed in the induction and maintain both endpoints and exact
image equality. The one-edge base comes from `grid-edge-arc`; the successor
uses the proved prefix intersection bound and `arc-concat`. Cyclic curves and
Jordan separation remain unproved.


### Trace recursion and arc induction pieces proved

The zero and successor prefix-trace formulas are checked. Kernel equality
through indexed union avoids the more expensive conditional binder transport.
`walkArcC(curve,walk)` now records arc status, both endpoints, and exact image.
The one-edge base and the simple-grid successor extension are separately
proved and cached. Four additions passed fresh/incremental proving, independent
checking, and four-step saved-result reuse. There are now 426 implemented
proofs and 427 definition challenges.

Next wrap the base and step in bounded natural induction, keeping the original
walk and grid fixed. Use zero as a vacuous index and one edge as the first arc;
no arc should be claimed for a zero-edge singleton. At the final length, unfold
the endpoint/trace interfaces to identify the projection-built prefix with the
original walk; do not assume pair eta for arbitrary objects. Cyclic polygons
and Jordan separation remain unproved.

### Simple-walk arc existence and reachability proved

Bounded natural induction now assembles the one-edge base and prefix
extension into an exact arc parametrization for every nonzero simple grid
walk. The induction keeps the original graph fixed and does not require
validity of the raw prefixes. Its final interface conversion does not use
pair eta.

Distinct rectilinearly joined points now admit an injective path in their
ambient set. The proof reuses simple-grid refinement, exact arc existence,
and walk containment. The reusable predicate is `arcJoinedC`.

Four additions cost 16,373 exported / 23,811 generated steps. All passed
fresh/incremental proving, independent checking and saved-result reuse.
There are 430 implemented proofs and 431 definition challenges.

Next specialize arc reachability to open connected plane sets, then handle
the cyclic case: a simple closed grid polygon allows its initial/final
vertex to repeat but no other vertices. The open-walk injectivity theorem
must not be applied unchanged to that case. Polygon separation and the
passage from general Jordan curves to separation remain open.

### Open-set arc reachability interface proved

Distinct points of an open connected plane set admit an arc in that set.
A path in an open set between distinct endpoints likewise admits an arc
replacement. Both are small compositions of stored reachability theorems.
Arc joining also has checked symmetry and ambient-containment laws.

There are 434 implemented proofs and 435 definition challenges. The four
new results cost 4,150 exported / 6,001 generated steps. Fresh, incremental,
saved-reuse and independent checks pass. A unary-alias mismatch in the
integer normalization interface, exposed by the fresh dependency order,
was fixed and checked with targeted arithmetic regressions.

The next substantial task is cyclic parametrization. Unlike a simple open
walk, a simple cycle repeats its initial vertex at its final index.
Separate that permitted equality in the combinatorial predicate, and prove
injectivity only on the half-open parameter interval required by
`simpleClosedCurve`. Use the existing affine parameter recovery and grid
intersection lemmas; do not replace this condition with full closed-interval
injectivity. Polygon separation and general Jordan separation remain open.

### Two-arc cyclic assembly proved

The general cyclic parametrization step is now available as `arc-cycle`:
two arcs with oppositely paired endpoints and no other common image points
concatenate to a simple closed curve. The underlying injectivity proof
works on [0,1), keeping the permitted final/initial repetition separate.
It shares its affine case analysis with open-arc concatenation, whose
measured proof cost is unchanged.

Four additions cost 20,135 exported / 32,920 generated steps. Fresh,
incremental, independent and saved-reuse checks pass. The registry now has
438 implemented proofs and 439 definition challenges.

Next supply the combinatorial/geometric hypotheses from a simple cyclic
grid walk. Its first vertex may repeat only at the final index. Split off
one edge (or split into two nontrivial open walks), use the exact walk-arc
image interface, and prove that the two traces meet only at their two
endpoints. Then apply `arc-cycle`. Polygon separation and the passage
to arbitrary simple closed curves remain open.

### Closing-edge intersection bound proved

The geometric premise for cyclic assembly is now proved. A vertex-simple
grid walk of length at least two, whose endpoint-to-start pair is a grid
edge, has trace intersection with that closing edge contained in the two
endpoints. The proof first handles a single edge using vertex injectivity
and then lifts the result through the trace's indexed union.

Three results add 14,239 exported / 21,019 generated steps. Fresh,
incremental, independent and saved-reuse checks pass. There are 441
implemented proofs and 442 definition challenges.

Use the existing open walk plus a separate closing edge as the polygon
representation. This avoids slicing a cyclic vertex graph merely to remove
its duplicated final vertex. Next package the predicate and trace, obtain
the exact open-walk arc and closing-edge arc, transport the proved
intersection bound through their image equalities, and apply `arc-cycle`.
This will give the simple closed curve with the polygon's exact trace.
Polygon separation and general Jordan separation remain open.

### Grid polygon parametrization and compactness proved

The named `gridPolygonC(W,G)` and `polygonTraceC(W)` definitions keep
the closing edge separate from the vertex-simple open walk. The exact
simple-closed-curve witness is proved by joining the walk arc to this edge,
transporting the closing-intersection bound through their exact images.
The proof concludes image equality with the polygon trace. Compactness
and openness of its complement are proved using the continuous-curve
library.

Four results cost 14,950 exported / 20,711 generated steps. Fresh,
incremental, saved-reuse and independent checks pass. There are 445
implemented proofs and 446 definition challenges.

Next prove separation for grid polygons. The current parametrization
theorem supplies the topological interface but cannot replace a separation
argument. Develop the finite grid-side/cell adjacency argument and show
that the open complement has exactly two path components, then use the
already established open-set component interfaces. The passage to
arbitrary Jordan curves remains a later, separate stage.

### Grid-cell exclusion proved

The coordinate-line set and open rectangle definitions are available.
A cell is specified by two pairs of consecutive increasing grid
coordinates. Grid-edge traces lie on the coordinate lines, while a cell's
open rectangle is disjoint from those lines and hence from every grid edge.
The proofs use the existing fixed-coordinate and consecutive-coordinate
interfaces; no new arithmetic or polygon parametrization is unfolded.

Five results add 11,525 exported / 17,138 generated steps. Fresh,
incremental, independent and saved-reuse checks pass. There are 450
implemented proofs and 451 definition challenges.

Next prove the rectangle topology and place polygon traces on their grid
lines. Cell interiors can then be assigned to complement components.
The full finite adjacency argument must also handle unbounded exterior
regions and crossing unused edges; bounded open cells alone do not cover
the complement. Exactly-two-component separation remains unproved.

## Polygon traces avoid open grid cells

The walk-trace theorem uses the singleton-plus-indexed-union definition of
the trace, the start vertex, and the individual edge containment theorem.
It needs a natural length, not a full walk-validity proof or an induction.
The polygon result combines this with containment of the closing edge.
Cell–polygon disjointness then applies the reusable set lemma
`disjoint(A,B) && subset(C,B) -> disjoint(A,C)`. The same lemma reduces
the earlier cell–edge proof by 60 exported steps.

The four new results add 9,423 exported / 12,690 generated steps and
117,045 certificate bytes. Including the earlier proof's reduction, the
increment is 9,363 exported / 12,668 generated steps and 116,131 bytes.
Each result passes fresh-axiom generation, incremental saved-theory generation,
independent checking, and four-step reuse of the saved theorem. There are
454 implemented proofs and 455 definition challenges. The full-suite
checkpoint remains 392; subsequent milestones were checked individually.

The next geometric work is rectangle openness and connectedness, followed by
component adjacency across unused edges, including unbounded exterior regions.
These containment lemmas do not yet prove polygon separation or Jordan.

### Rectangle topology: openness

For a point `(x,y)` strictly inside `(a,b) × (c,d)`, use
`min(min(x-a,b-x),min(y-c,d-y))` as a positive radius. The coordinate
bounds for a metric ball imply all four strict rectangle inequalities,
using the shared strict-translation and difference-cancellation recipes.
This is unconditional in the rectangle endpoints: an empty rectangle has
no local obligations. No case split on emptiness is required.

Next prove coordinate-segment containment using `interval-strict-bounds`,
then join two rectangle points through `(re(q),im(p))`. This should reuse
the existing horizontal/vertical segment and path-concatenation interfaces,
rather than reprove continuity. Path connectedness then gives connectedness.

## Rectangle paths and connectedness

A shared coordinate-membership lemma reduces complex-pair membership to
four real inequalities. `interval-strict-bounds` proves containment for
horizontal and vertical segments; their existing continuity theorems then
give paths. Two points join through `(re(q),im(p))`, whose membership follows
by taking one coordinate bound from each endpoint. Existing endpoint and
path-transitivity lemmas assemble the route. Universal closure gives path
connectedness, and the general path-connected-implies-connected theorem
finishes the result. None of these statements requires nonemptiness.

The nine separately saved results add 10,194 exported / 15,006
generated steps and 127,397 certificate bytes. Generating only the final
connectedness challenge from the preceding saved theory exported 6,966 steps
in the debug measurement: that certificate omits intermediate facts retained
by the separate library challenges. These are different measurement scopes.

All nine results pass fresh-axiom generation, incremental generation,
independent checking and four-step saved-result reuse. All 465 definition
challenges pass; 464 implemented proofs match the test registry. The full-suite
checkpoint remains 392; subsequent additions were checked individually.

Next place cell interiors in complement components and handle adjacency
across unused edges. Nonemptiness of a genuine consecutive-coordinate cell
and the unbounded exterior still need their geometric lemmas. Jordan
separation is not yet proved.

## Grid-cell component assignment and nonemptiness

The general `path-connected-subset-component` lemma puts any path-connected
subset into the ambient path component of any chosen point of the subset.
Unlike the earlier connected-subset result, it needs no openness assumption
on the ambient set. Its proof directly uses path joining and enlargement.

Cell–polygon disjointness and complex typing give containment in the plane
complement. Combining that with rectangle path connectedness gives the
component assignment in 216 exported steps. This statement takes a cell
point as a parameter; it does not introduce another chosen-point definition.

`rectangle-nonempty` uses rational density independently in the two strict
coordinate intervals and the complex-pair membership lemma. The definition
of consecutive grid coordinates then yields `grid-cell-nonempty`. No numeric
midpoint calculation is needed.

These five results add 8,412 exported / 12,473 generated
steps and 104,167 certificate bytes. Fresh and incremental generation,
independent checking, and four-step saved-result reuse pass for every result.
All 470 definition challenges pass and 469 proofs match the test registry.
The full-suite checkpoint remains 392; later milestones were checked individually.

Next establish component adjacency across unused grid edges and account for
unbounded exterior regions. These cell results do not yet establish that
there are exactly two components.

## Closure as the local crossing interface

`closureC(A)` consists of complex points whose every positive real-radius
ball meets A. It is defined in the general plane-topology module; its
proofs live in `prover/topology/closure.inc`. Plane sets lie in their closure,
and closure is monotone. The path-connected-subset component lemma also
lives in that general module now, rather than among the grid proofs.

`closure-component` states that if U is open, A is a path-connected subset
of U, and p belongs to both U and the closure of A, then A lies in the
path component of p in U. An ambient ball around p meets A at q; the ball
joins p to q, and path connectedness joins q to all of A. Existing component
equality transports the resulting inclusion. No boundary regularity of A
is assumed.

The three results add 11,588 exported / 15,510 generated
steps and 144,757 bytes. Each passes fresh and incremental generation,
independent checking and four-step saved-result reuse. All 473 definition
challenges pass and 472 implemented proofs match the registry. The full-suite
checkpoint remains 392; later results have individual checks.

This supplies the topological part of crossing an unused grid edge. The
geometric task remains: show an interior point of the common side belongs
to both cell closures. One route is to approximate each coordinate inside
its open interval while staying in a given ball, using strict bounds and
rational density. The common point, if outside the polygon, then connects
both interiors by `closure-component`. Unbounded exterior regions and
exactly-two-component separation remain to be established.

## Closed rectangle points are approachable from inside

`interval-interior-approximation` assumes a<b, a<=p<=b and r>0. It
produces a real t strictly between a and b with |t-p|<r. The proof
uses rational density between `max(a,p-r)` and `min(b,p+r)`; strict-order
lemmas prove that this interval is nonempty. Normalizing the witness
provides real typing without extra endpoint assumptions. No endpoint
case split or explicit midpoint arithmetic is needed.

`rectangle-closure-point` applies this result in both coordinates and
combines the approximants with the complex-pair rectangle and ball
membership lemmas. Every complex point in the closed coordinate bounds
of a nondegenerate rectangle therefore lies in its metric closure,
including side points and corners.

The two separately saved results add 9,374 exported / 12,163
generated steps and 119,844 certificate bytes. Each passes fresh-axiom
and incremental generation, independent checking, and four-step saved reuse.
All 475 definition challenges pass and 474 proofs match the registry. The
full-suite checkpoint remains 392, with subsequent additions checked individually.

Next combine the rectangle closure theorem with `closure-component` for
a point on a common side that remains in the polygon complement. The
unused-edge combinatorics, exterior regions and exactly-two-component
separation remain unfinished.

## Connecting cells through a common boundary point

`closedRectangleC` packages the four weak coordinate bounds, restricted
to complex points. For strictly ordered endpoints it lies in the closure
of the corresponding open rectangle. A consecutive grid cell satisfies
these endpoint assumptions by definition.

`grid-cell-boundary-component` combines this inclusion with the open polygon
complement and the earlier closure/component lemma. A point of the closed
cell which is outside the polygon has the entire cell interior in its
complement component. This also covers corners. Applying the result twice
and taking a union proves `grid-cells-common-boundary-component`: both
interiors lie in the component of a shared closed-cell point outside the
polygon. No second coordinate approximation or path construction is needed.

The four results add 4,997 exported / 7,394 generated
steps and 62,053 bytes. The final two-cell application costs only
498 exported steps once the preceding results are saved. Fresh-axiom and
incremental generation, independent checking and four-step saved reuse
pass for all four. All 479 definition challenges pass and 478 implemented
proofs match the registry. The full-suite checkpoint remains 392; later
milestones have individual checks.

Next: establish avoidance at an interior point of an unused edge. The
existing distinct-edge intersection bound should imply that an interior
point of a grid edge can lie on another grid edge only when their endpoints
agree up to reversal. Apply this over the walk edges and closing edge, then
construct a common-side witness using density. The shared-point component
criterion above supplies the topological conclusion. Exterior regions and
exactly-two-component separation remain unproved.

## Edge interiors and omitted edges

`edgeInteriorC(E)` removes both endpoint values from the axis trace of E.
`sameEdgeC(E,F)` compares the two endpoint projections, allowing reversal;
it does not assume that the opaque pair operation is onto. Both are
definitions in the grid module, with no additional axioms.

The interior membership equation is a shared proof recipe. The existing
grid-vertex endpoint theorem proves that an edge interior contains no grid
vertex. The distinct-edge intersection theorem then proves that a grid
edge trace is disjoint from the interior of another edge when `sameEdgeC`
is false. The endpoint classification is reused without new coordinate
geometry. Reversed copies count as the same edge, so the disjointness
premise correctly excludes them.

The three results add 4,378 exported / 6,884 generated
steps and 53,769 bytes. Each passes fresh-axiom and incremental
generation, independent checking and four-step saved reuse. All 482
definition challenges pass and 481 proofs match the registry. The full-suite
checkpoint remains 392; later results have individual checks.

Next lift edge avoidance over a whole walk and its closing edge. Reuse
`walk-trace-containment` for the trace union rather than repeat indexed-union
bookkeeping: its start-point premise follows from the grid-vertex exclusion,
and its edge premises from the disjointness theorem above. An omitted-edge
predicate must check both the walk edges and the separately stored closing
edge, modulo reversal. The polygon-avoidance theorem and the final unused-side
crossing application are not yet proved.

## Polygon omission and local unused-edge crossing

`polygonOmitsEdgeC(W,E)` says that every open-walk edge differs from E
up to reversal, and the separately stored endpoint-to-start closing edge
also differs. The definition makes both checks explicitly; omitting the
closing-edge check would be insufficient.

`grid-polygon-omitted-edge` puts the polygon trace in the complement of
the omitted edge's interior. The starting vertex is excluded by the
grid-vertex lemma. Per-edge disjointness and the general plane-complement
subset lemma provide containment for all walk edges, and the existing
`walk-trace-containment` theorem lifts it to the complete walk. The closing
edge is handled separately and the two traces are united. No new walk
induction or indexed-union membership proof is required.

`omitted-edge-polygon-complement` gives the useful reverse containment:
the edge interior lies in the polygon complement. Consequently,
`grid-cells-unused-edge-component` places both cell interiors in the same
complement component whenever their closed cells share a point in that
unused edge interior. The point is an explicit premise, not an unproved
chosen witness.

The four separately saved results add 12,478 exported / 18,062
generated steps and 155,100 bytes. Fresh and incremental generation,
independent checking and four-step saved reuse pass for all four. All 486
definition challenges pass and 485 proofs match the registry. The full-suite
checkpoint remains 392; subsequent milestones have individual checks.

The remaining local geometric task is to construct the shared point for
a pair of adjacent cells and their common side. The finite adjacency and
parity argument, unbounded exterior, and passage from polygons to arbitrary
Jordan curves still remain.

## Interior points of coordinate sides

`horizontal-edge-interior-point` and `vertical-edge-interior-point` show
that a real coordinate strictly between two real endpoints gives a point
in the interior of their axis edge, at any fixed real coordinate. They
share one implementation. Segment coverage supplies trace membership;
coordinate projections and strict inequalities exclude equality with either
endpoint. A shared strict-order-excludes-equality recipe handles scalar
distinctness. The horizontal case also uses it to select the horizontal
branch of the axis-curve definition; the vertical branch follows from
equality of the fixed coordinates.

The two results add 8,204 exported / 13,014 generated
steps and 105,150 bytes. Both pass fresh and incremental generation,
independent checking, and four-step saved-result reuse. All 488 definition
challenges pass and 487 implemented proofs match the registry. The full-suite
checkpoint remains 392; subsequent milestones were checked individually.

These are the reusable geometric steps for constructing a common-side
witness. The existential construction is still to do: choose an intermediate
real coordinate by density, apply the appropriate lemma, and use the closed
rectangle bounds to put the point in both cells. Then the unused-edge crossing
theorem applies without an assumed boundary point.

## Constructing a common-side witness

For real a<b<c and d<e, the vertical-side theorem constructs a point in
both closed rectangles `[a,b] × [d,e]` and `[b,c] × [d,e]`, and in the
interior of the side from `(b,d)` to `(b,e)`. The horizontal theorem
interchanges the coordinate directions. The input packs `(a,(b,c))` in X
and `(d,e)` in Y. The conclusion existentially quantifies the complex
point and contains all three membership facts together.

Rational density gives an intermediate coordinate; `toReal` supplies its
real typing. The preceding edge-interior lemma proves side membership,
while weak coordinate bounds prove membership in both closed rectangles.
The two orientations share one implementation. The open and closed
rectangle pair-membership recipes now also share their coordinate proof.

The three results add 7,372 exported / 9,702 generated
steps and 92,093 bytes. Fresh and incremental certificates, independent
checking and four-step saved reuse pass for all three. The refactored open
rectangle coordinate theorem was separately checked from fresh axioms and
its archived incremental input; its cost remains 603 exported / 691 generated
steps. All 491 definition challenges pass and 490 proofs match the registry.
The full-suite checkpoint remains 392; later results have individual checks.

Next specialize these witnesses to consecutive-coordinate grid cells and
combine them with the unused-edge crossing theorem. The coordinate witness
is now proved, but the finite cell-adjacency formulation and global separation
argument remain unfinished.

## Crossing an omitted common side

The horizontal and vertical grid-cell crossing theorems now construct the
common-side point themselves. Their assumptions are three consecutive-coordinate
relations, a polygon on the same grid, and omission of the shared side. Their
conclusion supplies a point outside the polygon whose path component contains
both cell interiors. No boundary witness is assumed.

Both orientations share a proof implementation. It derives the cell and edge
predicates, applies the common-side witness theorem, and reuses the omitted-edge
component theorem. Endpoint containers are transported through their defining
equations: the proof does not assume that every object is a pair.

The two results add 6,289 exported / 8,685 generated kernel steps and 79,457
certificate bytes. Each passed incremental and fresh-axiom generation and
independent checking; saved-result reuse exports four steps. All 493 definition
challenges pass, and all 492 implemented proofs match the test registry. The
full-suite checkpoint remains 392; subsequent results were checked individually.

This completes the local crossing criterion. Finite cell adjacency and parity,
handling the unbounded exterior, polygon separation into exactly two components,
and passage to arbitrary simple closed curves remain to be proved.

## Identifying components along a cell chain

Two general lemmas now identify components without reopening their paths:

* `path-component-common-point`: membership of one point in both components
  implies equality of the components.
* `path-component-common-subset`: a nonempty set contained in both components
  implies equality of the components.

Both take the two component roots in X and the ambient set together with the
common point/subset in Y. Neither needs openness or grid assumptions. The first
uses the existing path-component equality theorem twice. The second chooses a
member of the common subset and invokes the first. This lets successive local
crossing witnesses be identified using their shared nonempty grid cell, without
repeating the geometric or path-concatenation proofs.

They add 3,509 exported / 5,346 generated kernel steps and 42,696 certificate
bytes to the preceding saved theory. Fresh and incremental certificates passed
independent checking, and saved-result reuse exports four steps. The registry
contains 494 implemented proofs; the definition catalog contains 495 challenges.
The full-suite checkpoint remains 392; later results are checked individually.

Finite adjacency chains and the global parity/separation argument remain to be
constructed. These component lemmas provide the shared-cell step for that work;
they do not yet establish a finite adjacency theorem or Jordan separation.

## Finite equality propagation

`finite-sequence-constant` proves that a sequence with equal consecutive values
up to a natural index n has equal values at zero and n. Its inputs are the
natural index X and the graph Y. The hypothesis universally quantifies the
indices in X; it does not require graph validity, since `graphApply` is total.

The proof uses weak natural induction on k with the bounded invariant
`k ∈ ordSucc(n) => f(0) = f(k)`. Ordinal successor comparison supplies k<n
in the successor case, and equality transitivity combines the induction
hypothesis with the next edge. This packages the induction needed to propagate
component labels along a finite cell chain, without geometry in the induction.
The component-label specialization is still to be done.

The incremental certificate adds 4,388 exported / 6,505 generated steps and
56,216 bytes. A fresh-axiom proof exports 53,852 steps including its arithmetic
and set-theory dependencies, without needing the topology library. Both were
independently checked; saved-result reuse exports four steps. All 496 definition
challenges pass and 495 implemented proofs match the test registry. The full
suite checkpoint remains 392; subsequent results have individual checks.

## Finite chains of path components

`finite-path-component-chain` specializes finite equality propagation to
components. X packs the natural length n and a sequence graph f; Y is the
ambient set. If f(k) and f(natSucc(k)) are path joined in Y for every k in n,
then the components of f(0) and f(n) in Y are equal. The zero-length case is
included, with no typing or openness assumption added.

The proof constructs a finite graph of labels `pathComponentC(f(k), Y)` on
ordSucc(n). The existing component-equality theorem supplies equality at each
edge, and `finite-sequence-constant` propagates it to the endpoints. Graph
application and the index bounds are handled once in this specialization;
there is no second induction or geometric unfolding.

The incremental cost is 4,157 exported / 5,927 generated kernel steps and
52,780 bytes. Fresh and incremental certificates pass independent checking;
saved-result reuse exports four steps. All 497 definition challenges pass,
and 496 implemented proofs match the registry. The full-suite checkpoint
remains 392; later results have individual fresh and incremental checks.

The remaining cell-chain work is to choose an interior representative for
each nonempty cell and derive the consecutive path-joining hypotheses from
local omitted-side crossings. Finite grid adjacency, parity, unbounded exterior
handling and the global Jordan separation argument are still unfinished.

## Chosen representatives and local joins

`cellPointC(X)` chooses a member of the open rectangle with endpoint pairs
X0 and X1. `grid-cell-point-member` proves that this representative is in the
cell whenever X is a grid cell; no property is asserted for an empty rectangle.
The definition is independent of the polygon and the particular grid containing
that cell, so repeated appearances use the same point.

`path-component-members-joined` provides the general fact that two members of
one component are path joined. The horizontal and vertical
`cell-points-joined` challenges then have exactly the consecutive-coordinate,
polygon and omitted-side assumptions of the earlier crossing challenges. Their
conclusions join the chosen cell points in the polygon complement. They reuse
the existential crossing witness and its inclusion of both interiors, without
repeating the common-side geometry.

The four results add 9,946 exported / 14,909 generated steps and 122,013 bytes.
Each passes fresh and incremental generation, independent checking, and
four-step saved-result reuse. All 501 definition challenges pass, and 500
implemented proofs match the test registry. The full-suite checkpoint remains
392; later results have individual fresh and incremental checks.

The local crossings now provide the point-level joins needed by finite chains.
An explicit cell adjacency relation and its finite sequence formulation remain
to be assembled, followed by parity and global separation. Unbounded exterior
handling and the passage from polygons to arbitrary Jordan curves are unfinished.

## Geometric cell adjacency and finite chains

`cellAdjacentC(X,Y)` takes a pair of cells in X and a pair (grid, polygon) in
Y. It existentially specifies three consecutive normal coordinates and two
consecutive tangential coordinates for an omitted horizontal or vertical side.
The cells are the canonical pairs of coordinate spans supplied by this witness;
`sameEdgeC` allows either traversal direction. Adjacency is therefore a geometric
predicate, not a definition in terms of path components. It does not assume
surjectivity of the opaque pairing operation.

`adjacent-cell-points-joined` proves that the two chosen representatives are
path joined in the polygon complement. It reuses the horizontal/vertical
crossing laws and reverses the joining path for the opposite traversal order.
Transport through `cellPointC` uses its context law and object substitution,
which handles the choice binder without assuming a pointwise choice axiom.

`finite-cell-component-chain` takes a natural length n and a graph of cells.
If consecutive cells are adjacent, the components of the chosen representatives
at zero and n are equal. It maps the cell graph to its representatives and
applies `finite-path-component-chain`, with no new induction. The index-domain
bookkeeping for the two map constructions is now shared in source.

The new results add 14,561 exported / 20,495 generated steps and 186,681 bytes.
Fresh and incremental certificates pass independent checking; saved-result
reuse exports four steps. The refactored older component-chain proof was also
checked on its archived incremental input and remains 4,157 exported / 5,927
generated steps. All 503 definition challenges pass and 502 proofs match the
registry. The full-suite checkpoint remains 392; later results have individual
fresh and incremental checks.

This establishes connectivity along finite cell-adjacency chains. It does not
yet classify the adjacency classes or prove that their number is two. Parity,
unbounded exterior handling, coverage beyond open cell interiors, polygon
separation, and passage to arbitrary simple closed curves remain unfinished.

## Coordinate half-planes for the exterior

The four new sets `rightHalfPlaneC`, `leftHalfPlaneC`, `upperHalfPlaneC` and
`lowerHalfPlaneC` select complex points whose real or imaginary coordinate is
strictly above or below the argument. Their path-joining and path-connectedness
laws are proved for every argument (the real comparisons normalize it).

Two points in one half-plane are placed in a finite open rectangle inside that
half-plane. For each coordinate, a shared enclosure recipe chooses
`r = 1 + max(abs(a),abs(b))` and proves `-r < a,b < r`; the constrained rectangle
side is replaced with the half-plane boundary. Rectangle path joining and
ambient-set inclusion then finish the proof. No new explicit path construction
or unbounded-domain continuity proof is needed. All four orientations share
this implementation and the enclosure recipe.

The eight results add 21,696 exported / 33,861 generated steps and 269,496
certificate bytes. Each passes incremental and fresh-axiom generation,
independent checking and four-step saved-result reuse. All 511 definition
challenges pass; all 510 implemented proofs match the registry. The full-suite
checkpoint remains 392; subsequent results have individual fresh and incremental
checks.

These are ingredients for the exterior, not yet an exterior-component theorem.
Next combine the half-planes around a bounding square using their nonempty
corner overlaps, then relate that connected exterior to complements of bounded
sets. Grid-boundary coverage, parity, exactly-two-component separation and the
arbitrary-curve passage remain unfinished.

## Connected exterior of a closed rectangle

`rectangleExteriorC(X,Y)` is defined as the plane complement of the closed
rectangle with horizontal endpoints X0,X1 and vertical endpoints Y0,Y1.
`rectangle-exterior-halfplanes` identifies it with the union of the right,
upper, left and lower exterior half-planes. This is a set-extensionality proof:
point membership reduces to the four coordinate inequalities and Boolean
reasoning, with no assumption that the bounds are ordered.

`rectangle-exterior-connected` groups the right/upper and left/lower half-planes.
An explicit corner point belongs to each pair, and a third point belongs to both
groups. Three applications of connected union finish the proof. The same shared
coordinate-enclosure recipe supplies all corner coordinates. The additional
`rectangle-exterior-nonempty` theorem provides a point even for degenerate or
reversed bounds, so later component arguments can choose an exterior base point.

The three results add 17,707 exported / 24,850 generated steps and 224,547 bytes.
All pass fresh and incremental generation, independent checking, and four-step
saved-result reuse. Fresh nonemptiness testing exposed a preparation-order issue
hidden by saved theories: the coordinate-enclosure recipe must be prepared before
geometric folds are entered. Its preparation is now shared by the half-plane and
exterior proofs. The earlier right-half-plane proof was independently rechecked
on its archived incremental input: it still exports 4,015 steps, with 5,983
generated steps (two additional preparation calls).

All 514 definition challenges pass and 513 implemented proofs match the registry.
The full-suite checkpoint remains 392; later results have individual fresh and
incremental checks. The next exterior step is to put this connected region in
the complement component of a polygon or other closed set contained in the
rectangle. Uniqueness of the unbounded component, grid-boundary coverage, parity,
exactly-two-component separation and the arbitrary-curve passage remain open.

## The exterior component and the other components

`plane-complement-antitone` supplies the general inclusion reversal for plane
complements. `rectangle-exterior-component` now proves: if A lies in a closed
rectangle and its complement is open, there exists p in that complement whose
path component contains the entire rectangle exterior. It chooses p using the
nonempty-exterior theorem and applies the existing connected-subset component
lemma; it does not repeat the connectivity argument.

`rectangle-other-components-inside` proves that every component distinct from
one containing the exterior is contained in the closed rectangle. A point of
such a component outside the rectangle would lie in both components, forcing
them equal by `path-component-common-point`. This theorem needs only the exterior
inclusion and inequality of components, not an additional openness assumption.

The three results add 7,710 exported / 11,584 generated steps and 94,881 bytes.
All pass fresh and incremental generation, independent checking, and four-step
saved-result reuse. The consumer of the older component-subset lemma now accepts
both its named-component and expanded-selection forms through checked equalities;
the two forms appeared in fresh and saved-theory tests respectively. All 517
definition challenges pass, and 516 implemented proofs match the registry.
The full-suite checkpoint remains 392; later results have individual checks.

To finish uniqueness of the unbounded component, the remaining metric facts are
boundedness of a closed rectangle and unboundedness of its exterior. Bounding
polygons then follows from the existing compactness/boundedness machinery.
Grid-boundary coverage, parity, exactly-two-component separation and passage to
arbitrary simple closed curves remain unfinished.

## Bounded rectangles and the unique unbounded component

`closed-rectangle-bounded` puts any closed rectangle inside an origin-centered
ball, using the shared strict coordinate enclosures of its endpoint pairs.
`rectangle-exterior-unbounded` contradicts any proposed radius bound by choosing
a point farther to the right than both the rectangle and that radius. Both use
a shared origin-ball membership equation, reducing metric membership to the
absolute values of the two coordinates. Input normalization of absolute value
is handled separately from normalization of its output.

`rectangle-unbounded-component` now proves existence and uniqueness of the
unbounded path component of an open complement, assuming the removed set is
contained in a specified closed rectangle. It chooses the exterior component,
uses bounded-subset contraposition to make it unbounded, and uses containment
of every distinct component in the rectangle to make those components bounded.
The conclusion explicitly supplies a point in the complement, asserts its
component unbounded, and universally identifies every unbounded component with
it. No positivity or ordering restriction is imposed on the rectangle bounds.

The three results add 12,580 exported / 17,499 generated steps and 158,458 bytes.
Each passes fresh and incremental generation, independent checking and four-step
saved-result reuse. All 520 definition challenges pass, and 519 proofs match
the registry. The full-suite checkpoint remains 392; later results have
individual fresh and incremental checks.

Next remove the explicit enclosing-rectangle premise using boundedness, then
specialize to compact sets and polygon traces. This finishes the exterior
uniqueness part, not Jordan separation: grid-boundary coverage, parity, exactly
two components and the passage to arbitrary simple closed curves remain open.

## Compact complements have a unique unbounded component

`origin-ball-closed-square` encloses an origin-centered ball of radius r in
[-r,r] × [-r,r], without a positivity premise. `bounded-square-enclosure`
uses the radius already supplied by boundedness; it does not select another
bound or repeat the coordinate argument.

`bounded-unbounded-component` then applies the rectangle theorem to this square.
For an open complement of a bounded set, it supplies a point whose path component
is unbounded, and identifies every unbounded path component with that component.
`compact-unbounded-component` combines this with compact-closed and compact-bounded.
`grid-polygon-unbounded-component` specializes the compact result to polygon traces.
The latter two applications add only 99 and 92 exported steps respectively.

All five results pass fresh and incremental generation, independent kernel
checking, and saved-result reuse (four exported steps each). The increment is
8,022 exported / 10,756 generated steps, occupying 99,935 certificate bytes.
The cumulative measured topology chain is 1,760,778 exported / 2,558,081 generated
steps and 22,302,507 bytes. All 525 definition challenges pass; 524 implemented
proof names agree with the test registry. The full-suite checkpoint remains 392;
subsequent results have individual fresh and incremental checks.

This establishes exterior uniqueness, not Jordan separation. The next geometric
work is grid-boundary coverage and the finite separation/parity argument, followed
by exactly two components for simple polygons and passage to arbitrary curves.

## Closed-cell coverage of the complement

`grid-cell-boundary-joined` takes any point of the closed rectangle of a valid
grid cell, provided the point lies outside the polygon, and joins it to the
chosen interior representative. It applies the existing closure-component lemma
and the representative membership theorem. No distinction between an interior
point, a side point and a vertex is needed.

`grid-closed-cell-component` packages this as a subset theorem: the intersection
of the closed rectangle with the polygon complement lies in the component of
`cellPointC`. Thus the finite-cell analysis can cover closed cells rather than
leaving all grid lines untreated. `grid-cells-common-boundary-equal` identifies
the representative components of two cells whenever their closed rectangles
share a point outside the polygon. This includes shared vertices; it does not
assert that the two cells are side-adjacent in the adjacency graph.

The three proofs add 4,752 exported / 7,348 generated steps and 58,102 bytes.
The cumulative measured chain is 1,765,530 exported / 2,565,429 generated steps
and 22,360,609 bytes. Each passes fresh and incremental generation, independent
checking and four-step saved-result reuse. All 528 definition challenges pass,
and the 527 proof names match the implemented registry. The full-suite checkpoint
remains 392; later additions have individual fresh and incremental checks.

Still needed: a global finite-grid covering theorem, finite separation/parity,
exactly two polygon-complement components, and the passage to arbitrary Jordan
curves. The local closed-cell result does not itself prove that finitely many
cells cover an enclosing rectangle.

## Finite predicate propagation and adjacent crossings

`finite-predicate-chain` proves that a predicate true at index zero and preserved
by each successor step below a natural n is true at n. Values are obtained by
`graphApply` and rounded with `roundBool`; graph validity is unnecessary. Weak
natural induction carries the invariant only up to n, using ordinal successor
comparison to discharge the bound on each predecessor.

`finite-predicate-crossing` is the contraposition needed for grid coverage:
if the initial value rounds to true and the terminal value rounds to false,
there is an index k in n where the value is true and the successor value false.
Assuming there is no such witness makes every step preserve truth, contradicting
the endpoint via `finite-predicate-chain`. This is not a second induction, and
neither monotonicity nor real-valuedness is assumed.

The two results add 7,134 exported / 10,869 generated steps and 90,731 bytes.
The measured topology chain is now 1,772,664 exported / 2,576,298 generated steps
and 22,451,340 bytes. Fresh and incremental proofs, independent checks, and
four-step saved-result reuse all pass. All 530 definition challenges pass;
529 proof names match the implemented registry. The full-suite checkpoint remains
392, with later results individually checked fresh and incrementally.

Next specialize the predicate to “the coordinate is at most t” on a finite
coordinate walk. This supplies an adjacent interval containing t. Pairing the
two coordinate witnesses will cover points of an enclosing rectangle by closed
grid cells; the previously proved closed-cell component theorem then applies.
Endpoint equality and degenerate coordinate ranges must be handled explicitly;
the crossing theorem itself only addresses unequal endpoint predicate values.
Finite-grid coverage and Jordan separation are still unproved.

## Consecutive coordinate intervals cover thresholds

`finite-real-crossing` specializes predicate crossing by forming a graph of
labels “f(k) <= t” on the successor of the finite index domain. If f(0) <= t
and t < f(n), some k in n satisfies f(k) <= t < f(natSucc(k)). The result
requires only natural n: the sequence need not be monotone or a valid graph.
A shared helper transports the graph-label value through Boolean rounding,
using the proved proposition law of the comparison.

`coordinate-walk-crossing` adds the coordinate-walk edge property, yielding a
pair of consecutive grid coordinates bracketing the threshold. It reuses the
finite real crossing, without induction. `finite-grid-bracket` constructs a
coordinate walk between two supplied members a,b of a finite real grid, then
applies the crossing result whenever a <= t < b. The witness is a single pair,
not two nested existential binders.

The three results add 11,717 exported / 16,913 generated steps and 147,764 bytes.
The cumulative measured chain is 1,784,381 exported / 2,593,211 generated steps
and 22,599,104 bytes. All pass fresh and incremental generation, independent
checking and four-step saved-result reuse. All 533 definition challenges pass;
532 proof names match the implemented registry. The full-suite checkpoint remains
392; subsequent results are individually checked fresh and incrementally.

Next combine horizontal and vertical bracket witnesses to cover a point by a
closed grid cell. Enclosing grid bounds chosen strictly beyond the region of
interest avoid an extra outer-upper-endpoint case. This still requires proving
that the selected grid has those bounds and contains the polygon coordinates.
Finite-grid separation/parity and the arbitrary-curve passage remain open.

## Coverage by closed cells and their component representatives

`finite-grid-cell-cover` combines two coordinate bracket witnesses. Its hypotheses
say that both coordinate sets are finite subsets of the reals, that they contain
the corresponding rectangle endpoints, and that the point is in the open
rectangle. Its conclusion supplies a grid cell whose closed rectangle contains
the point. Thus internal grid lines and vertices are included in the coverage;
only the outer enclosing boundary is excluded. Choosing the enclosing bounds
strictly beyond the region of interest is sufficient for this use.

`finite-grid-component-cover` adds a grid polygon and membership of the point in
its complement. The supplied cell representative has exactly the same path
component as the point. This combines geometric coverage, the closed-cell
boundary joining law and equality of components of path-joined points.
Neither proof introduces an induction or a new axiom. The shared bounds
expression is a private definition builder, not an extra named predicate.

The two results add 6,704 exported / 9,008 generated steps and 84,144 bytes.
The cumulative measured chain is 1,791,085 exported / 2,602,219 generated steps
and 22,683,248 bytes. Both pass fresh and incremental generation, independent
checking and four-step saved-result reuse. All 535 definition challenges pass;
534 proof names match the implemented registry. The full-suite checkpoint remains
392, with subsequent additions individually checked fresh and incrementally.

Next give the finite combinatorics an explicit set of canonical cell records,
and establish the required bounding grid for a polygon. A valid `gridCellC`
predicate only constrains projections: it does not imply that an arbitrary
object equals the pair of its projections. The finite set should therefore
use explicit coordinate pairs, and coverage witnesses must be put in that
canonical form before claiming membership in that finite set. Separation/parity,
exactly two polygon-complement components and the arbitrary-curve passage remain
open.

## The finite set of canonical cells

`gridCellsC(G)` selects `gridCellC(c,G)` from
`cartProd(cartProd(G0,G0), cartProd(G1,G1))`. The products enforce all three
pair shapes explicitly. Membership is proved as the conjunction of product
membership and grid-cell validity (`grid-cells-membership`), and validity is
also available directly (`grid-cells-valid`). `grid-cells-finite` uses three
applications of finite-product and one finite-subset application; it needs only
finiteness of the two coordinate sets, not their real-valuedness.

The incremental costs are 2,420 / 27,146 / 144 exported steps respectively.
The middle figure includes newly required cardinality library preparation:
a separate finite-product build exports 26,193 steps, while grid-cells-finite
from that saved state exports 2,279 steps. These separate runs have different
sharing and pruning boundaries, so their sizes are not an additive decomposition
of the combined proof. The separately prepared-state proof is independently
checked as well; its expression alignment is tested explicitly.

The three results add 29,710 exported / 42,164 generated steps and 381,537 bytes.
The cumulative measured chain is 1,820,795 exported / 2,644,383 generated steps
and 23,064,785 bytes. All pass fresh and incremental generation, independent
checking and four-step saved-result reuse. All 538 definition challenges pass;
537 proof names match the implemented registry. The full-suite checkpoint remains
392; subsequent additions are individually checked fresh and incrementally.

Next canonicalize the cell records supplied by geometric coverage, preserving
their closed rectangles and representative components, and establish membership
in `gridCellsC`. Arbitrary projection-valid cells are not automatically elements
of this set. Bounding-grid construction, finite separation/parity and the
arbitrary Jordan-curve passage remain open.

## Canonical records complete the finite-cell coverage interface

`cellRecordC(X)` rebuilds `((X00,X01),(X10,X11))`. Its geometry theorem
preserves the closed rectangle and the chosen interior representative without
any assumption. The validity theorem preserves `gridCellC` exactly. Neither
asserts `cellRecordC(X) = X`: opaque pairing is still not assumed surjective.
The representative equality follows by rewriting equal open rectangles through
context lift, membership and choice, using kernel congruence.

`grid-cell-record-member` uses validity to obtain the four coordinate-membership
facts and introduces the three product memberships. It then folds the selection
membership law, proving that the rebuilt record lies in `gridCellsC`.
`finite-grid-set-cover` and `finite-grid-set-component-cover` strengthen the
previous coverage theorems: their existential witnesses now explicitly belong
to the finite cell set. One preserves containment of the point in the closed
rectangle; the other preserves equality with the representative's component.

The five results add 10,088 exported / 14,799 generated steps
and 126,533 bytes. The cumulative measured chain is 1,830,883
exported / 2,659,182 generated steps and 23,191,318 bytes.
All pass fresh and incremental generation, independent checking and four-step
saved-result reuse. All 543 definition challenges pass; 542 proof names match
the implemented registry. The full-suite checkpoint remains 392; subsequent
additions are individually checked fresh and incrementally.

Next establish a suitably bounded grid for a polygon, then prove the finite
separation/parity argument over these canonical cells. The geometric-to-finite
coverage interface is now available, but no exactly-two-component conclusion
has yet been proved. Passage to arbitrary simple closed curves also remains.

## Extending grids with outer coordinates

`next-coordinate-union` preserves a consecutive coordinate pair when adjoining
any set whose elements avoid the pair's open interval. It retains endpoint
membership and order and combines the old and new no-intermediate-point facts
under a single quantifier. No finiteness assumption is needed.

`next-coordinate-padding` specializes this to adjoining two coordinates lo,hi
with lo <= the lower endpoint and the upper endpoint <= hi. `grid-neighbor-padding`
then handles either orientation of an adjacent pair, assuming both endpoints
lie between lo and hi. Equality at a bound is allowed. These laws support adding
an outer frame without invalidating the polygon's existing grid edges.
The neighbor theorem costs only 861 exported steps after the ordered lemmas;
there is no new induction or finite enumeration in any of these proofs.

The three results add 7,658 exported / 10,977 generated steps
and 96,897 bytes. The cumulative measured chain is 1,838,541
exported / 2,670,159 generated steps and 23,288,215 bytes.
All pass fresh and incremental generation, independent checking and four-step
saved-result reuse. All 546 definition challenges pass; 545 proof names match
the implemented registry. The full-suite checkpoint remains 392; subsequent
additions are individually checked fresh and incrementally.

Next lift padding to plane-grid edges and polygons, while proving finiteness and
real-valuedness of the padded coordinate sets. Then choose outer bounds and
combine the canonical-cell coverage with the exterior component. The finite
separation/parity argument and passage to arbitrary Jordan curves remain open.

## Padding the plane grid preserves local geometry

`paddedGridC(G,R)` adds the horizontal endpoints of rectangle R to G0 and its
vertical endpoints to G1. `grid-vertex-padding` preserves any old grid vertex,
without an assumption about the bounds. `grid-edge-padding` preserves an old
grid edge when both its endpoints lie in the closed rectangle R. The fixed
coordinate uses inclusion into the enlarged coordinate set; the varying
coordinate uses `grid-neighbor-padding`. Horizontal and vertical cases share
one implementation. The original grid may have other coordinates outside R.

The two results add 5,967 exported / 8,991 generated steps
and 74,297 bytes. The cumulative measured chain is 1,844,508
exported / 2,679,150 generated steps and 23,362,512 bytes.
Both pass fresh and incremental generation, independent checking and four-step
saved-result reuse. All 548 definition challenges pass; 547 proof names match
the implemented registry. The full-suite checkpoint remains 392; subsequent
additions are individually checked fresh and incrementally.

Next lift edge padding to polygons whose traces lie in R. For a walk edge,
use `grid-edge-endpoints`, `walk-edge-in-trace`, the inclusion of the walk trace
in the polygon trace, and the given trace containment to obtain endpoint
bounds. For the closing edge, its trace is already the second union term of
`polygonTraceC`. Preserve the simple-walk and length conjuncts unchanged.
Finiteness/real-valuedness of the padded grid, choice of outer bounds and the
finite separation/parity argument still remain.

## Polygon preservation under grid padding

`grid-polygon-padding` proves that a grid polygon whose trace is contained in
`closedRectangleC(R0,R1)` remains a grid polygon on `paddedGridC(G,R)`.
For each walk edge, endpoint membership in its segment, inclusion in the walk
trace, and inclusion in the polygon trace supply the rectangle bounds needed
by `grid-edge-padding`. The closing edge uses the other part of the polygon
trace union. Simple-walk and length conditions are retained unchanged.
No finiteness assumption or global bound on the original grid is needed.

This result adds 6,518 exported / 8,932 generated steps and 81,636 bytes.
The cumulative measured chain is 1,851,026 exported / 2,688,082 generated steps
and 23,444,148 bytes. Fresh and incremental proofs pass independent checking;
saved-result reuse exports four steps. All 549 definition challenges pass,
and all 548 proof names match the implemented registry. The full-suite
checkpoint remains 392; subsequent additions are individually checked fresh
and incrementally. Measurements: `build/jordan/polygon-padding-costs.json`.

Next establish finiteness and real-valuedness of padded coordinates and choose
outer bounds. This will connect finite cell coverage with the exterior
component. Finite separation/parity and the passage from polygons to arbitrary
Jordan curves remain to be proved.

## Finite padded frames

`padded-grid-finite` proves that padding two finite coordinate sets preserves
finiteness, without assumptions on the rectangle bounds. `padded-grid-frame`
adds that if the original coordinates and four bounds are real, the padded
coordinates are real and contain those bounds. Its conclusion is exactly the
two-axis hypothesis used by `finite-grid-cell-cover` and the corresponding
finite-set component coverage theorems. Bounds need not yet be ordered.

The reusable cardinal theorem `finite-upair` proves finiteness of unordered
pairs from finite singletons and finite union. Set algebra now also exposes
`set_union_singletons` (the raw equation `{a} union {b} = {a,b}`) and
`set_upair_subset` (two membership facts imply pair inclusion). No new
induction or axiom is involved.

Incremental costs are 3,263 exported / 5,890 generated steps and 40,396 bytes
for `padded-grid-finite`, and 4,482 / 6,572 steps and 55,702 bytes for
`padded-grid-frame`. The first figure includes reusable cardinal/set library
preparation. In a separate experiment, `finite-upair` alone adds 2,993 exported
/ 4,569 generated steps; with that saved, `padded-grid-finite` needs only 277
exported / 1,332 generated steps. These separate export boundaries have slightly
different pruning/sharing, so their counts are not added to the main chain.

The cumulative chain is 1,858,771 exported / 2,700,544 generated steps and
23,540,246 bytes. Both topology results and `finite-upair` pass fresh and
incremental independent checking and four-step saved-result reuse. All 551
Jordan definition challenges and 46 cardinal definition challenges pass;
550 topology proof names match the registry. The full topology suite checkpoint
remains 392, with later additions checked individually. Measurements are in
`build/jordan/grid-frame-costs.json`.

Next choose real outer bounds for a polygon and combine its finite coordinate
grid, padded frame, preserved polygon and finite-cell coverage. This prepares
the finite separation argument; it does not yet prove that there are two
components, or Jordan's theorem for arbitrary curves.

## Strict outer-square enclosure

`origin-ball-open-square` puts the origin-centered ball of radius r in the
open square (-r,r) times (-r,r). The proof shares its implementation with
`origin-ball-closed-square`: the latter only weakens the strict coordinate
bounds at the end. `bounded-open-square-enclosure` supplies a positive real
radius for any bounded plane set, using the same existential assembly as the
closed-square enclosure. `grid-polygon-enclosure` specializes this through
polygon compactness and compact boundedness. The trace is strictly inside the
square, so it cannot touch the eventual outer frame.

`rectangle-open-in-closed` gives the unconditional inclusion of any open
rectangle in the corresponding closed rectangle. This connects the strict
outer enclosure to the closed-containment premise of `grid-polygon-padding`.
It prepares real-order linearity before entering geometry folds, so it also
works when started from bare axioms.

Incremental exported/generated steps and bytes:

| Result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| origin-ball-open-square | 2,037 | 2,846 | 25,521 |
| bounded-open-square-enclosure | 2,994 | 4,013 | 36,868 |
| grid-polygon-enclosure | 95 | 149 | 1,245 |
| rectangle-open-in-closed | 1,605 | 2,376 | 19,648 |

Together these add 6,731 exported / 9,384 generated steps and 83,282 bytes.
The cumulative chain is 1,865,502 exported / 2,709,928 generated steps and
23,623,528 bytes. All four pass fresh and incremental independent checking and
four-step saved-result reuse. Both existing closed-square proofs also pass
fresh regression checks after sharing their implementations. All 555 definition
challenges pass; 554 proof names match the implemented registry. The full-suite
checkpoint remains 392, with later additions checked individually.
Measurements: `build/jordan/open-enclosure-costs.json`.

The next assembly can use the strict square, its closed containment, and
`padded-grid-frame` to enclose a polygon on a finite grid. For an arbitrary
original grid, finiteness must not be assumed: the existing
`walk-coordinate-grid` supplies finite real vertex coordinates, but only proves
vertex membership, not preservation of the polygon's grid edges. A useful
remaining lemma is that removing coordinates preserves adjacency whenever both
endpoints are retained. This allows restriction to the finite vertex grid
before adding the outer frame, without refining the polygon or changing its
trace. Finite separation/parity and the arbitrary-curve passage remain open.

## Restricting grids without subdividing edges

`next-coordinate-restrict` preserves ordered adjacency after restricting a
coordinate set, provided both endpoints remain. The proof specializes the
original no-intermediate-point assertion to the smaller set using subset
elimination. `grid-neighbor-restrict` handles the two endpoint orders with this
one lemma. `grid-edge-restrict` then restricts both coordinate sets, assuming
both endpoints are vertices of the smaller grid. It retains the fixed-coordinate
equality and obtains moving-coordinate adjacency from the scalar result.
No finiteness assumption, arithmetic induction or edge subdivision is needed.

| Result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| next-coordinate-restrict | 2,281 | 3,365 | 28,450 |
| grid-neighbor-restrict | 819 | 1,182 | 10,766 |
| grid-edge-restrict | 1,546 | 2,104 | 20,358 |

The three add 4,646 exported / 6,651 generated steps and 59,574 bytes.
Cumulative topology: 1,870,148 exported / 2,716,579 generated steps and
23,683,102 bytes. All pass fresh and incremental independent checking and
four-step saved-result reuse. All 558 definition challenges pass; 557 proof
names match the registry. The full-suite checkpoint remains 392, with later
additions checked individually. Measurements:
`build/jordan/grid-restriction-costs.json`.

Next show that the coordinate grid of the polygon's finite vertex image is
contained in the original grid, and lift edge restriction to the whole polygon.
`walk-coordinate-grid` already supplies finiteness, real coordinates and vertex
membership in the smaller grid. Its subset relation to the original grid still
needs proof, using original grid-edge endpoints. Then the outer-square and
padding theorems can provide a finite framed polygon with unchanged trace.
The finite separation/parity proof and arbitrary-curve passage remain open.

## Containment of the finite vertex coordinate grid

`coordinate-grid-contained` proves that the coordinate grid of a set of grid
vertices is contained coordinatewise in that grid. It eliminates the witness
from each coordinate image and uses the assumed vertex membership. This lemma
has no walk, finiteness, or simplicity hypothesis.

`grid-walk-vertices` derives all indexed vertex memberships from natural walk
length, grid edges and the final vertex. An index is either below the length,
where its outgoing edge supplies membership, or equal to the length, where the
supplied final vertex applies. The final-vertex premise deliberately covers
zero-length walks. No induction is used.

`grid-polygon-vertex-image` obtains the final vertex from the closing edge,
then passes from indexed vertices to the function image using existing graph
range evaluation and the walk's domain equation. `grid-polygon-coordinate-contained`
is the short specialization of `coordinate-grid-contained`. It establishes
the coordinatewise inclusion needed for restricting polygon edges to their
finite vertex coordinate grid.

| Result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| coordinate-grid-contained | 3,118 | 4,641 | 39,180 |
| grid-walk-vertices | 4,780 | 6,758 | 60,221 |
| grid-polygon-vertex-image | 3,406 | 5,199 | 43,213 |
| grid-polygon-coordinate-contained | 99 | 133 | 1,271 |

Together: 11,403 exported / 16,731 generated steps and
143,885 bytes. Cumulative topology: 1,881,551 exported /
2,733,310 generated steps and 23,826,987 bytes. All four pass fresh
and incremental independent checking and four-step saved-result reuse. All 562
definition challenges pass; 561 proof names match the implemented registry.
The full-suite checkpoint remains 392, with later additions individually tested.
Measurements: `build/jordan/coordinate-contained-costs.json`.

Next combine this inclusion with `walk-coordinate-grid` and
`grid-edge-restrict` to retain every walk edge and the closing edge in the
finite coordinate grid. The simple-walk and length properties stay unchanged.
Then add the strict outer-square frame and apply finite cell coverage. The
finite separation/parity theorem and passage to arbitrary curves remain open.

## A finite framed grid for every grid polygon

`grid-polygon-finite-grid` retains the same walk on the coordinate grid of its
vertex image and supplies finiteness and real-valuedness of both coordinate
sets. For a walk edge, the two index bounds give vertex membership on the new
grid; `grid-edge-restrict` transfers the edge. The closing edge uses the existing
walk endpoint-image theorem and coordinate-grid membership. Simple-walk and
length facts are retained. The walk and its polygon trace are unchanged.

`grid-polygon-framed` chooses the positive real radius from the strict square
enclosure, pads this finite vertex grid with the two bounds on each axis,
and returns the following together under that one radius witness:

* the radius is real and positive;
* the polygon trace is contained in the open square (-r,r) times (-r,r);
* both padded coordinate sets are finite subsets of the original real set and
  contain -r and r;
* the same walk is a grid polygon on the padded grid.

The frame conditions spell out the coordinate unions directly, avoiding
projections of a newly constructed pair under the binder. Their reference to
the original real set is explicitly lifted. Definition tests check each axis's
finiteness, real-valuedness and endpoint memberships, in addition to the
preserved polygon and strict enclosure. No new axioms or induction are used.
The rectangle inclusion is aligned explicitly whether a loaded theorem exposes
named rectangles or their set definitions.

| Result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| grid-polygon-finite-grid | 6,191 | 8,902 | 78,859 |
| grid-polygon-framed | 6,604 | 8,542 | 83,366 |

Together: 12,795 exported / 17,444 generated steps and
162,225 bytes. Cumulative topology: 1,894,346 exported /
2,750,754 generated steps and 23,989,212 bytes. Both pass fresh
and incremental independent checking and four-step saved-result reuse. All 564
definition challenges pass; 563 proof names match the implemented registry.
The full-suite checkpoint remains 392, with later additions checked individually.
Measurements: `build/jordan/polygon-finite-costs.json`.

Next connect this finite framed grid to the canonical finite-cell component
cover and the exterior component. Points on the outer-square boundary need
explicit handling: strict containment excludes the polygon there, but the
existing finite-cell coverage theorem takes a point strictly inside the square.
After that, the finite separation/parity argument must show exactly two
components. The arbitrary-curve passage remains open as well.

## Nested squares avoid a separate outer-boundary path proof

`closed-rectangle-open-square-enclosure` follows directly by applying
`bounded-open-square-enclosure` to `closed-rectangle-bounded`. Its 73-step
specialization needs no new coordinate inequalities.

`bounded-nested-squares` gives a single pair-valued existential witness (r,R),
with both radii positive and real, such that the original bounded set is in the
closed square of radius r and that closed square is in the open square of
radius R. The proof first chooses an inner closed-square enclosure, then an
open-square enclosure of that closed rectangle, and packages both witnesses.
This uses the standard geometry folds to keep the established real/order
interfaces intact under quantifiers.

`plane-subset-complement-cover` is the general set fact
`A subset B -> complexes subset (B union cpxComplement(A))`.
It includes points on the outer-square boundary in the exterior alternative
when A is the closed inner square and B the open outer square. Thus later
component coverage can avoid a separate boundary-path argument.

| Result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| closed-rectangle-open-square-enclosure | 73 | 89 | 937 |
| plane-subset-complement-cover | 3,979 | 5,754 | 48,772 |
| bounded-nested-squares | 2,889 | 3,827 | 36,345 |

Together: 6,941 exported / 9,670 generated steps and
86,054 bytes. Cumulative topology: 1,901,287 exported /
2,760,424 generated steps and 24,075,266 bytes. All three pass fresh
and incremental independent checking and four-step saved-result reuse. All 567
definition challenges pass; 566 proof names match the implemented registry.
The full-suite checkpoint remains 392, with later additions tested individually.
Measurements: `build/jordan/nested-frame-costs.json`.

Next use the outer radius for finite grid padding, while using the inner
rectangle for its exterior component. The plane-cover lemma splits every
complement point into the open outer square (handled by finite-cell coverage)
or the inner exterior (handled by its one component). This finite component
cover is not yet assembled. The proof that the polygon has exactly two
components and the passage to arbitrary curves also remain open.

## Chosen frames and the exterior-component alternative

`grid-polygon-frame` accepts an externally chosen closed enclosing rectangle,
with real endpoints, and produces a finite real padded coordinate grid on
which the original walk remains a polygon. The theorem does not choose a
radius. Its proof and `grid-polygon-framed` now share the frame assembly,
so the outer radius from `bounded-nested-squares` can be used directly.
The frame statement exposes its two coordinate unions, avoiding an unnecessary
unfolding of the padded grid under coordinate projections.

`component-enclosure-cover` is independent of polygon geometry. Given
`S subset complexes`, `A subset B`, and
`cpxComplement(A) subset pathComponent(p,S)`, it proves, for every `z in S`,
`z in B` or `pathComponent(z,S) = pathComponent(p,S)`.
It combines the plane cover with component self-membership and the common-point
lemma. This is the exterior alternative needed to extend finite-cell coverage
to the whole complement, including the outer boundary.

| Result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| grid-polygon-frame | 680 | 929 | 8,902 |
| component-enclosure-cover | 4,007 | 5,892 | 49,902 |

Together: 4,687 exported / 6,821 generated steps and 58,804 bytes.
Cumulative topology: 1,905,974 exported / 2,767,245 generated steps and
24,134,070 bytes. Both results pass fresh and incremental independent checking,
and four-step saved-result reuse. The refactored `grid-polygon-framed` also
passes fresh and incremental checking; its incremental cost is unchanged at
6,604 exported / 8,542 generated steps and 83,366 bytes.
All 569 definition challenges pass, and all 568 proof names agree with the
implemented registry. The full-suite checkpoint remains 392; later additions
have been checked individually. Measurements: `build/jordan/chosen-frame-costs.json`.

Next combine these lemmas with nested-square witnesses, the rectangle exterior
component, and `finite-grid-set-component-cover`. This will give a finite list
of component representatives (cell representatives plus the exterior point).
That assembly, the exactly-two-components argument, and the arbitrary-curve
passage remain unfinished.

## Finite coverage of the whole polygon complement

`framed-grid-component-cover` combines finite-cell coverage inside the outer
open rectangle with the single component containing the exterior of the inner
closed rectangle. Its hypotheses are the finite real frame, a polygon on that
grid, containment of the polygon in the inner rectangle, and containment of the
inner rectangle in the open outer rectangle. It produces an exterior point p
in the complement; every complementary point has either p's component or the
component of a point from one of the canonical grid cells. This includes points
on and beyond the outer boundary.

`grid-polygon-component-cover` removes all the frame hypotheses. Starting only
with `gridPolygonC(X,Y)`, it chooses nested squares, pads the finite vertex
coordinate grid at the outer square, and applies the framed cover. It returns
a single pair-valued witness (grid,p), proves `finite(gridCellsC(grid))` and
membership of p in the complement, and proves the same component alternative
for every point of the complement. Thus the finite component coverage milestone
is now complete. The theorem does not assert that there are exactly two
components.

The assembly is in `component-cover.inc`. It reuses the existing geometric and
finite-set theorems, with a shared rectangle-inclusion alignment helper. The
padded coordinate pair is exposed once when passing from the framing theorem
to cell coverage, rather than repeatedly normalizing projections through the
padding definition.

Fresh replay also exposed an endpoint-alias mismatch in
`advance-coordinate-walk`: its definition could retain `walkEnd(X,X)` where an
instantiated append theorem used bare `walkEnd`. The proof now aligns that
argument explicitly through the following-coordinate and append operations,
and shares the aligned definition across validity and endpoint proofs. No walk
or arithmetic definition is expanded to resolve the alias.

| Result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| framed-grid-component-cover | 6,725 | 8,921 | 85,032 |
| grid-polygon-component-cover | 6,306 | 8,437 | 80,633 |

Together: 13,031 exported / 17,358 generated steps and 165,665 bytes.
Cumulative topology: 1,919,005 exported / 2,784,603 generated steps and
24,299,735 bytes. Both new theorems pass fresh and incremental independent
checking and four-step saved-result reuse. The changed advance-walk proof also
passes a standalone fresh replay and independent check. The square-frame
regression passes both fresh and incremental checking with its unchanged
6,604 / 8,542 incremental step count.
All 571 definition challenges pass; 570 proof names match the implemented
registry. The full-suite checkpoint remains 392, with later additions checked
individually. Measurements: `build/jordan/polygon-component-cover-costs.json`.

Next is the finite polygon separation argument: show that the represented
components form exactly two classes, using the existing unused-edge adjacency
and cell-component results together with a separation/parity argument. The
passage from polygons to arbitrary simple closed curves remains unfinished.

## Crossing-parity arithmetic

The next separation invariant will count polygon crossings modulo two. Its
arithmetic interface now lives in the arithmetic library, rather than in the
geometry implementation:

```
natParity X = roundBool (naturalRecursion (0, toNat X) (b. not (p1 b)))
```

The outer rounding supplies a Boolean interface without a separate induction
for Boolean-valuedness. The successor proof commutes rounding with negation;
it specializes the existing normalized recursion equation. All input
normalization is explicit, so the following equations are unconditional:

- `natParity(0) = false`;
- `natParity(toNat X) = natParity X`;
- `roundBool(natParity X) = natParity X`;
- `natParity(natSucc X) = not(natParity X)`;
- `natParity(natSucc(natSucc X)) = natParity X`.

The implementation is `prover/arithmetic/parity.inc`, using a small local fold
scope for natural normalization, successor, recursion, and parity. It does not
prepare the integer ring or order theories. Later crossing proofs can use the
stored exact equations, without opening recursion or roundedness each time.

| Arithmetic helper | Exported | Generated | Bytes |
|---|---:|---:|---:|
| nat-parity-normalize | 58 | 81 | 762 |
| nat-parity-rounded | 74 | 94 | 922 |
| nat-parity-zero | 119 | 149 | 1,474 |
| nat-parity-step | 1,149 | 1,728 | 14,091 |
| nat-parity-two-steps | 51 | 66 | 642 |

These are incremental costs after the polygon-component-cover checkpoint:
1,451 exported / 2,118 generated steps and 17,891 bytes in total. They are
reusable arithmetic preparation, recorded separately from the unchanged
1,919,005-step topology total. Fresh finitary proofs include the necessary
natural recursion preparation (the standalone successor law exports 115,225
steps), not just parity specialization.

Each new theorem passes incremental and fresh-finitary independent checking,
plus four-step saved-result reuse. The full arithmetic regression suite passes
all 127 challenges, including definition-only construction, unchanged axiom
prefixes, statement printing, and saved-theory continuation. No universe is
required for parity. Measurements: `build/jordan/parity-costs.json`.

Next connect parity to finite crossing sets, prove that a transverse polygon
edge toggles it and an unused edge preserves it, and use the cycle's local
incidence to establish the two global regions. The arithmetic alone does not
prove polygon separation or add another completed topology challenge.

## Finite-set parity and polygon crossing indices

`setParity(A) = natParity(card(A))` is now defined in the cardinal library.
Its reusable laws prove empty-set parity, roundedness, invariance under
equipotence, and the fresh-element toggle:

```
finite(A) && x not in A -> setParity(A union {x}) = not(setParity(A))
```

The toggle specializes `finite-insert`, normalizes its natural cardinal, and
applies the stored natural-parity successor equation. Transport through parity
uses the context-based congruence interface for the internal binder-based
recursion. The implementation is `prover/sets/parity.inc`.

The grid library now defines:

- `polygonEdgeC(w,k)`: the pair of consecutive vertices at index k, with the
  last index pointing back to the start of the walk;
- `rayCrossingC(edge,p)`: a vertical edge strictly to the right of p, whose
  vertical interval contains p's height with the lower endpoint included and
  upper endpoint excluded;
- `polygonCrossingsC(w,p)`: the subset of `natSucc(p0(w))` of crossing edge
  indices, including the closing-edge index;
- `polygonParityC(w,p)`: the parity of that finite set.

Indices retain crossing multiplicity if two edge values happen to coincide.
The half-open interval gives a consistent vertex-hit convention. The ray test
is unchanged on reversal of the endpoints; its proof transports the horizontal
comparison along the vertical-edge equality and swaps the two height cases.
Finiteness of the crossing set follows from finite natural index sets and
subset closure, without assumptions about the walk. Polygon parity is rounded
by specialization of the set-parity theorem.

| Reusable cardinal helper | Exported | Generated | Bytes |
|---|---:|---:|---:|
| set-parity-empty | 57 | 98 | 697 |
| set-parity-rounded | 22 | 39 | 299 |
| set-parity-invariant | 442 | 616 | 5,421 |
| finite-parity-insert | 3,959 | 5,505 | 48,580 |

Cardinal support added: 4,480 exported / 6,258 generated steps and 54,997 bytes.

| Topology result | Exported | Generated | Bytes |
|---|---:|---:|---:|
| ray-crossing-symmetric | 667 | 1,048 | 8,780 |
| polygon-crossings-finite | 2,135 | 3,354 | 25,968 |
| polygon-parity-rounded | 10 | 26 | 131 |

Topology added: 2,812 exported / 4,428 generated steps and 34,879 bytes.
The cumulative topology total is 1,921,817 exported / 2,789,031 generated steps
and 24,334,614 bytes; arithmetic/cardinal support is kept separate.
Measurements: `build/jordan/crossings-costs.json`.

All seven new proofs pass incremental and fresh independent checking, plus
four-step saved-result reuse. Cardinal proofs use finitary axioms; the plane
statements use the existing one-universe base. All 50 cardinal definition tests
and all 574 Jordan definition tests pass, including explicit checks of the
crossing conventions. There are 573 implemented topology proofs. The topology
full-suite checkpoint remains 392, with later additions checked individually.

The broader cardinal regression checked all 50 proofs individually and in its
sequential chain, but then failed its pre-existing `natural-cardinal` performance
limit: 70,631 exported steps versus a limit of 58,000. A separate replay of the
old prefix ending at `natural-cardinal`, without invoking any new parity
challenge, reproduced exactly 70,631 / 101,485 steps and 919,913 bytes. The
unrelated limit was left unchanged; this is not a passing full-suite report.

Next establish the indexed-edge interface with the existing polygon walk and
closing edge, then prove the local crossing-set changes: a transverse polygon
edge toggles parity and an unused edge preserves it. Vertex incidence and the
global two-region argument remain unproved, as does arbitrary-curve Jordan.

### Indexed polygon edges

The crossing index now has a checked interface to the polygon walk:
`polygon-edge-step` identifies an ordinary successor edge, `polygon-edge-close`
identifies the closing edge, and `grid-polygon-indexed-edges` proves that every
index in `natSucc(length)` selects a grid edge. The closing identity is
unconditional; the ordinary identity only needs membership in the normalized
length. The combined proof splits successor membership into these two cases
and reuses the existing walk-edge and closing-edge premises.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-edge-close | 63 | 100 | 818 |
| polygon-edge-step | 1,209 | 1,913 | 14,861 |
| grid-polygon-indexed-edges | 5,400 | 7,650 | 68,404 |

Increment: 6,672 exported / 9,663 generated steps, 84,083 bytes.
Cumulative topology: 1,928,489 exported / 2,798,694 generated
steps and 24,418,697 bytes. Separate arithmetic/cardinal support is not
added to this topology total. Measurements: `build/jordan/indexed-edges-costs.json`.

Each new proof passes independent replay from bare one-universe axioms and from
the previous saved theory, and saved-result reuse takes four steps. All 577
Jordan definition checks pass, including the exact three new statements;
576 topology proof entries are registered. The full-topology-suite checkpoint
remains 392; later additions have been checked individually.

Next: local crossing-set changes and vertex cancellation, then the global
exactly-two-components argument. Jordan separation is not yet proved.

### Crossing predicate rewrite interface

`polygon-crossings-membership` identifies membership in the crossing-index set
with the conjunction of the index bound and its ray-crossing predicate.
`ray-crossing-origin-invariant` preserves that predicate when the two ray
origins have equal imaginary parts and equal strict horizontal side tests
against the edge. Neither lemma requires a polygon-validity premise. The
second is a conditional equality, intended for rewriting under cell-local
coordinate facts rather than unfolding the crossing definition again.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-origin-invariant | 2,174 | 3,567 | 27,320 |
| polygon-crossings-membership | 2,139 | 3,251 | 26,587 |

Increment: 4,313 exported / 6,818 generated steps, 53,907 bytes.
Cumulative topology: 1,932,802 exported / 2,805,512 generated
steps, 24,472,604 bytes (arithmetic/cardinal support remains separate).
Measurements: `build/jordan/crossing-interface-costs.json`.

Both certificates pass independent checking from fresh one-universe axioms and
from the previous saved theory; saved-result reuse takes four exported steps.
The 579 definition checks include exact printed statements for the two new
challenges. There are 578 registered topology proofs. This does not extend the
392-proof full-suite checkpoint; subsequent additions were verified separately.

Still needed: geometric crossing changes across edges, vertex cancellation,
and the global two-component argument, followed by arbitrary-curve separation.

### Geometric ray-crossing exclusions

`ray-crossing-horizontal-excluded` proves that equal endpoint heights prevent
a ray crossing. Each half-open height branch contradicts reverse weak order.
`ray-crossing-right-excluded` rules out crossings when the first endpoint's
real coordinate is at most the ray origin's. Both apply to arbitrary edge
records and origins, without polygon, grid, or typing premises. They reuse
the real-order interface and do not reopen the cut arithmetic.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-horizontal-excluded | 1,080 | 1,411 | 13,845 |
| ray-crossing-right-excluded | 242 | 301 | 3,057 |

Increment: 1,322 exported / 1,712 generated steps, 16,902 bytes.
Cumulative topology: 1,934,124 exported / 2,807,224 generated
steps and 24,489,506 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/crossing-exclusion-costs.json`.

Both proofs pass fresh and incremental independent checking and four-step
saved-result reuse. The definition suite contains 581 challenges, including
exact printed-statement checks of these exclusions; 580 topology proof entries
are registered. The historical full-suite checkpoint remains 392; later
additions were checked individually.

The crossing-change, vertex-cancellation, and global separation arguments
remain unfinished. These exclusions remove irrelevant edges in the forthcoming
local crossing-set comparison; they do not themselves prove a parity toggle.

### Rightward monotonicity of crossings

`ray-crossing-rightward` shows that, for equal-height origins a and b with
realPart(a) <= realPart(b), crossing from b implies crossing from a.
The height comparisons are transported once and the horizontal comparison uses
weak/strict transitivity. `polygon-crossings-rightward` lifts this result to
inclusion of crossing-index sets by their membership theorem. Neither requires
polygon validity. The set proof treats indexed edges as named terms.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-rightward | 2,072 | 3,495 | 25,968 |
| polygon-crossings-rightward | 1,392 | 2,087 | 16,950 |

Increment: 3,464 exported / 5,582 generated steps, 42,918 bytes.
Cumulative topology: 1,937,588 exported / 2,812,806 generated
steps, 24,532,424 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/crossing-rightward-costs.json`.

Both proofs pass independent checking from bare one-universe axioms and from
the saved theory, plus four-step saved-result reuse. All 583 definition tests
pass, including the exact statements; 582 topology proof entries are
registered. The full-suite checkpoint remains 392, with subsequent additions
checked individually. Fresh construction prepares real-order transitivity
before entering local fold scopes.

Next identify the removed indices for a local horizontal move, proving that a
transverse polygon edge removes exactly one index while unused edges remove
none. Vertex cancellation and global two-component separation remain unproved.

### Characterizing a lost ray crossing

`ray-crossing-lost` gives the conditional equation, for equal-height origins a,b,

    (rayCrossingC(edge,a) && !rayCrossingC(edge,b))
      = (rayCrossingC(edge,a) && realPart(p0(edge)) <= realPart(b)).

No ordering premise on a,b is necessary. In the forward direction the existing
crossing supplies the vertical and height predicates; if b were still left of
the edge, those predicates reconstruct its crossing, contradicting its absence.
The reverse direction reuses `ray-crossing-right-excluded`. The equation can be
transported into crossing-index set differences without repeating this argument.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-lost | 3,344 | 5,121 | 42,893 |

Cumulative topology: 1,940,932 exported / 2,817,927 generated
steps, 24,575,317 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/crossing-lost-costs.json`.

The proof passes independent checking from bare one-universe axioms and the
saved theory, with four-step saved-result reuse. All 584 definition tests pass,
including the exact new statement; 583 topology proof entries are registered.
The full-suite checkpoint remains 392; subsequent additions were checked
individually.

Next use grid-neighbor and polygon-edge uniqueness to identify a singleton lost
index for a transverse local move. The parity toggle, vertex cancellation, and
global two-component separation are not yet established.

### A geometric witness for each crossing

`ray-crossing-trace` proves that rayCrossingC(edge,p) places
cpxPair(realPart(p0(edge)),imagPart(p)) in the axis trace of the edge.
It needs no additional grid or typing premise. The crossing predicate supplies
verticality and one of two half-open height spans. Vertical-segment coverage
handles the ascending span; segment reversal handles the descending span.
This gives the geometric witness needed to use grid-edge intersection lemmas.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-trace | 2,019 | 2,673 | 25,892 |

Cumulative topology: 1,942,951 exported / 2,820,600 generated
steps, 24,601,209 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/crossing-trace-costs.json`.

Independent replay passes for incremental and fresh construction, and saved
reuse takes four exported steps. Fresh construction, including its segment and
arithmetic prerequisites, exports 557,245 of 990,503 generated steps; this is
not the incremental cost of the new lemma. All 585 definition checks pass,
including its exact statement; 584 topology proof entries are registered.
The full-suite checkpoint remains 392, with later additions checked separately.

The local singleton crossing change, vertex cancellation, and global separation
remain to be proved. The witness lemma connects the ray predicates to the
existing geometric intersection infrastructure; it does not yet show that
only one indexed polygon edge crosses a local move.

### Lost crossings intersect the horizontal move

`ray-crossing-lost-intersection` takes equal-height origins a,b and a crossing
from a that is absent from b. It proves that the point
cpxPair(realPart(p0(edge)),imagPart(a)) belongs to both the edge trace and the
axis trace from a to b. No grid premise or extra order premise is required.
The lost-crossing equation gives the weak upper coordinate bound; the original
crossing gives the strict lower bound. Horizontal-segment coverage and the
previous ray-trace witness finish the proof. This connects crossing changes to
the existing grid-edge intersection lemmas.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-lost-intersection | 1,834 | 2,450 | 23,202 |

Cumulative topology: 1,944,785 exported / 2,823,050 generated
steps, 24,624,411 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/crossing-intersection-costs.json`.

Fresh and saved-theory proofs pass independent replay; saved-result reuse takes
four steps. All 586 definition checks pass, including the exact common-point
statement; 585 topology proofs are registered. The full-suite checkpoint
remains 392, with later additions checked individually.

Next use trace-intersection restrictions to exclude irrelevant lost crossings,
then identify the singleton index change. The parity-toggle and two-component
separation arguments remain unfinished.

### Crossing invariance across a disjoint horizontal move

`ray-crossing-disjoint-move` proves equality of ray-crossing predicates at
equal-height origins when the edge trace is disjoint from the move trace.
A shared preservation helper assumes a crossing is lost and contradicts
disjointness using `ray-crossing-lost-intersection`. Reversing the move trace
with `axis-trace-symmetric` lets the same helper establish the reverse
implication. The final result is a conditional equality suitable for rewriting.
No grid-validity premise is needed.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-disjoint-move | 3,278 | 4,519 | 42,075 |

Cumulative topology: 1,948,063 exported / 2,827,569 generated
steps, 24,666,486 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/crossing-disjoint-costs.json`.

The fresh and saved-theory certificates pass independent replay, and saved
reuse takes four steps. All 587 definition checks pass, including the exact
invariance statement; 586 topology proof entries are registered. The full-suite
checkpoint remains 392; subsequent additions were checked individually.

Next lift these facts to indexed polygon edges and isolate the single crossed
edge. Local parity toggling, vertex cancellation, and the two-component
separation argument remain unfinished.

### Indexed traces lie in the polygon trace

`polygon-edge-trace-contained` proves that an index in natSucc(length) selects
an edge whose axis trace is a subset of polygonTraceC. It requires no polygon
validity: successor membership splits the index into an ordinary step or the
normalized closing index. The ordinary case reuses `walk-edge-in-trace`; the
closing case uses the closing summand in the polygon-trace union. This is the
interface needed to transport disjointness from the whole polygon to each edge.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-edge-trace-contained | 4,234 | 21,794 | 52,446 |

Cumulative topology: 1,952,297 exported / 2,849,363 generated
steps, 24,718,932 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/indexed-trace-costs.json`.

Fresh and saved-theory certificates pass independent replay, with four-step
saved-result reuse. All 588 definition checks pass, including the exact trace
containment statement; 587 topology proofs are registered. The full-suite
checkpoint remains 392, with later proofs checked individually.

Generation has substantially more work than export here. A direct pointwise
congruence replacement was tested and rejected by the prover: axis traces need
binder-aware propagation. The verified binder-aware implementation is retained;
the generation/export gap has not been eliminated.

Next combine indexed trace containment with disjoint-move crossing invariance,
then isolate a singleton crossing change. Parity toggling and global separation
remain unfinished.

### Polygon crossing-set and parity invariance

`polygon-crossings-disjoint-move` proves equality of crossing-index sets for
equal-height origins when the connecting axis trace is disjoint from the whole
polygon trace. It transfers disjointness to each bounded indexed edge using
`polygon-edge-trace-contained`, applies `ray-crossing-disjoint-move`, and proves
both subset directions by membership. Set extensionality concludes equality.
`polygon-parity-disjoint-move` transports that equality through setParity,
without repeating the geometry. Neither statement requires polygon validity.

The containment interface explicitly rewrites specialized expanded edges back
to the named indexed-edge terms before applying disjointness lemmas.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-crossings-disjoint-move | 3,571 | 5,097 | 45,625 |
| polygon-parity-disjoint-move | 603 | 745 | 7,881 |

Increment: 4,174 exported / 5,842 generated steps, 53,506 bytes.
Cumulative topology: 1,956,471 exported / 2,855,205 generated
steps, 24,772,438 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/polygon-invariance-costs.json`.

Both fresh and saved-theory certificates pass independent replay, and saved
reuse takes four steps each. All 590 definition checks pass, including exact
statements of both invariances; 589 topology proof entries are registered.
The full-suite checkpoint remains 392, with later additions checked individually.

This establishes horizontal disjoint-move parity preservation. It does not yet
establish the singleton toggle across an edge, vertical-move invariance, vertex
cancellation, or global two-component separation.

### The combinatorial singleton toggle

`polygon-crossings-single-loss` assumes one bounded index k crosses from a but
not b, and every other bounded index has equal crossing predicates at a,b.
It proves crossings(w,a) = crossings(w,b) union {k}. The proof splits an
arbitrary membership witness into equality with k or inequality, uses the
supplied universal equality in the latter branch, and finishes by set
extensionality. No geometry is unfolded.

`polygon-parity-single-loss` establishes that k is absent from crossings(w,b),
uses the already proved finiteness of crossing sets, and applies the cardinal
library's `finite-parity-insert`. It transports the singleton set equality to
obtain parity(w,a) = not(parity(w,b)). The shared definition builder gives both
challenges exactly the same guard.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-crossings-single-loss | 5,924 | 8,182 | 75,081 |
| polygon-parity-single-loss | 1,216 | 1,665 | 15,811 |

Increment: 7,140 exported / 9,847 generated steps, 90,892 bytes.
Cumulative topology: 1,963,611 exported / 2,865,052 generated
steps, 24,863,330 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/single-loss-costs.json`.

Both proofs pass fresh and saved-theory independent replay, and four-step
saved-result reuse. All 592 definition checks pass, including the distinguished
index, bounded universal guard, and singleton/toggle conclusions; 591 topology
proofs are registered. The full-suite checkpoint remains 392, with subsequent
additions verified individually.

The combinatorial parity toggle is now established. It is not yet the geometric
edge-crossing theorem: still show that a local move across a polygon edge
changes exactly that index and leaves all others fixed. Vertical movement,
vertex cancellation, and global separation also remain unfinished.

### Parity flip from geometric isolation

`polygon-parity-isolated-crossing` assumes equal-height origins, a bounded
index whose crossing is lost, and disjointness of the move trace from every
other bounded indexed edge trace. It proves that polygon parity flips.
The proof applies `ray-crossing-disjoint-move` under the bounded quantifier,
then invokes `polygon-parity-single-loss`; it does not redo the finite-set
parity argument.

The new definition `polygonEdgeTraceC(w,k)` names the axis trace of
polygonEdgeC(w,k). Keeping this operation named under binders avoids premature
projection expansion into graph applications and choice bodies. An explicit
defining equation connects it to the edge-level disjointness theorem.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-parity-isolated-crossing | 2,493 | 3,700 | 31,697 |

Cumulative topology: 1,966,104 exported / 2,868,752 generated
steps, 24,895,027 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/isolated-crossing-costs.json`.

Fresh and saved-theory proofs pass independent replay, with four-step
saved-result reuse. All 593 definition checks pass, including the named trace,
isolation quantifier, and parity-flip conclusion; 592 topology proofs are
registered. The full-suite checkpoint remains 392, with later proofs checked
individually.

This is conditional on geometric isolation. It remains to establish that
premise for an actual local move across a simple polygon edge, including
uniqueness of the indexed edge. Vertical moves, vertex cancellation, and the
global two-component argument remain unfinished.

### Explicit vertical crossing step

`vertical-ray-crossing-step` uses X=((l,u),c), Y=((a,b),t). Under
l <= t < u and a < c <= b it proves that the vertical edge from (c,l) to (c,u)
crosses the ray from (a,t), but not the ray from (b,t). Coordinates are built
with cpxPair. No typing premises are necessary because the coordinate and
comparison operations normalize their inputs. The half-open height convention
is preserved, including the lower endpoint and excluding the upper endpoint.

The proof uses the existing cpxPair coordinate equations and comparison
normalization, builds the positive crossing predicate, and reuses
`ray-crossing-right-excluded` for the negative one.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| vertical-ray-crossing-step | 1,056 | 1,283 | 14,269 |

Cumulative topology: 1,967,160 exported / 2,870,035 generated
steps, 24,909,296 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/vertical-crossing-costs.json`.

Fresh and saved-theory proofs pass independent replay; saved-result reuse takes
four steps. All 594 definition checks pass, including the exact coordinate and
half-open inequalities; 593 topology proofs are registered. The full-suite
checkpoint remains 392, with later additions checked individually.

This supplies the distinguished crossing change for an explicitly constructed
vertical edge. To apply the isolated-crossing parity theorem to a concrete
polygon, the local move still needs disjointness from every other indexed edge
and uniqueness of the distinguished index. Vertex cancellation and global
separation remain unfinished.

### Uniqueness of oriented indexed edges

`polygon-edge-first` identifies the first projection of polygonEdgeC(w,k) with
graphApply(p1(w),k), without premises. `polygon-edge-injective` uses this and
`vertex-simple-injective` to show that two bounded indices of a vertex-simple
walk with equal oriented edge records are equal. Its index domain is the same
ordinal successor domain as the existing vertex injectivity theorem.

The proof preserves explicit projection equations at the specialization
interface, then reuses vertex injectivity rather than repeating its ordinal
comparison argument.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-edge-first | 23 | 47 | 292 |
| polygon-edge-injective | 534 | 649 | 6,534 |

Increment: 557 exported / 696 generated steps, 6,826 bytes.
Cumulative topology: 1,967,717 exported / 2,870,731 generated
steps, 24,916,122 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/edge-injective-costs.json`.

Both proofs pass fresh and saved-theory independent replay, plus four-step
saved-result reuse. All 596 definition checks pass, including the exact
projection and injectivity statements; 595 topology proofs are registered.
The full-suite checkpoint remains 392, with later additions checked separately.

This establishes oriented uniqueness only. To obtain uniqueness of an
unoriented polygon edge, reversed endpoint records must still be excluded,
including the closing-edge case. Local geometric isolation, vertex
cancellation, and global separation remain unfinished.

### Ordinary edges cannot reverse each other

`simple-walk-no-reverse-edges` rules out reversed endpoint values for two
ordinary indices i,j in the length of a vertex-simple walk. Vertex injectivity
turns those endpoint equalities into i=natSucc(j), natSucc(i)=j. Natural-index
successor membership then gives i in j and j in i, contradicting the existing
membership-asymmetry theorem. No grid or geometric intersection proof is needed.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| simple-walk-no-reverse-edges | 4,120 | 9,392 | 52,068 |

Cumulative topology: 1,971,837 exported / 2,880,123 generated
steps, 24,968,190 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/no-reverse-costs.json`.

Fresh and saved-theory certificates pass independent replay, with four-step
saved-result reuse. All 597 definition checks pass, including the exact index
bounds and reversed endpoint formula; 596 topology proofs are registered.
The full-suite checkpoint remains 392, with later additions checked individually.

The closing-edge case is still separate: it returns to index zero rather than
the successor of the last index. Excluding reversed duplicates involving that
edge and combining the cases will yield unoriented indexed-edge uniqueness.
Local isolation and global Jordan separation remain unfinished.

### Closing-edge distinctness extracted from the geometric proof

`simple-walk-closing-distinct` assumes a vertex-simple walk, 1 in its length,
and an ordinary edge index. It excludes both direct and reversed endpoint
agreement with the closing edge. Direct agreement contradicts the ordinary
index bound. Reversed agreement forces the index to zero and the length to
natSucc(0)=1, contradicting 1 in the length.

This argument was extracted from `simple-grid-closing-edge-intersection`.
That theorem now invokes the standalone combinatorial result rather than
repeating its vertex-injectivity and successor reasoning. No grid premise is
needed for the extracted theorem.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| simple-walk-closing-distinct | 3,691 | 6,489 | 46,902 |

Cumulative continuation: 1,975,528 exported / 2,886,612 generated
steps, 25,015,092 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/closing-distinct-costs.json`.

The new theorem passes fresh and saved-theory independent replay and four-step
saved-result reuse. The refactored `simple-grid-closing-edge-intersection` also
passes a fresh independent check (697,064 exported / 1,231,073 generated steps,
including all its prerequisites); this is a regression check, not an addition
to the continuation total. All 598 definition checks pass; 597 topology proofs
are registered. The full-suite checkpoint remains 392, with later additions
checked individually.

Ordinary reversed edges and both orientations of closing-edge duplicates are
now excluded by separate lemmas. Combining them over cyclic index cases is
still needed for the full unoriented-edge uniqueness interface. Local
isolation, vertex cancellation, and global separation remain unfinished.

### Unoriented indexed-edge uniqueness

`polygon-edge-unoriented-injective` combines the ordinary and closing-edge
cases: for a vertex-simple walk of length n with 1 in n, indices i,j in
succ(n) representing the same endpoint pair in either orientation are equal.
The bound includes the closing edge. The length restriction excludes a walk
whose ordinary edge and closing edge simply traverse the same segment in
opposite directions. No grid premise is needed.

Direct endpoint agreement uses vertex injectivity. Reversed agreement splits
each index into an ordinary index or the closing index: two ordinary indices
are excluded by `simple-walk-no-reverse-edges`, mixed cases by
`simple-walk-closing-distinct`, and two closing indices are already equal.
This exposes a single uniqueness interface for the geometric isolation proof.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-edge-unoriented-injective | 7,309 | 12,660 | 94,527 |

Cumulative continuation: 1,982,837 exported / 2,899,272 generated steps,
25,109,619 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/unoriented-costs.json`.

Fresh-axiom and saved-theory certificates pass independent replay; reusing
the saved result takes four exported steps. All 599 definition checks pass,
including the exact nontriviality premise and cyclic index bounds; 598 topology
proofs are registered. The full-suite checkpoint remains 392, with later
additions checked individually.

Geometric single-edge isolation, vertical movement and vertex cancellation,
and global separation into exactly two components remain to be proved.

### Intersection control for indexed polygon edges

Two new theorems transfer the geometric grid-edge results to the cyclic index
interface. Their common premise is gridPolygonC(w,grid), two indices i,j in
natSucc(length(w)), and i != j. In particular the closing index is included.

* `polygon-indexed-intersection`: the intersection of their named edge traces
  is contained in the endpoint set of edge j.
* `polygon-indexed-interior-disjoint`: the trace of edge i is disjoint from
  the interior of edge j.

The first theorem uses indexed-edge validity and unoriented injectivity to
exclude matching endpoints, then applies `grid-edges-distinct-intersection`.
The second uses the first theorem and the existing interior-membership law:
a common point would be an endpoint and would also be excluded from the
endpoint set. Neither proof repeats the ordinary/closing index case analysis.
Explicit kernel equations preserve named traces during specialization.
The interior constructor is registered in the consumer as well as the lemma
builder, so loading a saved theorem does not depend on builder side effects.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-indexed-intersection | 4,602 | 6,694 | 58,257 |
| polygon-indexed-interior-disjoint | 2,590 | 3,943 | 32,021 |
| Total | 7,192 | 10,637 | 90,278 |

Cumulative continuation: 1,990,029 exported / 2,909,909 generated steps,
25,199,897 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/indexed-intersection-costs.json`.

Both certificates pass independent checking from fresh axioms and from the
saved theory; saved-result reuse takes four exported steps each. All 601
challenge-definition checks pass, including exact bounds and conclusions;
600 topology proofs are registered. The full-suite checkpoint remains 392,
with later additions checked individually.

The next local-isolation step is a neighborhood of an interior point avoiding
all the other indexed edges. The existing compact-point separation and
finite-family point-separation lemmas can supply this after assembling the
other-edge family. This neighborhood is not yet proved here. Vertical
movement, vertex cancellation, and global exactly-two-component separation
also remain unfinished.

### A neighborhood isolating an indexed edge interior

The definitions now name `polygonOtherEdgesC(w,k)`, the image of all cyclic
indices except k under the indexed-trace function, and `polygonOtherTraceC(w,k)`,
its union. These definitions also make sense for invalid walks and indices;
finiteness requires no polygon premise.

`polygon-edge-local-isolation` assumes a grid polygon, a cyclic index k, and
an interior point p of that edge. It proves
`pointSeparatedC(p, polygonOtherTraceC(w,k))`: there exists an open set
containing p and disjoint from every other indexed edge trace.

The proof uses the finite other-edge family, compactness of each axis trace,
and the preceding indexed interior-disjointness theorem. Compact-point
separation avoids each trace; finite-family separation then avoids the union.
It does not prove a new compactness theorem for the union or repeat any
ordinary/closing-edge case analysis. The implementation is in
`prover/jordan/edge-isolation.inc`.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-other-edges-finite | 2,177 | 3,413 | 26,505 |
| polygon-edge-trace-compact | 25 | 44 | 324 |
| polygon-edge-local-isolation | 5,326 | 7,915 | 67,610 |
| Total | 7,528 | 11,372 | 94,439 |

Cumulative continuation: 1,997,557 exported / 2,921,281 generated steps,
25,294,336 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/isolation-costs.json`.

All three certificates pass independent replay from fresh axioms and saved
theory. Saved-result reuse takes four exported steps each. All 604 definition
checks pass, including the other-edge family and the exact isolation premise;
603 topology proofs are registered. The full-suite checkpoint remains 392,
with later additions checked individually.

The next step is to choose a short horizontal crossing inside the open
isolating neighborhood and apply the existing isolated-crossing parity law.
Vertical movement and vertex cancellation, global exactly-two-component
separation, and passage from polygons to arbitrary simple closed curves
remain unfinished.

### Parity change from one other-edge-union disjointness fact

`polygon-other-trace-inclusion` proves that index j in natSucc(length(w)),
with j != k, has its edge trace contained in polygonOtherTraceC(w,k).
It introduces the selected index into the trace image and then into its union.
There is no polygon validity premise and no bound on the omitted index k.

`polygon-parity-other-trace-crossing` now accepts one geometric premise:
the horizontal move is disjoint from polygonOtherTraceC(w,k). Together with
equal endpoint heights, the bound on k, a crossing at the first endpoint and
no crossing at the second, this gives opposite polygon parities. The proof
restricts disjointness using the inclusion lemma and invokes the existing
quantified isolated-crossing theorem. It repeats no geometric case splits.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-other-trace-inclusion | 2,621 | 3,986 | 32,374 |
| polygon-parity-other-trace-crossing | 3,140 | 4,541 | 39,959 |
| Total | 5,761 | 8,527 | 72,333 |

Cumulative continuation: 2,003,318 exported / 2,929,808 generated steps,
25,366,669 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/other-crossing-costs.json`.

Both certificates pass independent replay from fresh axioms and saved theory;
saved-result reuse takes four exported steps each. Fresh replay also exposed
an order dependency in `polygon-parity-isolated-crossing`: a previously
registered indexed-edge constructor can leave projections intact. Its trace
conversion now handles either that form or the opened pair explicitly.
The original isolated-crossing challenge passes a separate fresh regression
check. All 606 definition checks pass; 605 topology proofs are registered.
The full-suite checkpoint remains 392, with later additions checked individually.

This connects the other-edge union to parity. Constructing a sufficiently
short horizontal segment inside the isolating neighborhood is still needed;
the new theorem assumes that segment and its crossing conditions. Vertical
movement, vertex cancellation, global separation, and arbitrary-curve passage
also remain unfinished.

### Positive-radius isolation and segment restriction

`point-separated-ball` converts an open avoiding neighborhood into a real,
strictly positive radius whose ball avoids the same set. It uses the existing
ball-basis definition of openness and disjointness under taking subsets.
`polygon-edge-isolating-ball` specializes this to the neighborhood supplied
by `polygon-edge-local-isolation`, retaining its exact polygon, cyclic-index,
and edge-interior premises.

`axis-trace-avoiding-ball` then restricts disjointness to an axis-aligned
segment whose endpoints lie in the ball, using `axis-trace-ball`. Neither
the point-separation lemma nor the segment lemma is specific to polygons.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| point-separated-ball | 4,261 | 5,753 | 53,928 |
| polygon-edge-isolating-ball | 56 | 82 | 728 |
| axis-trace-avoiding-ball | 181 | 237 | 2,325 |
| Total | 4,498 | 6,072 | 56,981 |

Cumulative continuation: 2,007,816 exported / 2,935,880 generated steps,
25,423,650 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/isolating-ball-costs.json`.

All three proofs pass independent replay from fresh axioms and saved theory;
saved-result reuse costs four exported steps each. All 609 definition checks
pass, including positivity and the disjointness orientation; 608 topology
proofs are registered. The full-suite checkpoint remains 392, with later
additions checked individually.

Choosing two points on opposite horizontal sides of a vertical edge inside
this ball remains to be proved. Once those endpoint inequalities and ball
memberships are available, the segment restriction supplies the disjointness
premise of `polygon-parity-other-trace-crossing`. Vertical movement, vertex
cancellation, global separation, and arbitrary-curve passage remain unfinished.

### Constructing a horizontal straddling segment

`horizontal-ball-straddle` supplies two real coordinates a,b with
 a < realPart(p) < b for any positive-radius ball about p. Both corresponding
points cpxPair(a,imagPart(p)) and cpxPair(b,imagPart(p)) belong to that ball.
The proof uses real density in the intervals (s-r,s) and (s,s+r), where
s=realPart(p), followed by the existing strict absolute-distance bounds and
ball-coordinate characterization. The two witnesses are packed in one pair.
There is no extra complex-typing premise on p.

`horizontal-avoiding-straddle` retains the real coordinates, strict side
inequalities, and ball memberships, and additionally proves that the entire
axis trace between these points avoids a set disjoint from the ball.
Equal imaginary coordinates give alignment; `axis-trace-avoiding-ball`
supplies the segment conclusion.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| horizontal-ball-straddle | 4,340 | 6,181 | 55,706 |
| horizontal-avoiding-straddle | 3,415 | 4,388 | 43,376 |
| Total | 7,755 | 10,569 | 99,082 |

Cumulative continuation: 2,015,571 exported / 2,946,449 generated steps,
25,522,732 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/straddle-costs.json`.

Both proofs pass independent replay from fresh axioms and saved theory;
saved-result reuse takes four exported steps each. All 611 definition checks
pass, including strict sidedness, shared height, and segment disjointness;
610 topology proofs are registered. The full-suite checkpoint remains 392,
with later additions checked individually.

The segment now exists. Next, specialize its center to an interior point of
a vertical polygon edge, transfer the endpoint inequalities to the crossing
predicate, and apply the other-edge-union parity theorem. The polygon-local
parity conclusion is not yet proved here. Vertical movement, vertex
cancellation, global separation, and arbitrary-curve passage remain unfinished.

### Constructed local parity change at an upward vertical polygon edge

`vertical-isolated-crossing` takes l<t<u and separation of cpxPair(c,t)
from an obstacle. It constructs real a<c<b for which the upward vertical
edge ((c,l),(c,u)) crosses the rightward ray from (a,t) but not from (b,t),
and the horizontal trace between these points avoids the obstacle. The proof
uses the avoiding-ball straddle and `vertical-ray-crossing-step`; coordinate
normalization is discharged by the complex-pair interface.

`polygon-vertical-local-parity` specializes this to an indexed polygon edge
which equals that explicit upward vertical endpoint pair. It assumes real
l,u,c,t, strict interior height, polygon validity, and the cyclic index bound.
The interior-point lemma supplies polygon isolation, then the constructed
crossing facts are transported through the indexed-edge equation and fed to
`polygon-parity-other-trace-crossing`. Its paired witness retains realness,
strict opposite sides, disjointness of the joining trace from all other
edges, and equality of one endpoint's parity with the negation of the other's.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| vertical-isolated-crossing | 4,558 | 5,824 | 58,160 |
| polygon-vertical-local-parity | 5,293 | 7,230 | 67,452 |
| Total | 9,851 | 13,054 | 125,612 |

Cumulative continuation: 2,025,422 exported / 2,959,503 generated steps,
25,648,344 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/vertical-local-costs.json`.

Both proofs pass independent replay from fresh axioms and saved theory;
saved-result reuse takes four exported steps each. All 613 definition checks
pass, including the real coordinate premises, index bound, strict interior
height, edge equation, and parity conclusion; 612 topology proofs are
registered. The full-suite checkpoint remains 392, with later additions
checked individually.

The local parity change is now proved for upward vertical edges. Membership
of the constructed endpoints in the full polygon complement remains to be
established; disjointness from the other-edge union alone is not that result.
Reversed orientation, vertical movement and vertex cancellation, global
separation, and arbitrary-curve passage also remain unfinished.

## Cyclic trace coverage

`polygon-indexed-containment` proves that containment of every cyclic edge in
one set implies containment of the full polygon trace. It handles the closing
edge explicitly, and obtains the initial vertex from that edge before applying
the reusable walk-containment theorem.

`polygon-trace-split-cover` specializes this to the union of one selected edge
and `polygonOtherTraceC`. The selected index need not be in range: every actual
edge either has that index or belongs to the other-edge union.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| polygon-indexed-containment | 5,212 | 7,709 | 66,175 |
| polygon-trace-split-cover | 4,485 | 6,590 | 55,742 |
| Total | 9,697 | 14,299 | 121,917 |

Cumulative continuation: 2,035,119 exported / 2,973,802 generated steps,
25,770,261 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/edge-coverage-costs.json`.

Both proofs pass independent replay from fresh axioms and saved theory;
saved-result reuse takes four exported steps each. All 615 definition checks
pass, with exact statements checked for the new challenges; 614 topology proofs
are registered. The full-suite checkpoint remains 392; subsequent additions
were checked individually.

The next local step is to exclude the selected vertical edge at the strict
side points, and combine this with other-edge avoidance and trace coverage to
prove polygon-complement membership. Global parity invariance, exactly two
components, and passage to arbitrary Jordan curves remain unproved.

## Opposite parity inside the polygon complement

`axis-trace-vertical-coordinate` proves that a point of an axis trace whose
endpoints have equal real coordinates has that same real coordinate. It needs
neither a grid assumption nor endpoint typing, and uses the existing vertical
segment coordinate theorem rather than reopening the parameterization.

`polygon-vertical-complement-parity` strengthens the local vertical-edge
construction: the two real side coordinates straddle the edge, the resulting
complex points both belong to `cpxComplement(polygonTraceC(w))`, and their
crossing parities are opposite. Its premises are those of
`polygon-vertical-local-parity`, including the valid grid polygon, bounded edge
index, real coordinates, strict interior height, and upward vertical edge
identity.

For each endpoint, strict horizontal displacement contradicts the selected
edge's fixed real coordinate. The horizontal connecting trace avoids the
other-edge union, so its endpoints do too. The cyclic trace-coverage theorem
then excludes the full polygon trace. Complex-pair validity supplies the
ambient-plane membership required by the complement definition.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| axis-trace-vertical-coordinate | 1,225 | 1,656 | 15,413 |
| polygon-vertical-complement-parity | 11,127 | 15,490 | 142,832 |
| Total | 12,352 | 17,146 | 158,245 |

Cumulative continuation: 2,047,471 exported / 2,990,948 generated steps,
25,928,506 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/complement-witness-costs.json`.

Both certificates pass independent checking from fresh axioms and saved theory.
Saved-result reuse takes four exported steps each. All 617 definition checks
pass, including exact printed statements; 616 topology proofs are registered.
The full-suite checkpoint remains 392, with subsequent additions verified
individually.

This proves existence of opposite-parity complement points beside an upward
vertical edge. It does not yet show they lie in different connected components:
that requires parity invariance along paths, including vertical movement and
vertex cancellation. Reversed edge orientation, global two-component
separation, and passage to arbitrary Jordan curves remain unfinished.

## Endpoint-height indicators

`ray-crossing-height-form` exposes the half-open convention as an XOR:

```
rayCrossingC((p,q),z) =
  (realPart(p) = realPart(q)) && (realPart(z) < realPart(p)) &&
  ((imagPart(p) <= imagPart(z)) xor (imagPart(q) <= imagPart(z))).
```

The equation is unconditional and preserves both edge orientations, including
the degenerate equal-height case. Its proof expands only strict comparison,
then uses a two-atom Boolean identity. This exposes the endpoint indicators
needed for cyclic vertex cancellation without changing the crossing definition.

`ray-crossing-height-invariant` states that equal horizontal origin coordinates
and unchanged endpoint-height indicators imply equal crossing predicates.
It uses the previous equation by congruence. Retaining the named crossing and
XOR constructors during specialization saves 449 exported steps relative to
unfolding them in this proof.

`polygon-crossings-invariant` lifts equality of the crossing predicates at every
bounded cyclic index to equality of the crossing sets. It needs no polygon
simplicity or geometry premise; future geometric movement lemmas can supply
only the pointwise premise and reuse the set-extensionality work.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| ray-crossing-height-form | 781 | 1,083 | 10,458 |
| ray-crossing-height-invariant | 1,913 | 3,276 | 23,913 |
| polygon-crossings-invariant | 2,433 | 3,362 | 30,333 |
| Total | 5,127 | 7,721 | 64,704 |

Cumulative continuation: 2,052,598 exported / 2,998,669 generated steps,
25,993,210 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/height-indicator-costs.json`.

All three proofs pass independent checking from fresh axioms and saved theory;
saved-result reuse takes four exported steps each. All 620 definition checks
pass, including exact new statements; 619 topology proofs are registered.
The full-suite checkpoint remains 392; later additions were checked individually.

These are algebraic interfaces, not yet a proof of vertical path invariance.
One still has to establish indicator stability in vertex-free height gaps and
parity cancellation when vertex heights are passed. In the latter case the
crossing sets can change, so equality of sets alone cannot handle it.
Global component separation and arbitrary-curve passage remain unfinished.

## Vertical movement through a vertex-free height gap

`real-threshold-gap` proves that, for a <= b and t outside (a,b], the two
indicators t <= a and t <= b are equal. The forward implication is order
transitivity; the reverse is a Boolean consequence of exclusion from the
half-open gap. The statement uses totalized comparisons and needs no typing
premise.

`ray-crossing-vertical-gap` applies this at both endpoint heights and invokes
the endpoint-indicator theorem. `polygon-crossings-vertical-gap` quantifies
that argument over all cyclic edge indices and reuses crossing-set
extensionality. `polygon-parity-vertical-gap` follows by congruence. All four
preserve the exact half-open convention: the forbidden region is
(old height, new height], rather than the closed interval or its open interior.
No grid-polygon assumption is needed for these implications.

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| real-threshold-gap | 1,599 | 2,499 | 20,150 |
| ray-crossing-vertical-gap | 364 | 498 | 4,740 |
| polygon-crossings-vertical-gap | 2,243 | 3,245 | 28,524 |
| polygon-parity-vertical-gap | 480 | 600 | 6,219 |
| Total | 4,686 | 6,842 | 59,633 |

Cumulative continuation: 2,057,284 exported / 3,005,511 generated steps,
26,052,843 bytes, excluding separate arithmetic/cardinal support.
Measurements: `build/jordan/vertical-gap-costs.json`.

The quantified proof exposed two shared infrastructure problems. Context
normalization now preserves the requested left endpoint when an imported
unary application is an older alias. Binder evaluation propagates through
p0/p1 while retaining folds in their operands, instead of expanding the
whole operand through the lower-level context normalizer. Focused regressions
cover the unary alias and both projections. No kernel or axiom change is used.

All four proofs pass independent checking from fresh axioms and saved theory;
saved-result reuse takes four exported steps each. All 624 definition checks
pass, including exact statements; 623 topology proofs are registered.
Context (156), first-order (180), indexed-union context (10), and quantifier
(397) checks pass. The previous complement-witness proof also passes fresh
independent replay: 1,247,340 exported / 2,146,608 generated steps, including
its prerequisites (the previous recorded fresh run was 1,229,783 / 2,142,307).
This infrastructure change is a correctness fix, not a claim of reduced cost
for that previous proof. The full-suite checkpoint remains 392; subsequent
additions were verified individually.

Vertical movement without endpoint-height transitions is now covered.
Crossing vertex heights still requires cancellation: the crossing sets may
change while their parity stays fixed. Global path invariance, component
separation, and passage to arbitrary Jordan curves remain unfinished.

## Parity addition and disjoint union

The next cancellation prerequisite is shared library algebra, outside the
topology module:

* Arithmetic `nat-parity-add` proves
  `natParity(intAdd(toNat X,toNat Y)) = xor(natParity X,natParity Y)`.
  Induction follows natural successor: successor toggles parity and XOR
  transports a toggle in either input. Normalization makes the final equation
  unconditional.
* Cardinal `finite-parity-disjoint-union` proves
  `finite X && finite Y && disjoint(X,Y)` implies
  `setParity(union2(X,Y)) = xor(setParity X,setParity Y)`.
  This transports the existing disjoint-union cardinality equation through
  natural parity; it does not repeat cardinal enumeration or finite induction.

| Shared support | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| nat-parity-add | 5,472 | 8,339 | 70,390 |
| finite-parity-disjoint-union | 1,078 | 1,369 | 13,779 |
| Total | 6,550 | 9,708 | 84,169 |

Measured after the vertical-gap theory. These are shared arithmetic/cardinal
support costs and are **not added** to the separate topology continuation
series. See `build/jordan/parity-union-costs.json`. Both proofs also pass
independent replay from bare finitary axioms, and saved-result reuse takes four
steps. The previous fresh vertical-gap topology proof still passes replay.

All 128 arithmetic definition/proof tests pass, including saved continuation;
all 51 cardinal definition tests pass. The cardinal proof suite independently
checked all individual and sequential certificates, then failed its existing
`natural-cardinal < 58,000` size bound at 71,435 exported steps. A comparison
binary without the recent projection-evaluation change also fails that bound,
at 70,631 steps. The threshold is unchanged; the broader cost regression is
not explained by that projection fix, and the whole cardinal suite must not be
reported as passing. This does not invalidate the independently checked new
parity certificates.

The new union law supplies parity composition for later cancellation of
incident-edge changes. Vertex cancellation itself, global path invariance,
component separation, and arbitrary-curve passage remain unproved.

## Symmetric difference and parity cancellation

The on-demand definition `symmetricDifference(X,Y)` (printed `X △ Y`) is
`union2(select(X,b. not(in(b,Y))), select(Y,b. not(in(b,X))))`.
It belongs to the shared auxiliary definitions and introduces no axiom.

Three new cardinal-library interfaces are proved:

* `symmetric-difference-membership`: membership in `X △ Y` is XOR of
  membership in X and Y, with no finiteness premise.
* `finite-parity-symmetric-difference`: for finite X,Y, their symmetric
  difference is finite and its parity is `xor(setParity(X),setParity(Y))`.
* `finite-parity-equality`: for finite X,Y, the proposition that their
  parities are equal is equal to `not(setParity(X △ Y))`.

The parity proof uses the disjoint decompositions
`X union Y = X union (Y minus X) = Y union (X minus Y)`.
The two differences are disjoint finite subsets. Solving the decomposition
parity equations and cancelling the repeated union parity proves the result;
no new induction or cardinal enumeration is performed. The final equality
criterion uses roundedness of set parity and the general Boolean equality
interface, rather than treating arbitrary Boolean values as propositions.

| Shared support | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| symmetric-difference-membership | 2,901 | 4,382 | 35,225 |
| finite-parity-symmetric-difference | 7,951 | 12,516 | 102,823 |
| finite-parity-equality | 1,176 | 1,918 | 14,482 |
| Total | 12,028 | 18,816 | 152,530 |

These measurements extend the saved parity-union theory. With that previous
phase, the new cancellation support totals 18,578 exported / 28,524 generated
steps and 236,699 bytes. It is tracked separately from topology continuation
costs in `build/jordan/symmetric-parity-costs.json`.

All three proofs pass independent replay both from bare finitary axioms and
saved theory; saved-result reuse takes four steps. All 54 cardinal definition
checks pass, including exact printed statements and definition-only/reuse
checks. The previously recorded cardinal-suite size-limit failure remains
unresolved; no passing claim is made for that whole suite.

To obtain geometric vertex cancellation, the changed crossing indices must
still be shown to have even parity. The new equality criterion then transfers
that to the two crossing sets. Global path invariance, component separation,
and arbitrary-curve passage remain unfinished.


### Two changed crossing indices

The shared cardinal library now proves `setParity(singleton X) = true`
and `X != Y -> setParity(upair(X,Y)) = false`. They use finite insertion
parity, rather than reevaluating cardinalities.

For a walk `X`, pack `Y = ((i,j),(a,b))`. The new polygon challenges assume
that `i,j` are distinct bounded edge indices and, for every bounded index
`k`, crossing at `a` differs from crossing at `b` exactly when
`k` belongs to `upair(i,j)`. `polygon-crossings-two-changes` identifies the
symmetric difference of the crossing sets with this pair.
`polygon-parity-two-changes` applies the shared finite-parity equality
criterion to conclude equal polygon parity.

| Incremental theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| set-parity-singleton | 2,924 | 4,566 | 35,893 |
| set-parity-distinct-pair | 3,006 | 4,609 | 36,902 |
| polygon-crossings-two-changes | 5,268 | 7,196 | 67,660 |
| polygon-parity-two-changes | 892 | 1,181 | 11,104 |

The first two extend the saved symmetric-parity library: 5,930 exported /
9,175 generated steps, 72,795 bytes. The polygon continuation costs 6,160
exported / 8,377 generated steps, 78,764 bytes. These are incremental costs,
not costs of rebuilding the prerequisite library. Reports are saved under
`build/jordan/{pair-parity,two-changes}-costs.json`.

All four proofs pass independent checking from fresh axioms and saved theory;
saved-result reuse exports four steps. Definition tests pass for all 56
cardinal challenges and 626 topology challenges. The full topology proof
suite was not rerun at this milestone.

This establishes conditional two-index cancellation, not the geometric
vertex-crossing premise. Proving that premise, global path invariance,
component separation, and passage to arbitrary simple closed curves remain.


### Endpoint changes during a vertical move

`real-threshold-change` proves, under `a <= b`,
`xor(t <= a, t <= b) = (a < t && t <= b)`.
`ray-crossing-vertical-change` then expresses the XOR of an edge's
crossings at vertically aligned origins of increasing height as
`verticalEdge && raySide && xor(endpoint0InGap, endpoint1InGap)`.
The gap is precisely `(oldHeight,newHeight]`; endpoint equalities are included
with the same convention as the original crossing definition. No polygon
simplicity or nondegenerate-edge premise is needed for this edge identity.

The proof uses order transitivity, the existing crossing height form, and
Boolean identities. Factoring the common edge conditions before rearranging
endpoint XORs reduced the combined certificate from 11,765 to 8,553 exported
steps (16,629 to 14,261 generated). These combined measurements include the
threshold helper; individually saved theorem boundaries give the following
incremental costs from the previous two-change state:

| Theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| real-threshold-change | 1,868 | 3,429 | 24,040 |
| ray-crossing-vertical-change | 7,563 | 11,781 | 101,439 |
| Total | 9,431 | 15,210 | 125,479 |

Both pass independent replay from fresh axioms and from saved theory, as well
as four-step saved-result reuse. All 628 definition challenges pass the
scope, exact-statement, definition-only, reuse, stream and universe checks.
The full topology proof suite has not been rerun at this milestone.

For global vertical cancellation, a corner must not be treated as necessarily
toggling two incident edges: a horizontal run can connect the two changing
vertical edges. The endpoint formula exposes the terms to cancel, but the
geometric connection between endpoint side tests along horizontal runs and
a move disjoint from the polygon still needs proof. Global parity invariance,
exactly two components, and the passage to arbitrary curves remain open.


### Horizontal edges during vertical motion

`horizontal-edge-vertical-intersection` constructs the common point
`cpxPair(realPart(a),imagPart(u))` for an edge `(u,v)` and move `(a,b)`.
Its premises are horizontal/vertical alignment,
`realPart(u) <= realPart(a) < realPart(v)`, and
`imagPart(a) < imagPart(u) <= imagPart(b)`. Both trace-membership conclusions
follow from the existing segment-cover theorems; the proof does not add any
geometric assumption.

`horizontal-edge-gap-sides` proves that a horizontal edge disjoint from a
vertical move, with its height in the move's half-open gap, has equal side
tests `realPart(a) < realPart(u)` and `realPart(a) < realPart(v)`.
A failed implication gives the explicit intersection above, contradicting
disjointness. The same argument with reversed endpoints gives the other
direction; trace symmetry transports disjointness. This handles horizontal
runs in the forthcoming endpoint cancellation without assuming that a single
corner necessarily changes two vertical-edge crossings.

| Incremental theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| horizontal-edge-vertical-intersection | 2,438 | 3,189 | 30,997 |
| horizontal-edge-gap-sides | 4,110 | 5,535 | 52,945 |
| Total | 6,548 | 8,724 | 83,942 |

Costs extend the saved vertical-change theory. Both theorems pass independent
checking from fresh axioms and saved theory, and four-step saved-result reuse.
All 630 topology definition challenges pass. The full topology proof suite
has not been rerun. The measurements are recorded in
`build/jordan/horizontal-gap-costs.json`.

Next, combine the endpoint gap and side tests into one endpoint contribution.
For vertical edges, crossing change is the XOR of these contributions; for
horizontal edges disjoint from the move, the contributions agree. Their XOR
should then telescope around the cyclic walk. The finite cyclic parity lemma
and this assembly remain to be proved, followed by the global component and
arbitrary-curve arguments.


### A uniform edge endpoint law

The named definition `rayEndpointChangeC(v,(a,b))` is
`realPart(a) < realPart(v) && (imagPart(a) < imagPart(v) && imagPart(v) <= imagPart(b))`.
It records the side test and half-open height-gap test at a vertex. It is a
binary, nonbinding definition in `definitions/grid.c`, available independently
of the proofs.

`horizontal-edge-endpoint-change` proves equality of these contributions
at the endpoints of a horizontal edge disjoint from a vertical move. The
height-gap premise is no longer needed: each contribution already contains
it. The proof reuses `horizontal-edge-gap-sides` in each implication direction.

`ray-crossing-endpoint-change` combines the vertical and horizontal cases.
For an axis-aligned edge disjoint from an upward vertical move,
`xor(cross(edge,a),cross(edge,b)) = xor(endpoint(v0,(a,b)),endpoint(v1,(a,b)))`.
The vertical case factors the common side test. The horizontal case uses
equal contributions and excluded crossings. This theorem requires neither
polygon simplicity nor a separate nondegeneracy premise.

| Incremental theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| horizontal-edge-endpoint-change | 2,651 | 3,772 | 33,820 |
| ray-crossing-endpoint-change | 4,898 | 7,284 | 63,173 |
| Total | 7,549 | 11,056 | 96,993 |

The costs extend the saved horizontal-gap theory. Exporting the final result
without the intermediate saved-theorem boundary uses 6,469 exported / 9,491
generated steps. Both individual theorems pass independent replay from fresh
axioms and saved theory, plus four-step saved-result reuse. All 632 topology
definition challenges pass; the full topology proof suite was not rerun.
Reports are in `build/jordan/endpoint-law-costs.json`.

The next algebraic prerequisite is finite-sequence parity telescoping:
the parity of indices at which adjacent Boolean values differ equals the
XOR of the first and last values. A closed sequence therefore gives even
parity. Applying this to the named endpoint contributions will establish
vertical polygon-parity invariance; that assembly and the remaining global
Jordan arguments are still unproved.


### Finite-sequence parity support

`finite-parity-conditional-insert` proves, for finite `A` and `x` outside `A`,
`setParity(ite(C,union2(A,singleton(x)),A)) = xor(setParity(A),roundBool(C))`.
The variables are packed as `X=(A,x), Y=C`. It transports the existing
insertion parity law through the binder-aware `ite` interface, then applies
a two-atom Boolean equation. No case split or new axiom is used.

The named `sequenceChanges(n,F)` selects the indices below `toNat(n)` at
which `roundBool(graphApply(F,k))` and
`roundBool(graphApply(F,natSucc(k)))` differ.
`sequence-changes-membership` exposes precisely that bounded predicate.
No function-typing or Boolean-valuedness premise is required; graph application
is total and its values are rounded explicitly.

| Shared support | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| finite-parity-conditional-insert | 2,175 | 3,394 | 27,515 |
| sequence-changes-membership | 2,100 | 3,512 | 25,927 |
| Total | 4,275 | 6,906 | 53,442 |

These incremental costs extend the saved endpoint-law theory and are tracked
as reusable cardinal support, not geometric proof cost. Both pass independent
replay from fresh finitary axioms and saved theory, plus four-step saved-result
reuse. All 58 cardinal definition checks pass. The earlier full cardinal-suite
performance-limit failure has not been addressed here.

The sequence parity induction, its cyclic specialization, and its application
to polygon endpoint contributions remain to be proved. The new conditional
insertion law supplies the parity step once the selected-prefix decomposition
is established. No sequence-telescoping or Jordan theorem is claimed yet.


### Selected-prefix successor decomposition

The generic set-algebra API now has `set_select_insert(A,P,x)`:
`select(A union {x},P) = ite(let(x,P),select(A,P) union {x},select(A,P))`.
It derives the equation from indexed-union insertion and conditional
singletons, keeping the predicate body shared. No freshness premise is needed
for this set equation. The direct graph-function/binder suite passes all 146
checks, including the new equation.

`sequence-changes-step` specializes that equation to the selected index prefix.
Under `natural(n)`, the changes below `succ(n)` are the old changes, with `n`
adjoined exactly when the rounded graph values at `n` and `natSucc(n)` differ.
The proof normalizes the two prefix bounds using existing natural-successor
and `toNat` identity laws, then uses the generic set equation.

The incremental proof exports **7,723 steps** from **11,206 generated steps**,
occupying **97,138 bytes**, extending the saved sequence-membership theory.
This includes preparation of the generic selection-insertion support; it is
not a per-index cost. Fresh-finitary, saved-theory, and four-step saved-result
reuse certificates all pass independent checking. All 59 cardinal definition
checks pass. The full cardinal proof suite was not rerun; its earlier size
limit issue remains separate. Measurements are in
`build/jordan/sequence-step-costs.json`.

The selected-prefix step and conditional parity insertion law are now both
available. The full parity induction still needs its base, finite-prefix and
fresh-index facts, and the XOR cancellation with the induction hypothesis.
The cyclic application and global Jordan result remain unproved.


### Empty and finite change-index prefixes

`sequence-changes-zero` proves `sequenceChanges(0,F) = 0`. Its general
set-algebra support is `set_select_empty(P)`, derived by unfolding selection
once and applying the existing empty indexed-union law.

`sequence-changes-bounds` proves, under `natural(n)`, that
`sequenceChanges(n,F)` is finite and does not contain `n`. It uses the selected
set's inclusion in `toNat(n)`, the existing natural-cardinality theorem and
finite-subset theorem, and membership irreflexivity for the fresh-index fact.
Cardinality is kept folded during object substitution; the proof does not
reopen cardinal enumeration or choice.

| Incremental theorem | Exported steps | Generated steps | Certificate bytes |
|---|---:|---:|---:|
| sequence-changes-zero | 55 | 88 | 707 |
| sequence-changes-bounds | 3,119 | 4,548 | 38,312 |
| Total | 3,174 | 4,636 | 39,019 |

The measurements extend the saved sequence-step state. Both results pass
independent replay from fresh finitary axioms and saved theory, and four-step
saved-result reuse. All 148 graph-function/binder checks and all 61 cardinal
definition checks pass. This is not a full cardinal-proof-suite rerun.
Reports are in `build/jordan/sequence-bounds-costs.json`.

The induction prerequisites are now proved: empty prefix, selected-prefix
successor decomposition, finite/fresh-index conditions, and conditional
insertion parity. Closing natural induction with endpoint XOR cancellation
is the next step; no sequence-telescoping or global Jordan theorem is claimed.


## Resumed proof development: finite-sequence cancellation (2026-11-13)

First mathematical trial of `tools/proof-dev.py`: implemented
`sequence-changes-parity` by natural induction and `sequence-changes-closed`
as its equal-rounded-endpoint corollary. No new axioms or kernel rules.

Final evidence: `build/proof-dev/sequence-parity-checked/report.json`.
The initial state is `build/jordan/sequence-bounds/sequence-changes-bounds-theory.umd`;
the report records its hash and all exact commands. Both challenges passed
fresh-finitary, continuation and saved-result-reuse checks.

| Challenge | Continuation exported | Generated | Certificate bytes |
|---|---:|---:|---:|
| sequence-changes-parity | 6,782 | 10,049 | 88,478 |
| sequence-changes-closed, after telescoping | 447 | 547 | 5,583 |

Fresh totals, including the entire missing library, were respectively
365,195 / 529,623 / 3,623,868 and 365,564 / 529,540 / 3,627,486
(exported / generated / bytes). Saved-result reuse was 4 exported steps,
6 generated steps and 40 bytes each. These are targeted checks, not a full
library suite run.

The diagnostics exposed named-versus-expanded application and rounding
mismatches without dumping a developed theory. Profiling motivated keeping
`graphApply` folded throughout the induction: 8,156 -> 6,782 exported steps
on the same input state. In the corollary, preserving the named natural-number
predicate and using binder-aware object substitution reduced continuation
cost from 1,333 -> 447 steps. The debug and optimized telescoping builds had
identical certificate counts. Cardinal definition checks (63 challenges) and
`make check-proof-dev` passed.

Polygon cyclic indexing and vertical-motion parity invariance remain open.


## Vertical-motion parity invariance (2026-11-13)

Completed `polygon-parity-vertical-move`: for a grid polygon `w` and points
`a,b` with equal real coordinates, disjointness of the closed segment
`axisTraceC(a,b)` from the polygon implies equal crossing parity at `a,b`.
Both directions and the zero-length motion are included. Passing vertex heights
is allowed; the proof keeps the half-open height convention `(old,new]`.

The index correspondence uses the existing separate closing edge. A named
`polygonEndpointValuesC(w,(a,b))` graph records each vertex's contribution on
`natSucc(length(w))`. The symmetric difference of crossing-index sets equals
`cycleChanges(length(w),values)`. Thus no bijection or duplicate-endpoint graph
is required. Prefix telescoping plus conditional insertion makes cyclic parity
zero; finite symmetric-difference parity gives the result. Horizontal runs are
handled by the previously checked endpoint-change equation.

All new challenges passed checked continuation, fresh-axiom reconstruction,
and saved-result reuse. Cardinal helpers use fresh finitary axioms; geometric
challenges use fresh one-universe axioms. Reports:

- `build/proof-dev/cycle-checked-folded/report.json`
- `build/proof-dev/vertical-motion-checked/report.json`
- `build/proof-dev/vertical-motion-combined/report.json`

| Sequential milestone | Exported | Generated | Bytes |
|---|---:|---:|---:|
| cycle-changes-membership | 3,524 | 5,840 | 43,721 |
| cycle-changes-parity | 1,321 | 2,098 | 16,338 |
| ray-endpoint-change-rounded | 764 | 1,264 | 9,145 |
| polygon-endpoint-value | 547 | 667 | 7,035 |
| polygon-endpoint-step | 3,959 | 6,385 | 49,415 |
| polygon-endpoint-close | 4,199 | 7,448 | 53,075 |
| polygon-crossings-cycle | 10,518 | 16,177 | 136,043 |
| polygon-parity-upward-move | 1,055 | 1,366 | 13,224 |
| polygon-parity-vertical-move | 1,354 | 1,782 | 18,049 |

The separately checked certificates total **27,241 exported /
43,027 generated steps, 346,045 bytes**. A single final
certificate from the original `sequence-changes-closed` state needs only
**20,954 / 33,801 steps, 271,019 bytes**; it need not
export every standalone helper statement. The complete fresh certificate,
including underlying arithmetic and topology preparation, is
**1,035,108 / 1,805,411 steps, 10,445,975 bytes**.
These are different input states, not additive costs. Reuse is 4 / 6 steps,
40 bytes for each theorem.

Tool observations and changes:

- Bounded term diagnostics identified unnecessary edge/trace unfoldings.
- Fresh verification caught an old `grid-polygon-indexed-edges` conversion
  hidden by the saved state; it now preserves an already named edge.
- Active profile scopes now accompany mismatch diagnostics. Output keeps at
  most 16 frames, escapes names and does not mutate proof or profiling state.
- Fresh reconstruction used 1,204 profiling rows, exceeding the former 1,024
  limit. Capacity is now 4,096, with an explicit exhaustion diagnostic.
- The runner saves its current command before execution, exposing a running
  report during compilation. Profiling helped retain the named natural-number
  premise in cyclic parity (1,449 -> 1,321 continuation steps).
- Optimized topology compilation took about 32 seconds in the final run;
  combined continuation generation about 0.75 CPU seconds. Splitting the large
  translation unit remains a useful workflow improvement, separate from proof
  correctness. Timings are single-run observations.

`make check-proof-dev`, 65 cardinal definition checks and 639 Jordan definition
checks passed. The latter also assert the exact new motion statement and graph
binder shape. The full cardinal/topology proof suites were not rerun. No kernel
or axiom changes; `Mathematics.md` was left untouched.

Next: aligned-segment and rectilinear-path parity invariance, then the two
component bounds. Grid-polygon JCT and general JCT are still unproved.


## Path parity and a second workflow trial (2026-11-13)

The segment-to-path branch is complete. Starting from
`build/proof-dev/vertical-motion-checked/polygon-parity-vertical-move-theory.umd`,
`build/proof-dev/path-parity-verified2/report.json` records independent fresh,
continuation, and saved-result reuse checks for all five statements.

| Sequential continuation | Exported | Generated | Certificate bytes |
|---|---:|---:|---:|
| `polygon-parity-aligned-move` | 735 | 971 | 9,822 |
| `polygon-parity-walk` | 6,477 | 8,994 | 82,207 |
| `polygon-parity-rectilinear-joined` | 1,985 | 2,673 | 24,707 |
| `polygon-parity-path-joined` | 208 | 273 | 2,667 |
| `polygon-parity-component` | 1,459 | 2,471 | 17,732 |
| Total | 10,864 | 15,382 | 137,135 |

These are incremental costs including missing helper preparation, not exclusive
mathematical application costs. A single final component certificate from the
same starting checkpoint uses **9,384 exported / 12,791 generated steps and
119,824 bytes**, independently checked in `path-parity-combined/report.json`
under the same build/proof-dev directory. Fresh final construction including
all foundational prerequisites uses **1,443,675 / 2,541,840 steps and
14,594,797 bytes**. Every saved-result reuse uses 4 / 6 steps and 40 bytes.
The fresh total includes the previously developed rectilinearization theory;
it must not be attributed to the new component wrapper.

Single-run timings: the optimized topology rebuild took 30.75 seconds wall
(30.54 CPU); combined continuation generation took 0.42 seconds (0.40 CPU),
and independent checking 0.04 seconds (0.02 CPU). Compilation remains the
workflow bottleneck. Extracting stable internal interfaces to allow separate
compilation is a future improvement; this milestone does not attempt that
broader refactor.

The walk's nonoverlapping generated-call phases are: prerequisites 21,
complement setup 454, label domain 3,630, edge transfer 2,227, finite-sequence
closure and endpoints 2,645, plus 17 enclosing/export calls. Domain and closure
work include evaluation of a finite label graph and first-use context/rounding
recipes. Geometry is only one phase. The general finite-sequence theorem avoids
a duplicate induction.

Practical workflow findings:

- Active-scope diagnostics localized a projection alias, an incorrectly opened
  folded complement, and an attempted pair reconstruction. Each was repaired
  with an explicit proved conversion or the correct theorem instantiation.
- Fresh checking caught an older horizontal proof opening `polygonEdgeC` even
  when its prerequisite already used that named node. Continuation alone hid
  it. `crossings.inc` now handles named and expanded prerequisite statements.
- A C compound-literal lifetime error in a new definition was caught by a
  compiler warning and the definition builder. The proof-writing guide now
  documents the safe expression-macro scope convention.
- The runner now stores parsed profile rows in JSON and checks that exclusive
  costs account for all generated calls. Inclusive scopes overlap and are
  explicitly not export-size estimates. Parser and end-to-end tests cover it.
- `Interfaces.md` maps reusable finite-chain and geometry interfaces, including
  domains, zero-length walks, the endpoint-pair caveat, and remaining obligations.

`make check-proof-dev check-jordan-definitions` passed (644 definition
challenges); the full topology and cardinal suites were not rerun. The known
older cardinal performance threshold remains a separate issue. Neither
polygon JCT nor general JCT is claimed proved.


## Incremental compilation and Jordan modules (2026-11-14)

The five active modules (`finite-chains`, `crossings`, `vertical-crossings`,
`cyclic-parity`, `path-parity`) are now separately compiled `.c` files. Each keeps
its theorem implementations private and exports a derivation lookup. The shared
private interface is `prover/topology/internal.h`; elementary proof helpers live
in `support.c`. Remaining aggregate helpers have namespaced declarations so the
new modules can reuse them without including their implementations. Mathematics,
recipe keys, theorem names, and the kernel are unchanged.

`tools/build-flags.mk` tracks compiler, preprocessor and compilation flags in
content-checked stamps. The proof runner no longer forces a compilation each
time. `PROOF_DEBUG=topology` changes just that proof family's flags; the kernel
and general proving libraries stay optimized. Switching back is tracked as well.
The isolated Make regression exercises no-op builds, relinking, source/header
edits, compiler/flag switches, custom debug flags, invalid families, and the
command-line CFLAGS precedence that would otherwise suppress debug mode.

Measured wall times in `build/proof-dev/modular-build-timings/report.json`:

| Build | Seconds | Objects rebuilt |
|---|---:|---:|
| Unchanged debug | 0.084 | 0 |
| Debug edit to path parity | 0.210 | 1 |
| Restore optimized topology family | 13.634 | 7 |
| Unchanged optimized | 0.074 | 0 |
| Optimized edit to path parity | 0.295 | 1 |

The edit measurements use Make's `-W prover/jordan/path-parity.c` to simulate
that single source changing; they include linking. The runner's unchanged
four-target build took 0.114 seconds. The previous aggregate optimized build
was 30.75 seconds. The first tracked build additionally refreshed old objects
once and took 33.75 seconds; it is not the expected incremental cost.

`modular-topology-verified/report.json` and `modular-topology-debug/report.json`
record fresh, continuation and saved-result reuse checks in optimized and debug
modes. Both fresh and continuation certificates are byte-for-byte identical to
the pre-refactor certificates; all kernel-step counts are unchanged. The final
optimized no-op run is in `modular-topology-noop/report.json`. These directories
are under `build/proof-dev/`. The implemented topology catalog remains 643
entries (the overall definition catalog has 644, including unproved JCT).


## Selected-edge separation and incremental-build trial (2026-11-14)

Starting state:
`build/proof-dev/modular-topology-verified/polygon-parity-component-theory.umd`.
All five new statements passed fresh, continuation and saved-result reuse checks
in `build/proof-dev/component-separation-checked/report.json`.

| Sequential incremental theorem | Exported | Generated | Bytes |
|---|---:|---:|---:|
| `open-separated-components` | 3,341 | 4,872 | 41,696 |
| `open-separated-disconnected` | 2,592 | 3,954 | 31,633 |
| `polygon-opposite-parity-separated` | 841 | 1,101 | 10,975 |
| `polygon-vertical-distinct-components` | 3,291 | 4,229 | 41,653 |
| `polygon-vertical-complement-disconnected` | 1,432 | 2,092 | 17,846 |
| Total | 11,497 | 16,248 | 143,803 |

These costs include missing helper preparation, not just theorem application.
A single final certificate from the same starting state uses **8,013 exported /
10,943 generated steps and 102,268 bytes**, independently checked in
`build/proof-dev/component-separation-combined/report.json`. In that run, the
selected-edge theorem's preparation scope accounts for 5,971 generated calls;
its witness/component application scope accounts for 2,925. Fresh final
construction including foundational mathematics uses **1,509,244 / 2,662,517
steps and 15,263,979 bytes**. Saved-result reuse remains 4 / 6 steps and 40 bytes.

The outcome is conditional on a specified upward cyclic edge and interior
height. The existing opposite-parity witnesses were local, not an unconditional
existence theorem. The plan now explicitly separates selecting such an edge
from the proved local separation argument. Connected maximality uses the
existing open-set library; no assertion that two components cover the complement
has been made.

Practical results:

- Adding the general `component-separation.c` module required an initial registry
  and header rebuild. Subsequent debug iterations rebuilt only changed modules;
  three measured builds took about 0.265 seconds each. The final unchanged
  four-target build took 0.114 seconds, proof generation 0.322 seconds, and
  independent checking 0.040 seconds (single samples).
- An unfurled `cpxPair` caused a failed witness evaluation to exceed 218,000
  generated calls. Folding the constructor kept the successful witness theorem
  near 4,200 calls. This is a failed-versus-successful diagnostic observation,
  not a comparison of two valid certificates.
- Fresh verification exposed a load-order-dependent trace representation after
  the geometry prerequisites were loaded before the path-parity prerequisites.
  The shared named-trace conversion now handles named and expanded forms.
  Fresh tests for both prerequisite orders were added to the topology suite.
- Statement tests preserve every selected-edge premise and check that the result
  does not claim a two-component cover. Build/proof tool regressions and all 649
  definition checks passed. The full topology/cardinal suites were not rerun.

No new workflow tool was needed: independent compilation, profile scopes,
bounded mismatch diagnostics, and fresh/continuation/reuse checks addressed the
issues encountered. The interface guide now documents the selected-edge boundary
and the constructor-folding requirement.

### Unconditional grid-polygon separation (steps 1–3)

The selected-edge premise is now discharged. Every grid polygon has nonconstant
height, an upward cyclic edge, and a real height strictly between its endpoints.
Consequently `grid-polygon-distinct-components` supplies two complement points
which are not path joined and have distinct path components, while
`grid-polygon-complement-disconnected` proves the complement disconnected.
Only `gridPolygonC X Y` is assumed in either final result. This proves at least
two components; the at-most-two argument and the arbitrary-curve argument remain.

The finite-order layer is separate from geometry. A single induction proves
nonincreasing finite sequences antitone; closing nonincreasingly then forces
constancy by antisymmetry. Minimum attainment uses the existing finite-image
and attained real-minimum library. None of these finite-sequence theorems
requires graph functionality or real-valuedness: `graphApply` is total and order
uses normalized real values.

At a minimum-horizontal-coordinate vertex, the incoming/outgoing grid edges
would use the same neighboring point if all heights were equal. The local
`grid-horizontal-fork` lemma proves this independently of any polygon. Cyclic
edge uniqueness and distinct endpoints contradict that return. The remaining
argument labels the vertex graph with heights, applies cyclic constancy under
absence of an upward edge, and reconstructs a vertical edge in the coordinates
required by the already-proved local separation interface. Real density selects
the interior height.

Costs below are checked continuations from the preceding component-separation
checkpoint, with each result saved before the next. Preliminary finite-order,
local-geometry, and incidence work is shown separately from its applications.

| Theorem | Exported steps | Generated calls | Bytes |
|---|---:|---:|---:|
| `finite-sequence-antitone` | 8,826 | 12,115 | 113,797 |
| `finite-cycle-nonincreasing-constant` | 2,372 | 3,334 | 29,429 |
| `finite-sequence-minimum` | 6,451 | 8,923 | 81,582 |
| `grid-neighbor-le-next` | 535 | 642 | 6,954 |
| `grid-edge-horizontal` | 610 | 719 | 7,872 |
| `grid-edge-distinct` | 951 | 1,182 | 12,065 |
| `grid-horizontal-fork` | 998 | 1,446 | 12,966 |
| `polygon-edge-indices` | 4,243 | 7,256 | 53,706 |
| `polygon-incoming-edge` | 5,331 | 8,444 | 67,429 |
| `grid-polygon-height-nonconstant` | 9,482 | 13,354 | 121,149 |
| `grid-polygon-upward-edge` | 9,428 | 13,433 | 121,445 |
| `grid-polygon-vertical-witness` | 8,189 | 11,487 | 104,266 |
| `grid-polygon-distinct-components` | 2,472 | 3,239 | 31,075 |
| `grid-polygon-complement-disconnected` | 2,311 | 3,078 | 28,821 |
| **Total** | **62,199** | **88,652** | **792,556** |

A single final disconnection proof from that same checkpoint uses **43,598
exported steps / 64,740 generated calls / 567,512 bytes**. This is smaller than
the table sum because export keeps only dependencies of the requested final
result, rather than exporting each library theorem as a separate challenge.
From bare one-universe axioms, the full final proof uses **1,423,871 exported
steps / 2,563,798 generated calls / 14,397,517 bytes**, including all prerequisites.
Saved-result reuse is 4 exported steps / 6 generated calls / 40 bytes.

Evidence: `build/proof-dev/polygon-witness-checked/report.json` records fresh,
continuation, and reuse checks; `build/proof-dev/polygon-witness-combined/report.json`
records the combined continuation. All 663 definition checks preserve the
axiom list, deterministic definition reuse, and stream behavior. The proof-tool
regressions and the graph-function tests pass. The full historical topology
suite was not rerun; all 14 new results were tested in all three modes.

Workflow observations and improvements:

- Separate compilation kept changed-proof-only debug builds at 0.265 and
  0.365 seconds in two recorded trials. A statement-plus-proof rebuild was
  9.44 seconds; switching the topology family back to optimized compilation
  rebuilt its units in 19.56 seconds. The remaining large definition catalog
  and aggregate older topology translation unit are the compilation bottlenecks.
- Fresh verification found two classes of preparation-order bugs hidden by
  continuation: cyclic-edge/trace theorems already retaining named constructors,
  and the first `functionGraph` application proof being requested under an
  active binder fold. Explicit checked definition conversions fix both.
  Trace consumers now share `topology_indexed_trace_definition`; graph application
  lifts its definition directly through the choice/membership expression.
- A dedicated graph regression starts its application law inside a binder fold.
  Fresh tests for the new polygon dependency orders are included in the topology
  suite. These checks are essential when a saved theory can mask initialization.
- Implication composition now reports bounded theorem/term diagnostics, including
  its mismatched middle formula. Regression tests cover both malformed theorem
  shape and incompatible middle terms. This fills a gap encountered during the
  finite-order proof; active profile scopes locate the enclosing mathematical step.
- Helper discovery could be better: public/private boundaries and coordinate,
  graph, and index conversions are still scattered. The interface guide now lists
  the helpers used here. A searchable theorem/API index and splitting the large
  statement catalog would be useful next improvements. Increasing automatic
  unfolding budgets would not address the representation mistakes encountered.

No kernel or axiom changes were needed. New proof modules are
`prover/topology/sequence-order.c` and `prover/jordan/polygon-witness.c`.


## Workflow: source discovery and statement compilation

Added `tools/proof-search.py`, a source-only index of theorem statements, proof
callbacks, definitions, and helper APIs. It shows helper visibility, source
excerpts, and direct named prerequisites. A representative whole-library search
runs in about 1.15 seconds without compilation or a persistent cache. Tests cover
registration macros, private includes, callback/source-name collisions, local
prerequisite arrays, incomplete edits, and changes between queries.

Split the Jordan statement catalogue into 13 topic modules with static builders
and exported constant descriptors. The ordered registry retains the contiguous
public catalogue API. Measured optimized rebuild wall times (`make -j2`, same
local environment, touching source without changing its contents):

| Edit | Seconds |
|---|---:|
| Original whole statement catalogue | 9.48 |
| New polygon-witness statement module | 0.46 |
| Largest new module, walks | 2.03 |
| Catalogue order only | 0.30 |
| No changes | 0.11 |

All **663 challenge dumps and catalogue listings are byte-for-byte unchanged**.
Fresh, continuation, and saved-result reuse of
`grid-polygon-complement-disconnected` pass the independent checker. Its fresh
challenge and certificate hashes match the previous milestone exactly:
**1,423,871 exported steps / 2,563,798 generated calls / 14,397,517 bytes**.
The refactor changes compilation and discovery, not mathematical proof cost.

Evidence is in `build/workflow-improvements/`: `build-times.json`,
`challenge-compatibility.json`, and `proof-compatibility/report.json`.
Regression tests exercise single-module rebuilds, catalogue-only rebuilds,
automatic discovery of a new module, and no-op builds using the real Makefile.
The older aggregate topology proof unit is still a possible compilation
bottleneck; it was not split in this change.


## Workflow: comparable runs and named preparation costs

`proof-dev.py compare BEFORE AFTER` compares matching challenge/mode pairs from
saved reports, including step/byte/time deltas, named lemma costs, and profile
phases. Input hashes and recorded options determine whether the runs are directly
comparable; compiler differences produce additional timing cautions. Schema-1
reports are supported with warnings about missing option records.

Named getter accounting now distinguishes construction, retrieval from the input
state, and reuse within the run. Shared recipe derivation is attributed before
registration, so it does not appear as a zero-cost build. Own costs exclude nested
named preparation; inclusive costs retain it. Hash lookup keeps the instrumentation
scalable, and profiling creates no kernel instructions or retained theorem slots.

On `grid-polygon-complement-disconnected`, the fresh run partitions its
**2,563,798 generated calls** into **2,562,446 named prerequisite preparation**,
**1,342 owned by the target**, and **10 outside named builders**. It constructs
1,504 distinct named lemmas including the target. The continuation from the
vertical-witness checkpoint uses **0 / 3,194 / 6** calls respectively, constructs
only the target, and retrieves 13 distinct named lemmas from state. Saved-result
reuse uses **0 / 0 / 6**, retrieving the target itself.

These are observed builder boundaries, not a claim that the target cost is
independent of prerequisite availability: unnamed lazy preparation remains with
its enclosing builder, and loaded theorems can change the derivation path.
Certificate costs and hashes are unchanged in all three modes. Evidence:
`build/workflow-accounting-jordan-final/report.json`. The small
`sequence-changes-zero` trial separately exercises fresh, continuation, and reuse;
its fresh split is **4,215 / 438 / 10** generated calls. Tests cover nested
accounting, recipe preparation, escaped keys, repeated profiling sessions,
comparison mismatches, and older reports.

## Grid boundary transport trial

The grid Jordan theorem is still incomplete. This trial adds thirteen checked
lemmas: endpoint injectivity, vertex incidence and degree two, indexed-edge
omission and endpoint-set transport, and six local component-pair transitions
(two straight configurations and four turns). The full `grid-polygon-jordan`
statement is now explicit, but has no proof callback. Its negative regression
requires the prover to report it as unimplemented. Local transport does not
establish that every complementary component reaches the polygon boundary.

All thirteen results passed independent checking in fresh, continuation, and
saved-result reuse modes. The continuation starts from
`build/workflow-accounting-jordan-final/grid-polygon-complement-disconnected-theory.umd`.
The detailed record is `build/proof-dev/boundary-regression-checked/report.json`.
The sum of the thirteen continuation certificates is **46,605 exported steps /
71,941 generated calls / 586,657 bytes**. This is neither the cost of a completed
grid Jordan proof nor a dependency-pruned union of all thirteen certificates.
The seven incidence/omission results account for 28,381 exported steps; the six
side transitions account for 18,224. Named preparation accounts for 4,650
generated calls, the target builders for 67,213, and work outside them for 78.
Each saved-result reuse exports four steps.

Source search located the existing finite-chain, cell-crossing, and component
interfaces. Separate `boundary.c` and `vertex-sides.c` units kept local rebuilds
small. Fold diagnostics exposed an unintended expansion of `gridEdgeC`: a failed
attempt had already generated over four million calls; the corrected degree-two
proof completes in 9,262. These are a failed attempt and a successful proof, not
two comparable successful certificates.

Sharing the last-endpoint branch facts reduced that theorem from 22,587 to
16,053 generated calls and from 9,330 to 9,207 exported steps on the same input.
Both individual proofs passed, although the earlier trial failed on a later
challenge. Conversely, replacing successor injectivity with a natural predecessor
law saved 201 exported steps in continuation but added 748 in a fresh proof.
The comparison tool exposed this tradeoff and the experiment was reverted.

The definition catalogue, proof search, module isolation, build configuration,
profiling, comparison, and proof-development runner regressions also passed.
The entire historical topology proof suite was not rerun. Use
`make check-jordan-boundary` for the new focused verification suite.

Concrete workflow improvements still worth making:

- An optional local unfolding/cost budget would catch accidental expansion before
  millions of kernel calls. It should diagnose the boundary, not silently expand
  more definitions or weaken checking.
- Source excerpts could link thin wrappers to their common implementation; this
  currently needs a second search.
- A definition-builder use-after-scope sanitizer mode would catch escaped C
  compound literals. A loop-lifetime mistake in the initial side-case builder
  caused a crash and was fixed before verification.
- Congruence documentation could more clearly distinguish primitive ite-backed
  congruence from derived context congruence for constructors such as `upair`.

The remaining mathematical work is recorded in `Plan.md`: give indexed edges
canonical side-component labels, transport them around the entire cycle, prove
the global reachability/coverage assertion including the exterior case, then
assemble exactly two components with the already checked lower bound.

## Scoped budgets and grid-vertex classification

The optional `TheoryBudget` guard now bounds generated kernel calls and definition
expansions within a scope. The FOL entry points expose opt-in environment limits;
the proof runner records them. Exhaustion prints bounded structural diagnostics
and terminates generation with no fallback. Unit tests cover nested inclusive
counts, exact limit exhaustion, invalid settings, LIFO misuse, and byte-identical
successful certificates. `check-proof-dev` includes these tests.

The prior `grid-polygon-vertex-degree-two` proof was regenerated with budgets in
all three modes. Input hashes, proof hashes, exported/generated steps, and bytes
match `boundary-regression-checked` exactly. Evidence is in
`build/proof-dev/grid-budget-compatibility/report.json`. A deliberately tiny
limit stopped an actual vertex-classification proof at its first over-budget
FOL comparison; see `build/proof-dev/grid-budget-stop/`. That expected failed
run is a diagnostic test, not a checked proof.

Five new lemmas advance the local-to-global argument:

| Theorem | Incremental exported | Generated | Bytes |
|---|---:|---:|---:|
| `next-coordinate-lower-bound` | 1,907 | 2,808 | 23,880 |
| `previous-coordinate-unique` | 939 | 1,290 | 11,993 |
| `grid-neighbor-two-sided` | 740 | 967 | 9,721 |
| `grid-vertex-neighbors` | 7,132 | 9,701 | 91,382 |
| `finite-sequence-constant-at` | 3,633 | 4,941 | 45,245 |
| **Sum** | **14,351** | **19,707** | **182,221** |

All five passed independent fresh, continuation, and saved-result reuse checks
with limits of 100,000 kernel calls and 10,000 unfolds per FOL call. The
continuation starts at `boundary-regression-checked`'s final local side theorem;
these costs exclude the previously saved theory. In that run all 19,707 calls
are target work or bookkeeping (30 outside named builders), with no new named
prerequisite preparation. The combined continuation generation took about
2.04 wall seconds / 1.86 CPU seconds. Fresh costs include foundation preparation
and are recorded separately in `build/proof-dev/grid-star-checked2/report.json`.

The geometric classification shares the center's two coordinate equations and
the reconstruction of the adjacent complex point, then uses two orientation
branches with two endpoints each. The prefix-label theorem restricts the existing
finite-sequence endpoint theorem using ordinal inclusion; it adds no new induction.
Fresh checking caught a named-versus-expanded predicate mismatch concealed by the
saved theory. The fix explicitly converts either form, without global unfolding.

The 682 definition checks and the workflow regression suite passed. The full
historical topology proof suite was not rerun. The focused boundary suite now
includes eighteen lemmas. Global grid JCT remains unproved: neighbor selection
on the padded grid, canonical side labels and cycle transport, and global
component coverage remain in `Plan.md`.

## Integration-first trial: verify the final grid consumer

The workflow now has a complete mathematical route in `GridArgument.md` and an
obligation DAG in `grid-plan.json`. The argument specifies the canonical label as
the set of components of cells whose closures contain an edge's arithmetic
midpoint; it separates common-label transport from global reachability and
explicitly handles the exterior/no-crossing case. These geometric contracts are
still pending, not new assumptions or checked theorems.

The executable integration spine in `grid-integration.c` requests exactly
`grid-polygon-at-most-two` and `grid-polygon-jordan-from-bound`. The former is the
single missing global theorem: every triple of complement points includes a
path-joined pair. Its definition uses one paired quantifier. The full grid target
is unchanged, and its availability is explicitly gated on this dependency.
A registered integration callback alone does not make the proof available.

As the next integration step, two consumers were proved:

| Theorem | Incremental exported | Generated | Bytes |
|---|---:|---:|---:|
| `two-path-components-from-bound` | 2,641 | 3,796 | 33,778 |
| `grid-polygon-jordan-from-bound` | 3,683 | 4,736 | 46,714 |
| **Sum** | **6,324** | **8,532** | **80,492** |

Both passed fresh, continuation and saved-result reuse with independent checking.
The continuation starts from `grid-star-checked2`'s final state. Of its generated
calls, 3,111 prepare the existing `grid-polygon-distinct-components` wrapper,
5,409 belong to the two new consumers, and 12 are outside named builders. The
final consumer itself takes 1,619 calls in continuation. Its fresh certificate
includes all foundations and costs 1,424,097 exported / 2,561,958 generated /
14,399,005 bytes; it is a proof of the conditional theorem, not grid JCT.
Combined continuation generation took about 0.54 wall / 0.51 CPU seconds.
Evidence: `build/proof-dev/grid-integration-checked/report.json`.

The dedicated regression `tests/test-jordan-integration.py` repeats all three
modes and then checks rejection of both the missing upper-bound challenge and
the full target. Its recorded trial is
`build/proof-dev/grid-integration-test-1794619723597156261/report.json`.
The 685 definition checks and workflow regressions passed. The full historical
topology suite was not rerun.

The workflow test was useful beyond another local lemma: it validated the exact
consumer of the missing global bound and fixed the unresolved proof boundary.
The assembly initially exposed a witness-layout error: an existentially selected
object cannot be treated as equal to the pair of its projections. Passing that
actual pair to the representative theorem fixed the interface with checked
conversions, without pair eta or added assumptions.

`tools/proof-plan.py` reads the current binary's availability and optionally
attaches passed proof-dev observations. It rejects cycles, orphan obligations,
missing contract links, unknown names, and manual proof-status fields. Tests
also check that the final C spine requests the dependencies listed in the plan.
This matters here because the source index sees the final callback while the
prover correctly reports it as unavailable. Reports are historical evidence;
the ledger supplies no proof facts. The next geometry milestone is the entire
common-boundary-pair contract, not an arbitrary number of supporting lemmas.


## Exterior-cover interface and local two-cell geometry

The stronger `framed-grid-exterior-component-cover` now retains the inclusion
of the inner rectangle exterior in the distinguished component, for the same
witness as the cell cover. The original theorem is a compatibility projection;
its statement and the polygon-cover consumer remain unchanged. Both consumers
were checked fresh as well as from saved state in
`build/proof-dev/grid-exterior-cover-checked/report.json`.

Contract A progressed through finite neighbor selection and the exact two-cell
characterization. The predecessor comes from the last step of the existing
finite coordinate walk, not a new induction. `framed-grid-vertex-neighborhood`
provides the four-sector layout. The two cell-classification theorems work in
both directions at any real interior point of the edge. They compare canonical
cell records and therefore do not require pair eta. The horizontal/vertical
proof is shared C code.

Continuation costs from the previously checked grid-integration theory:

| Theorem | Exported steps | Generated calls | Bytes |
|---|---:|---:|---:|
| `framed-grid-exterior-component-cover` | 3,795 | 5,221 | 48,570 |
| `finite-previous-coordinate` | 8,617 | 11,954 | 107,959 |
| `finite-coordinate-neighbors` | 2,752 | 3,778 | 34,142 |
| `framed-grid-vertex-neighborhood` | 4,083 | 5,390 | 51,686 |
| `next-coordinate-interior-overlap` | 2,515 | 4,014 | 32,098 |
| `next-coordinate-at-grid-point` | 2,684 | 4,006 | 33,999 |
| `vertical-edge-cell-classification` | 5,125 | 7,637 | 66,466 |
| `horizontal-edge-cell-classification` | 5,073 | 7,593 | 65,757 |

Total: **34,644 exported / 49,593 generated / 440,677 bytes**. Existing named
prerequisites were loaded; 49,545 calls belong to the selected builders and 48
are outside them. These are shared library additions, not the cost of applying
them at each polygon edge. All eight theorems passed fresh, continuation, reuse,
and independent checking in `build/proof-dev/grid-frame-cells-final/report.json`.
The 693 definition tests and obligation-ledger regression also passed.

The predecessor profile separates walk selection, positive length, last-index
bookkeeping, and last-edge extraction. An additional fold of bigunion had no
effect on the certificate and was removed. No alternate proof path remains.

The interface table exposed the dropped exterior witness fact before the global
proof consumed it. Targeted continuation made the geometry checks quick; fresh
runs verified that the new proofs do not depend on those saved preparations.
The remaining development friction was exact term/guard alignment at folded
projection-defined predicates, resolved with explicit checked conversions.

**The common-boundary-pair contract and grid JCT remain unproved.** The new
classification is consumed locally in both directions, but it has not yet been
converted to the canonical L(e) image or transported over all indexed edges.
Global boundary reachability also remains. The ledger records these as open
contracts rather than treating the local geometry as completion.


The broader grid integration regression exposed a first-use `functionGraph`
folding failure in the raw image-graph application recipe. The existing function
test had primed raw recipes before entering its named-graph fold, so it missed
this ordering. It now exercises named graph laws first. A narrowly scoped
`fol_unfold_begin` permits the raw recipe's own graph definition to expand, then
restores the caller's fold for the explicit named-interface bridge. This changes
proof construction only; all equations still pass through the kernel.
The 152 graph-function/binder checks pass, with no retained temporary facts.
The final grid integration run passed fresh, continuation, and reuse:
`build/proof-dev/grid-integration-test-1794682502891947442/report.json`.
All eight new geometry results were rechecked after this fix in the final report
above. Definition, registry-isolation, documentation-link, and ledger checks also
passed; the full historical topology suite was not run.

## Contract A completed: the common boundary component pair (2026-11-14)

`framed-grid-common-boundary-pair` proves the complete consumer statement:
under framed finite-grid hypotheses, one paired witness U,V works for every
edge index in ordSucc(length). Its label is precisely the image of components
of canonical cells whose closed rectangles contain the arithmetic midpoint.
The closing edge is included. No distinctness of U,V is assumed or needed.
This closes Contract A, not Contract B or the grid upper bound.

The proof chain converts the earlier two-cell classifications to canonical
labels, proves midpoint bounds and reversal invariance, identifies the four
radial labels, transports between actual incident polygon edges, and applies
`finite-sequence-constant-at`. The six sector transitions are reused, as are
framed vertex neighborhoods and polygon incidence. Direction equality makes
same-direction cases immediate; different directions use unused-edge omission.
There is no new induction beyond the existing finite-sequence theorem.

Final report: `build/proof-dev/grid-contract-a-final/report.json`.

| Mode | Exported steps | Generated calls | Certificate bytes |
| --- | ---: | ---: | ---: |
| From the original frame/cell theory | 63,815 | 94,742 | 842,468 |
| Fresh from axioms, including the mathematical library | 1,543,171 | 2,782,589 | 15,612,739 |
| Reuse the saved consumer theorem | 4 | 6 | 40 |

Continuation generation took 2.36 CPU seconds in this run (other regression
work ran concurrently); fresh generation took 3.49 CPU seconds. Independent
checking took 0.0435 and 0.152 CPU seconds respectively. The continuation's
named attribution is 76,488 prerequisite calls, 18,248 consumer calls, and 6
outside. The consumer's inclusive phases are 8,871 finite-label-graph calls,
7,079 initial-pair calls, and 1,802 final universal-closure calls; setup accounts
for the remaining 496. These generated costs are not per-lemma exported costs.

The vertex transport initially used 34,935 exported / 66,874 generated steps
from the separator checkpoint. Preparing each edge/direction's label and
endpoint-separation facts once reduced it to 30,633 / 48,561, with bytes reduced
from 462,767 to 405,867. The comparison uses the same input state:
`grid-label-transport-02` versus `grid-label-transport-sharing-02`. The full
consumer was reverified after this change, in all three modes. Generated work
that export discards still includes preparation and temporary conversions; no
claim is made that every remaining kernel call is minimal.

Verification also passed source/card indexing, dependency-plan checks, isolated
module/registry builds, and all 708 definition-only challenge constructions
(including exact label-definition and closing-index statement assertions).
No kernel, implementation, or axiom source was changed. Historical whole-library
proof suites were not rerun. The theorem plan correctly continues to report the
grid upper bound unavailable because Contract B is missing.

The workflow's useful parts were compact theorem cards, small compiled modules,
fold-aware mismatch diagnostics, and fresh/continuation/reuse checks. Two concrete
interface traps were a helper fixed to polygon X and weakening a prepared
conjunction under a differently associated case guard; both were resolved with
explicit checked construction. Further tooling was unnecessary. The continuation
record now points to Contract B and the checked common-pair state.

The external goal counter measured **272,859 tokens** from baseline 0 through
verification and documentation. This covers the entire Contract A goal, including
earlier supporting work, failed attempts, and optimization, not only the final
consumer implementation. The interval is attached to the final report. Final
accounting/reporting messages after that reading are outside this snapshot.

## 2026-11-14: fixed-exterior row reachability

Completed the local goal as `framed-grid-boundary-or-exterior`. Under precisely
`framed-grid-exterior-component-cover`'s framed hypotheses, every complementary
point has a component equal to the same exterior E or belonging to a polygon
edge label. The conclusion retains the original exterior inclusion and cell cover.
The closing edge is included by quantifying over succ(length). No new assumptions
were introduced. Full Contract B still needs E itself to attain a boundary label;
Contract C and full grid JCT remain unproved.

The finite first-event theorem uses membershipMinimum and an implicit terminal
sentinel. A stopped label sequence reuses finite-sequence-constant on the prefix.
For geometry, labels are cell components and the terminal label is E. Each
unoccupied vertical side transports its cell component; the first occupied side
supplies a polygon edge index and label membership. The final consumer walks
rightward from a non-exterior cell to the outer frame. Its terminal midpoint is
outside the inner enclosure, hence in E. All existentials retain the original p.

Final evidence: `build/proof-dev/grid-framed-route-final/report.json`.
Compiled with `-O2 -g -Wall -Wextra`; the build log is
`/tmp/grid-framed-build.log`. The verification run used current binaries with
`--no-build`, so its build-flag metadata alone does not assert those flags.

| Mode | Exported steps | Generated calls | Certificate bytes | Generation wall s |
|---|---:|---:|---:|---:|
| Continuation from Contract A | 41,704 | 58,675 | 543,297 | 0.473 |
| Fresh from one-universe axioms | 1,373,538 | 2,423,728 | 13,878,813 | 1.268 |
| Saved theorem reuse | 4 | 6 | 40 | 0.214 |

All three certificates independently check. Continuation generated calls partition
into 40,750 named preparation, 17,919 target and 6 outside. The target includes
11,820 calls routing a catalogue cell and 3,621 preserving/introducing the cover
witness; these two scopes are disjoint, while their nested helper counts overlap.
The rest is initial setup and alignment. Times are individual observations,
including state handling, not benchmark averages.

With the row-scan development state already loaded, the consumer alone exported
16,441 steps / generated 22,629 / 211,617 bytes (`grid-framed-route-04`). This
has a different preparation state; it is not a before/after optimization result.

Auxiliary verification during this goal:

- `grid-row-stopping-verified`: finite-first-event and finite-stopped-sequence,
  both all three modes; continuation 5,577/8,131 and 5,098/7,288 exported/generated.
- `grid-row-labels-verified`: grid-cell-edge-label all modes, 2,284/3,460. The
  aggregate report failed on a later unfinished builder; the individual successful
  record is the evidence for this helper, not the aggregate report status.
- `grid-row-occupied-verified`: polygon-occupied-edge-index all modes, 1,932/2,899.
  Its aggregate report likewise failed later, on a different builder.
- `grid-row-occupied-label-02`: polygon-occupied-label all modes, 2,035/3,155.
- `grid-row-midpoints-verified`: vertical-side midpoints and side labels all modes,
  1,759/5,212 and 244/311 respectively. Midpoint geometry is shared by the label
  wrapper and the terminal row case.
- `grid-row-scan-verified`: grid-row-boundary-or-exterior all modes,
  continuation 19,129/27,180, 248,929 bytes.

These auxiliary counts have different incremental states and must not be added
to the final continuation total. The final fresh proof checks the consumer's
entire dependency chain. Definition tests cover all 717 challenges, including
axiom preservation and exact witness/closing-index structure of the new consumer.
Module isolation, source index and obligation-plan tests passed.

Efficiency/workflow observations: keeping rowCell/rowSide and pathJoined folded
prevented accidental expansion into continuity during graph evaluation. Failed
attempts went above 200k and 900k generated calls before mismatch; those are
failed-run diagnostics, not comparable valid certificates. Scoped shape opening
and explicit canonical records made the successful row scan 27,180 generated
calls. A reusable midpoint theorem avoids duplicate midpoint reasoning. No new
workflow tool was needed; isolated compilation, bounded mismatch reports and
fresh verification were sufficient. Inspect statements using a definition-only
dump, not an expanded developed theory. The attached `tokens.json` records the
external local-goal counter from zero through the final validation snapshot,
including failed attempts; it is unrelated to kernel-call counts.

Final validation also ran `tests/test-jordan-boundary.py`: all 26 prior boundary
results passed continuation/fresh/reuse and the unproved grid target remained
unavailable (`build/proof-dev/boundary-test-1794688563353350622/report.json`).
The attached local-goal token snapshot is **212,626** (baseline 0); completion
bookkeeping after that snapshot is not included.


## Coordinate proof interfaces (2026-11-14)

Added lazy next-coordinate/walk views and opt-in bounded guarded application and
object-equality rewriting. Views share conjunction extraction and cache fields;
matching uses the existing bounded matcher, with no broader `fol_equal` fallback.
The row scan and framed consumer use these interfaces. Their mathematical
statements are unchanged; no new theorem or assumption is introduced.

Same-input comparison: `coordinate-views-before` versus `coordinate-views-final`
in `build/proof-dev/`. Both passed fresh/continuation/reuse and independent checks.
Continuation exported 41,704 -> 41,696; generated 58,675 -> 58,713;
bytes 543,297 -> 543,194. Fresh exported 1,373,538 -> 1,373,530;
generated 2,423,728 -> 2,423,754; bytes 13,878,813 -> 13,878,732.
Reuse remains 4/6/40. Compilation used -O2 -g -Wall -Wextra; reports used
--no-build with current binaries. Runtime was essentially unchanged (about
0.47 seconds continuation, 1.27 seconds fresh, single observations).

Keep this for its simpler application contracts and prevention of recurring
shape errors, not as a kernel-step or token-saving claim. Targeted tests check
20 view properties (including zero-work repeated access) and 187 FOL properties,
plus rejection of exhausted matching, forbidden unfolding, wrong operands,
guard changes and invalid pair eta. No token comparison was measured.

## Exterior-to-boundary and full reachability (2026-11-14)

Contract B is complete. Added `grid-row-boundary-label` (occupied terminal side),
`polygon-indexed-edge-occupied` (including the closing edge),
`framed-grid-exterior-boundary-label`, and `framed-grid-boundary-reachability`.
The last theorem preserves exactly the old framed hypotheses, exterior witness,
exterior inclusion and cell cover; its final universal boundary-label assertion
has no exceptional exterior alternative. Contract C/global grid upper bound is
still missing.

The proof avoids the proposed extreme-edge detour. Select any upward edge,
construct a coordinate row from the left outer frame to it, and use the shared
first-event traversal to reach an occupied side. The first cell's frame midpoint
belongs to the supplied exterior component; cell-boundary joining identifies the
components. Transport the entire label existential once, then remove the
exterior alternative from the previous reachability theorem.

`build/proof-dev/exterior-reachability-final/report.json` independently checked
continuation, fresh construction and reuse:

| Mode | Exported steps | Generated calls | Certificate bytes |
| --- | ---: | ---: | ---: |
| From coordinate-views-final boundary-or-exterior state | 36,003 | 51,228 | 467,267 |
| Fresh | 1,442,806 | 2,576,164 | 14,580,327 |
| Saved-result reuse | 4 | 6 | 40 |

Continuation generated calls partition into 45,357 named prerequisites, 5,865
reachability assembly, 6 outside. Generation took 0.523 seconds wall / 0.492 CPU
(single observation). Builds used -O2 -g -Wall -Wextra without warnings; reports
used --no-build with current binaries. The exterior proof's disjoint profile
phases, including their nested helper work, are 6,703 calls selecting the vertical
edge, 4,124 constructing its frame row, and 5,366 identifying the first component.
These phase counts are not additive with inclusive named-prerequisite totals.

All three helpers also passed continuation/fresh/reuse individually:
`build/proof-dev/exterior-helpers-final/report.json`. Its continuation runs are
sequential, with each result added to the next input; their counts must not be
added to the main report above. Fresh helper checks are useful here because the
larger integration's preparation order differs. Definition tests cover all 721
statements, including unchanged premises, same exterior witness and no exceptional
branch in the final universal conclusion. Module isolation, source-index and
obligation-plan tests passed, as did coordinate-view/FOL regressions.

Workflow: coordinate views reused endpoint/length/adjacency evidence, scoped folds
kept path definitions out of the local geometry, and bounded matching exposed
three concrete representation gaps (raw versus normalized length, a known pair's
reconstruction, and midpoint/side aliases). Explicit small equalities resolved
them; no broad normalization or new tooling was needed. The occupied-end row
shares the existing traversal builder rather than duplicating it. Token usage
was not measured, so this is not evidence of a token-saving factor.

## Grid Jordan completed (2026-11-14)

The unchanged `grid-polygon-jordan` challenge is now proved. Added the generic
`component-pair-upper-bound` theorem, implemented `grid-polygon-at-most-two`, and
used the existing separation/openness consumers to finish the exact target.
No axiom, kernel or independent implementation was changed. Arbitrary continuous
Jordan curves remain outside this completed grid result.

The generic theorem assumes S is contained in the complex plane and every
component(p,S), p in S, belongs to upair(U,V). It permits U=V and empty sets;
its proof stops the two-label case split as soon as two of three components
agree, transports self-membership, and uses the component membership law.

`PolygonFrameView` packages one nested-square witness, a finite padded grid,
and the checked inputs for both boundary contracts. It uses the existing
compactness/boundedness and `grid-polygon-frame` laws. A single framed square
would not suffice for the inner/outer hypotheses of reachability. The older
`grid-polygon-component-cover` now uses the same adapter, eliminating its
separate enclosure/preparation code. The rectangle open-to-closed conversion
was exposed internally instead of duplicated. Final assembly never opens
endpoint, midpoint or coordinate geometry.

Final report: `build/proof-dev/grid-jordan-verified/report.json`.
All modes passed independent certificate checking:

| Mode | Exported steps | Generated calls | Certificate bytes |
| --- | ---: | ---: | ---: |
| From exterior-reachability-final theory | 13,690 | 18,613 | 176,431 |
| Fresh from one-universe axioms | 1,948,400 | 3,570,901 | 19,736,469 |
| Saved-result reuse | 4 | 6 | 40 |

Continuation generated calls partition into 10,734 for the generic component
lemma, 7,756 for grid upper-bound assembly, 117 for the final consumer, 6 outside.
Within the upper bound, the disjoint phases are 3,300 calls preparing the shared
frame and 4,418 combining boundary contracts, with 38 outside those phases.
These phase counts are included in 7,756, not additional to it. Continuation
ran in 0.366 seconds wall / 0.321 CPU; fresh ran in 1.969 wall / 1.948 CPU
(single observations, -O2 -g -Wall -Wextra, no compiler warnings). The fresh
certificate includes the needed arithmetic/topology prerequisites, not just
this final addition.

`grid-assembly-helpers-verified` independently checks the generic lemma,
refactored older cell-cover theorem and upper bound in all three modes. Its
continuations are sequential and therefore not directly additive with the main
report. `tests/test-jordan-integration.py` also passed all six focused results
in all modes (`grid-integration-test-1794692654341596635`), and confirms that
`jordan-curve` remains unavailable. Definition tests passed all 722 challenges,
including the exact unchanged grid target and the new generic premise. Module,
source-index and obligation-plan regressions passed.

Workflow observations: the new adapter reduced assembly to two premise accessors
and kept witness/layout choices consistent. Bounded alignment caught a reversed
component equality orientation immediately. Reusing the existing explicit
rectangle conversion avoided unfolding its set-builder definition. Fresh testing
caught a consumer fold lifetime bug after moving preparation into the adapter:
finite/gridCells must remain folded until existential introduction in the old
cover proof. Explicit consumer scopes fixed it. No new automation was needed.
Token usage is unmeasured; no token-efficiency factor is claimed.

## Crossing package foundations; target still open (2026-11-14)

The requested alternating polygon-crosscut obstruction is **not proved**.
Added its exact definition-only challenge, `gridCrosscutC`, and `walkInteriorC`.
Four strictly ordered polygon indices attach the two nontrivial simple grid walks;
their endpoint-deleted traces lie in one component of the ORIGINAL polygon's
complement. No auxiliary-separator or endpoint-separation assumption was slipped
into the target. See `Crossing.md` and `crossing-plan.json` for the open obligations.

Six reusable supporting theorems passed continuation, fresh construction, reuse
and independent checking in `build/proof-dev/crosscut-foundations-verified`:

| Theorem | Continuation exported | Generated | Bytes |
| --- | ---: | ---: | ---: |
| path-endpoints-joined | 1,305 | 1,905 | 16,014 |
| path-avoids-obstacle | 2,777 | 4,253 | 34,190 |
| path-separator-crossing | 313 | 440 | 4,014 |
| path-union-separator-crossing | 3,709 | 5,632 | 46,269 |
| grid-crosscut-arc | 251 | 349 | 3,209 |
| grid-crosscut-interior-disjoint | 2,788 | 4,155 | 34,758 |
| Sequential total | 11,143 | 16,734 | 138,454 |

These are six separate sequential certificates extending the grid-Jordan theory,
not a certificate of polygon-crossing-obstruction. Combined generation wall time
was 1.936 seconds / 1.722 CPU (single observation, including six state loads).
Every reuse certificate is 4 steps / 6 calls / 40 bytes. Compilation used
-O2 -g -Wall -Wextra without warnings. Fresh tests covered all six builders,
including those whose prerequisites were already present in continuation.

Definition tests passed all 729 challenges, including attachment order, exact
endpoint matching, original-polygon side condition and the crossing conclusion.
Module-isolation, source-index and grid-plan tests passed. The focused
`test-jordan-crosscuts.py --report ...` checks all six recorded modes and confirms
that the full crossing target is rejected as unavailable. It deliberately does
not count the six helpers as a proof of the target.

Friction: a raw-versus-applied projection alias in the union-disjointness proof
was caught by the structural diagnostic and fixed with bounded alignment. The
crosscut-to-arc bridge was cheap because it reused `simple-grid-walk-arc` with
exact endpoints and trace, instead of rebuilding a parametrization. Independent
modules keep local proof rebuilds small; declaring another dispatch entry still
recompiles the shared topology interface.

The main remaining friction is mathematical interface coverage. Two components
alone do not identify attachment sides. One must build the auxiliary polygon
from a boundary subarc plus the first crosscut, derive the opposite-side relation
for INTERIOR points of the second crosscut, and preserve their connecting subpath.
Using its boundary endpoints directly would make the separator argument invalid:
one lies on the auxiliary polygon. More normalization automation cannot fill
this gap. A future geometric witness should retain the polygon trace decomposition,
local attachment data and subpath image inclusion together. Token usage unmeasured.

## Crosscut construction and interior package — 2026-11-15

The grid K3,3 obstruction remains unproved. These are its construction and
connected-interior prerequisites, not the alternating-attachment geometry.
Every row passed continuation, fresh, and reuse with independent checking in
`build/proof-dev/k33-foundations-final/report.json`; reuse is 4 exported /
6 generated / 40 bytes each. Continuations form one chain starting at
`crosscut-trace-second/walk-trace-congruence-theory.umd`.

| Theorem | Exported | Generated | Bytes |
|---|---:|---:|---:|
| `slice-zero-trace` | 3,866 | 6,210 | 48,734 |
| `grid-cycle-cut` | 8,492 | 13,076 | 107,229 |
| `two-arcs-grid-polygon` | 9,495 | 12,622 | 121,943 |
| `polygon-crosscut-auxiliary` | 14,731 | 20,007 | 187,347 |
| `arc-interior-connected` | 20,226 | 31,287 | 264,287 |
| `arc-interior-nonempty` | 4,718 | 7,620 | 60,356 |
| `walk-arc-interior-equality` | 3,740 | 4,954 | 46,603 |
| `walk-arc-interior-connected` | 1,368 | 2,105 | 16,584 |
| `grid-crosscut-interior-connected` | 1,040 | 1,530 | 12,717 |
| `grid-crosscut-interior-nonempty` | 2,133 | 3,011 | 26,325 |
| `grid-crosscut-side` | 3,586 | 5,247 | 44,779 |
| `connected-union-separator-crossing` | 5,383 | 7,699 | 67,085 |

Fresh verification caught missing unary-law preparation for walk endpoints
and an unaligned application in `walk-in-start`; both are fixed. Bounded folds
keep connectedness opaque during interior-set transport. The connected-set
separator law replaces the previously planned trimmed-path construction; the
attachment-side transfer is still missing. Reports preserve the failed trials;
reproducible intermediate dumps and certificates were pruned.

## Cycle-and-chords K3,3 assembly — 2026-11-15

This does NOT prove K3,3: attachment-side transfer and therefore alternating
crossing remain unavailable. The final consumer is now wired, and its
conditional reduction and pigeonhole prerequisite are checked in all modes in
`build/proof-dev/k33-assembly-verified/report.json`.

| Theorem | Continuation exported | Generated | Bytes |
|---|---:|---:|---:|
| `three-crosscuts-share-side` | 5,316 | 7,397 | 68,867 |
| `grid-k33-crossing-reduction` | 6,395 | 9,242 | 83,274 |

Sequential total: 11,711 exported, 16,639 generated, 152,141 bytes.
Fresh totals include the earlier grid and topology library: respectively
1,799,511 / 3,280,543 / 18,219,156 bytes and
1,804,309 / 3,288,169 / 18,267,984 bytes. Each saved-result reuse is 4 / 6 / 40.
No axioms, kernel or independent checker were changed. The missing-theorem
error now identifies the requested topology theorem, so an implemented
consumer is not confused with its unavailable prerequisite.
# K3,3 local side infrastructure — 2026-11-15

Grid K3,3 remains unproved: these laws close local and global prerequisites,
not the attachment/index-matching consumer. All ten laws passed continuation,
fresh construction, reuse, and independent checking. See
`k33-local-sides-verified/report.json` and
`k33-transfer-foundations-final/report.json` under `build/proof-dev/`.

| Law | Continuation exported | Generated | Bytes |
|---|---:|---:|---:|
| framed-grid-boundary-components | 8,876 | 12,340 | 113,612 |
| grid-vertex-south-north-transfer | 6,096 | 9,747 | 80,532 |
| grid-vertex-east-west-transfer | 5,937 | 9,550 | 78,405 |
| grid-vertex-south-east-transfer | 5,412 | 8,772 | 71,254 |
| grid-vertex-east-north-transfer | 5,432 | 8,756 | 71,511 |
| grid-vertex-north-west-transfer | 5,504 | 8,695 | 72,486 |
| grid-vertex-west-south-transfer | 5,532 | 8,749 | 72,895 |
| grid-crosscut-opposite-component | 6,981 | 9,797 | 88,095 |
| grid-polygon-restrict | 6,376 | 10,076 | 81,177 |
| two-polygons-common-grid | 5,647 | 7,994 | 72,158 |
| **Total** | **61,793** | **94,476** | **802,125** |

Reuse was 4 exported / 6 generated / 40 bytes for every law. Fresh checks
caught two interface dependencies: endpoint unary laws must be prepared before
folding, and the older path-component-disjoint theorem can expose either the
named path predicate or its body. The latter now uses bounded matching and one
explicit opening instead of removing the folding boundary and expanding paths.
The four-sector traversal shares its checked link builder with the older
boundary-label transport proofs.


## 2026-11-15 — walk/edge-set support bridge

Eleven new laws passed continuation, fresh construction, reuse and independent
checking in `build/proof-dev/edge-bridge-final/report.json`. Geometric edges are
closed segment sets, with support given by bigunion. Traversal and cyclic order
remain indexed; the auxiliary-separator consumer now exports a finite edge
family with its traversal witness and exact support. See [EdgeSets.md](EdgeSets.md).

These are **not** proofs of the finite connected degree-two converse, of the
complete degree characterization, or of alternating-crosscut separation. Grid
K3,3 and full JCT remain unproved.

Continuation starts from
`build/proof-dev/k33-transfer-foundations-final/two-polygons-common-grid-theory.umd`
and extends it sequentially. Counts include newly needed shared preparation.

| Law | Exported | Generated | Bytes | Prover CPU seconds |
| --- | ---: | ---: | ---: | ---: |
| `walk-edge-set-support` | 2,843 | 4,548 | 35,639 | 0.305 |
| `polygon-edge-set-support` | 2,806 | 3,831 | 35,064 | 0.331 |
| `walk-edge-set-finite` | 935 | 1,454 | 11,421 | 0.342 |
| `polygon-edge-set-finite` | 970 | 1,510 | 11,871 | 0.337 |
| `edge-set-support-union` | 4,881 | 7,311 | 61,340 | 0.338 |
| `edge-set-polygon-jordan` | 4,557 | 5,807 | 56,885 | 0.300 |
| `polygon-edge-set-typed` | 3,487 | 4,512 | 43,600 | 0.301 |
| `edge-star-union` | 3,469 | 5,111 | 42,589 | 0.297 |
| `grid-edge-set-incidence` | 2,815 | 4,282 | 36,204 | 0.306 |
| `polygon-crosscut-edge-separator` | 4,578 | 5,696 | 57,778 | 0.314 |
| `nontrivial-walk-edge-set-support` | 5,829 | 8,129 | 72,511 | 0.320 |

Totals: **37,170 exported / 52,191 generated / 464,902 certificate bytes**.
Summed prover CPU: 3.492s. Every named-law reuse costs four exported steps, six generated calls and 40 bytes.
Fresh costs include the existing set/arithmetic/topology library and are in
the report; summing them would count shared prerequisites repeatedly.

Workflow: the existing runner caught a fresh-only failure in an older boundary
consumer which expected the expanded form of a stored indexed-edge trace. It
now explicitly opens that interface. Generic bigunion/image transport is a
retained library recipe, rather than being rederived on geometric instances.
One failed nontrivial-walk attempt unfolded coordinate representations (675,614
calls before failure); preserving axis alignment and explicitly opening just
the old premise reduced the successful continuation to 8,129 calls. This is a
remaining practical lesson: named/expanded theorem compatibility must be handled
at its interface, not by unfolding full geometric definitions.

Registry, definition construction, source-search, proof-plan and bridge package
tests passed. Reproducible binary trial artifacts were pruned; reports and the
latest bridge theory were retained. Kernel, axioms, implementations and
Mathematics.md were not changed.


## 2026-11-15: structural walk/edge-family bridge completed

The earlier support bridge required a polygon witness on the reverse route.
The new `grid-edge-cycle-traversal` constructs it from finite, nonempty,
connected degree-two elementary grid edges. `polygon-edge-cycle` proves the
converse characterization. `structural-edge-set-jordan` then transfers grid
Jordan to an edge family with no supplied traversal. No new axioms were added.
See [EdgeSets.md](EdgeSets.md) for the definitions and proof argument.

All 29 new topology laws passed continuation, fresh construction, reuse and
independent checking in `build/proof-dev/edge-traversal-verified/report.json`.
From the preceding support-bridge state, their separate incremental certificates
total **163,255 exported steps / 239,220 generated calls / 2,072,752 bytes**.
Summed generation time including loading/export for these separate runs was
9.45 CPU seconds (10.73 wall seconds). These are nonoverlapping continuation
increments, not a sum of inclusive theorem profiles or fresh library rebuilds.

Selected continuation increments, with earlier package laws already prepared:

| Result | Exported | Generated | Bytes |
| --- | ---: | ---: | ---: |
| Maximal simple path | 17,150 | 23,079 | 218,960 |
| Cycle contained in the family | 8,425 | 11,389 | 108,256 |
| Cycle exhausts the connected family | 7,207 | 10,106 | 91,714 |
| Structural traversal conclusion | 2,915 | 3,795 | 36,146 |
| Structural Jordan transfer | 29 | 52 | 354 |
| Forward structural characterization | 2,162 | 3,274 | 26,899 |

Fresh structural traversal: 1,288,157 exported / 2,277,168 generated /
13,014,490 bytes. Fresh structural Jordan: 2,075,686 / 3,765,791 /
21,027,590 bytes, 2.07 CPU seconds for generation. These fresh totals include
the existing mathematics. Named-result reuse costs four exported steps.

General new lemmas are in their mathematical homes: `minimum-value` and
`finite-remove-cardinality` in sets/cardinals, and difference-of-union and
unordered-pair exhaustion in set algebra. The first two were independently
checked in all modes from finitary axioms (`edge-minimum-verified` and
`edge-remove-cardinal-verified2`). The shared `topology_subarc_span` arithmetic
helper now aligns its consumer premises explicitly; the existing
`polygon-crosscut-auxiliary` passed a fresh regression (`edge-subarc-regression`).

Workflow findings:

- Existing walk slicing, finite-label constancy, cardinality and incidence laws
  avoided duplicate foundations. Walks handle cycle extraction; edge-set stars
  handle exhaustion. The integration target stayed tied to actual structural
  hypotheses throughout.
- Folds/constructor registration remain the main friction. An early unprotected
  grid-edge predicate caused nearly three million generated calls before failing;
  preserving its named boundary reduced the endpoint-selection result to 3,940
  calls. Keep context/unary laws prepared before entering local folds.
- Fresh checks caught two preparation-order issues hidden by the continuation:
  universe-next selection expected an expanded `funImage`, and the new finite
  removal consumer requested prerequisites after entering cardinal folds. Both
  now have explicit interfaces/preparation order. `proof_as_application` now
  reports endpoint terms and their structural difference before failing.
- Set-derived operators need object/context congruence, not a presumed direct
  ite propagation axiom. Raw rounded evaluation and the named roundBool view
  also must not be mixed silently.
- A useful next improvement would package an operation's constructor/fold/binder
  setup in one reusable descriptor. A smaller improvement is documenting which
  helpers return named versus expanded expressions. Neither requires a new
  proof backend, nor should it delay the attachment-side consumer.
- Default artifact pruning helped; reproducible trial dumps/certificates were
  additionally removed while preserving small logs and reports. Workspace stayed
  below the requested 5 GB. Token usage is unmeasured.

This completes the structural cycle representation bridge, **not grid K3,3**.
Attachment-side transfer and the alternating-crosscut theorem remain unproved.
An open-arc degree-one converse is not needed for the completed cycle interface
and has not been implemented.

## 2026-11-15: theta parity and component comparison

Grid K3,3 remains unproved. The fourteen checked supporting laws culminate in
`three-cycle-crosscut-obstruction`, whose configuration hypotheses still need
to be discharged from the hypothetical K3,3 paths. This is not the final
nonplanarity theorem. The active ledger is `theta-plan.json`.

All laws passed fresh, continuation and saved-result reuse, independently checked,
in `build/proof-dev/theta-comparison-verified/report.json`. Continuation starts
from the retained auxiliary-containment state. The grouped exported costs are:

| Work | Chained exported steps |
|---|---:|
| Edge crossing selection, finiteness, union and three-family cancellation | 12,791 |
| Endpoint independence and polygon traversal/edge parity bridge | 29,096 |
| Boundary adherence and component trapping | 22,185 |
| Opposite-parity witnesses | 7,457 |
| Combined three-cycle contradiction | 14,788 |
| Total new certificates | 86,317 |

Total generated calls: 125,120; certificate bytes: 1,098,730. These are sums
of separately exported continuation certificates, not the minimal dependency
closure of the final comparison. The final comparison fresh from axioms costs
1,820,414 exported / 3,304,499 generated / 18,429,320 bytes, including the older
mathematical library. Reuse is 4 exported / 6 generated / 40 bytes per law.

Useful infrastructure: the frame view supplies a consistent mesh and bounds;
the existing closure-component law replaces local sector classification;
the edge-family bridge permits parity cancellation independently of traversal.
The new `polygon-component-trap` needs only 2,313 exported continuation steps.
Fresh checks found a real initialization-order bug in the function-graph
injectivity recipe, fixed by scoped unfolding of its raw image representation.
A first-use-under-fold test was added to `tests/test-functions.c`. Reverse rewrite
diagnostics were brought up to the forward rewrite diagnostics.

Missing geometry remains explicit: actual cycle construction/edge equations,
midpoint-side transfer from the paths, and the final K3,3 adapter. The main
consumer still cannot be generated. Intermediate trial dumps/certificates were
pruned; small failure logs and reports remain. No kernel, axiom or independent
implementation files were edited.


## 2026-11-16: three-arc cycle construction and attachment transport

Grid K3,3 remains unproved. Thirteen supporting laws passed all three build
modes and independent checking in `build/proof-dev/theta-construction-final`.
The starting state was the retained `theta-comparison-verified` state.

| Package | Exported steps | Generated calls | Certificate bytes |
| --- | ---: | ---: | ---: |
| Exact supports, reversal, three cycles and crosscut geometry (8 laws) | 57,046 | 80,248 | 725,362 |
| Arc density, connected closure, crosscut attachment (5 laws) | 43,164 | 63,772 | 554,737 |
| Chained total | 100,210 | 144,020 | 1,280,099 |

The construction uses support equality on a common elementary grid to identify
edge families, instead of an index bijection between traversals. Its stronger
statement establishes the actual finite/disjoint edge-family and crosscut
hypotheses from three paths. All three paths are required to have at least two
edges, appropriate for the A1–Bi–A2 consumer. It does not yet construct them
from the stored six-cycle K3,3 input.

Arc density uses continuity and interior approximation of unit-interval
parameters; injectivity excludes the endpoint images. The closure lemmas are
grid-independent. They support endpoint attachment arguments, but the literal
three-path proof with already interior marked points should use connectedness
directly, without the closure detour.

Fresh attachment verification caught old unary representation assumptions in
path reparametrization, reversal and subset application. Bounded conversions
now align those predicates with kernel proofs. Failure diagnostics for
`logic_extract` show both the requested conjunct and the guard. Fresh, continued
and reuse checks all pass; no trust boundary was changed.

Remaining: midpoint/index membership and marked-point component transfer,
then the explicit six-cycle/chord adapter (including the wrapped arc), followed
by the final contradiction. The still-unavailable crossing target is tested to
reject proof generation. The new named laws are not a substitute for that target.


## 2026-11-16: geometric theta separation completed

`build/proof-dev/k33-geometric-core-final/report.json` independently checks the
midpoint-interior lemma, actual three-arm separation, its connected-attachments
contradiction, and prefix-vertex exclusion, each in continuation/fresh/reuse
modes. The four continuation results total 60,965 exported steps, 86,503 generated
calls and 784,055 certificate bytes. Current.md records the separate costs.

The original grid K3,3 statement remains unproved: the explicitly encoded
`grid-k33-three-arcs` adapter is still missing its proof callback. The final
builder now names that dependency and consumes the checked connected obstruction,
instead of pointing to the earlier alternating-crosscut route. A regression
checks that the final target is rejected at the missing adapter. No facts were
admitted, and no axioms or kernel changes were made.

## 2026-11-16 — original grid K3,3 completed

The unchanged `grid-k33-obstruction` now has a complete independently checked
proof. `grid-k33-three-arcs` constructs its three arms, proves every ordered
boundary contact (including a=0/f=n), and supplies the marked points and connected
attachments to `three-arcs-grid-connected-obstruction`. Neither the alternative
alternating-crosscut theorem nor any assumed side-membership statement is used.

Seven general finite trace laws keep graphs opaque: prefix monotonicity, the
translated slice trace formula, ordered prefix/slice intersection, prefix vertex
membership, slice-to-prefix containment, slice vertex interval bounds, and
simplicity/grid-edge validity for a one-edge walk. `k33-adapter.inc` keeps the
specific six-index bookkeeping local. The host table selects checked comparisons
and contact lemmas; it never supplies a geometric fact without kernel proof.

`k33-obstruction-final` passed continuation/fresh/reuse and independent checking.
Fresh: **2,404,409 exported / 4,339,551 generated / 24,367,678 bytes**.
Final application from the completed adapter: **1,986 / 3,327 / 25,714**.
Reuse: **4 / 6 / 40**. The separate `k33-completion-cost` run measures all new
finite-boundary preparation plus the target beyond the previous geometric-core
checkpoint: **202,924 / 337,828 / 2,662,122**. These scopes must not be conflated.

The remaining mismatch at the final application was an anonymous predicate
wrapper, not a missing mathematical argument. It is opened explicitly, and the
consumer is matched one conjunction leaf at a time. No matching-budget increase
or full normalization was needed. `logic_or_cases` diagnostics now distinguish
first guard, second guard and conclusion mismatches; alias mismatches can be
fixed locally. Kernel, axioms, checker and implementations/ were not changed.

Retain `build/proof-dev/k33-obstruction-final/grid-k33-obstruction-theory.umd`
and its report. Small failed-trial logs remain; reproducible intermediate
`.umd`/`.ump` files have been pruned. Arbitrary continuous JCT and the unused
alternative `polygon-crossing-obstruction` remain unproved.

The final cleaned-builder run is `build/proof-dev/k33-verified/report.json`.
It repeats continuation/fresh/reuse and independent checking. The builder now
skips unused cycle-witness definitions in the connected-obstruction/premise
modes; challenge semantics and exported steps/bytes are unchanged. Fresh
construction records 4,339,764 generated calls. All 852 definition-only challenge
checks pass, including absence of extra axioms, repeat-load identity, streams,
printing without warnings and universe guards. The source index/module tests,
K3,3 report regression and 188 guarded/FOL checks also pass. Keep the state in
`k33-verified`; the earlier duplicate completion states were pruned.

## Arc analysis and conditional enclosure consumers (2026-11-16)

This does **not** complete arc nonseparation. `arc-grid-enclosure` and both
unconditional arc-complement targets remain unavailable. See ArcComplement.md
for the finite geometric gap and the reference audit.

| Sequential continuation from K3,3 | Exported steps | Generated calls | Bytes |
|---|---:|---:|---:|
| arc-compact | 91 | 136 | 1,152 |
| arc-uniform | 44,718 | 60,427 | 580,383 |
| arc-inverse-continuous | 22,191 | 29,714 | 285,725 |
| arc-compact-avoidance | 17,338 | 24,085 | 223,110 |
| injective-curve-disjoint-images | 3,830 | 5,577 | 48,284 |
| arc-compact-subsets-separated | 2,620 | 3,729 | 32,284 |
| interval-contained | 1,530 | 2,289 | 18,633 |
| separated-intervals-disjoint | 1,757 | 2,493 | 21,828 |
| arc-separated-subintervals | 862 | 1,139 | 10,982 |
| arc-two-point-clearance | 10,755 | 14,472 | 135,598 |
| grid-enclosure-avoiding-path | 5,329 | 7,599 | 67,387 |
| enclosures-complement-connected | 5,554 | 7,136 | 69,321 |

All twelve proofs passed fresh-axiom construction, continuation, reuse and
independent checking in `build/proof-dev/arc-final/report.json`. Every saved
result reused in four exported steps (40 bytes). The continuation total includes
newly demanded shared preparation. Fresh scope caught a preparation-order error
in interval membership, fixed by loading its real prerequisites before folds.

The source registry, isolated module builds, all 867 definition-only challenge
builds/streams/prints, and the negative tests for the three unfinished arc
targets passed. No kernel, axiom or independent-checker changes were made.

## Arc finite surgery and active exterior contract — 2026-11-16

Arc nonseparation and accessibility remain incomplete. Added checked polygon
parity classification and three-cycle joining, with a branching-graph cycle
existence theorem sharing the old degree-two maximal-path implementation.
The latter gives an unspecified cycle; surrounding-cycle extraction remains
unproved and is explicitly retained in the obligation ledger.

The active arc consumer now asks for an open connected avoiding set, avoiding
the extra obligation of constructing the whole union's outer polygon.
`arc-point-accessible` records access to the prescribed parameter, with exact
singleton intersection and endpoints. It has no proof builder yet.

All seven new laws pass fresh/continuation/reuse and independent checks;
`grid-edge-cycle-contained` also passes fresh regression after the refactor.
Continuation costs, excluding that existing theorem's four-step reuse:
30,370 exported steps, 42,720 generated calls, 385,527 bytes.
Reports are `build/proof-dev/arc-surgery-verified/report.json`,
`build/proof-dev/arc-finite-verified/report.json`, and
`build/proof-dev/arc-consumer-final/report.json`.
The final retained state is the consumer run's `open-avoiding-set-path-theory.umd`.

The source index and fresh checks helped catch two concrete expression issues:
prepare unary signatures before opening operator folds, and do not identify an
arbitrary pair-valued parameter with its projection pair without a theorem.
The current friction is mathematical coverage of finite surrounding cycles,
not compilation, theorem-slot management, or an unavailable checker operation.

## Reference accessibility scope and finite splicing (2026-11-16)

The active access obligation now follows HOL Light `jordan_curve_access`:
a separated outside point reaches a prescribed interior point of a chosen
boundary subarc, with boundary contact confined to that subarc and no departure
from the boundary after first contact. The stronger exact-single-contact
`arc-point-accessible` remains encoded and unavailable, but is deferred.
The dependency ledger no longer calls for a shrinking-neighborhood limit.
The actual new target is also unavailable; the negative test checks it.

The reference's `segment_end_trans` is covered in the walk representation by
`walk-simple-splice`, retaining arbitrary edge predicates, endpoints, and
containment in the original two traces, without requiring their disjointness.
It reuses concatenation and the already proved minimal-length loop erasure.
It permits zero-length results when the outer endpoints coincide.

| Mode | Exported | Generated | Certificate bytes |
|---|---:|---:|---:|
| Continuation from arc-consumer-final | 22,112 | 33,978 | 284,236 |
| Fresh from one-universe axioms | 686,099 | 1,204,610 | 6,895,208 |
| Saved result reuse | 4 | 6 | 40 |

Continuation generated calls: 31,477 named prerequisites, 2,495 target, 6
outside. These are not costs of a completed nonseparation/accessibility proof.
Report: `build/proof-dev/arc-reference-splice/report.json`.
All three certificates passed the independent checker.

The existing arbitrary-edge loop-erasure interface avoided a second finite
minimality proof, and the scoped binder interface worked without normalization
failures. The main remaining work is mathematical: surrounding-cycle extraction
and the finite chain argument, followed by the analytic construction. More
printer/matcher tooling would not discharge those missing arguments.

## Two-vertex connectivity groundwork (2026-11-16)

This batch does **not** finish simple-arc nonseparation or accessibility. It
establishes the vertex-deletion invariant and connects it to the existing
cycle library. The surrounding-cycle theorem is now encoded separately and
is explicitly unavailable. Ear extraction, interior-edge pruning, the
minimality argument, chain non-trapping, and the analytic/accessibility
constructions remain missing.

| Continuation theorem | Exported | Generated | Bytes |
|---|---:|---:|---:|
| grid-avoiding-joined-reflexive | 2,192 | 2,994 | 27,522 |
| grid-avoiding-joined-transitive | 4,383 | 5,753 | 56,048 |
| grid-avoiding-joined-monotone | 5,210 | 6,903 | 65,673 |
| grid-family-vertex-union | 2,760 | 4,276 | 34,037 |
| grid-two-connected-union | 13,528 | 20,359 | 176,449 |
| grid-avoiding-joined-first | 5,357 | 7,353 | 67,040 |
| grid-two-connected-no-leaves | 12,393 | 16,946 | 160,214 |
| grid-two-connected-cycle | 2,283 | 3,416 | 28,470 |

All eight passed continuation, fresh-from-axioms, saved-result reuse, and
independent checking in `build/proof-dev/arc-two-connected-verified/report.json`.
The input was `arc-reference-splice/walk-simple-splice-theory.umd`.
These totals include prerequisite preparation; report `named_costs` separates
that work. They are not the cost of completed arc nonseparation.

A fresh construction exposed a zero-walk vertex-image proof that depended on
whether the unary law had already been prepared. The proof now starts from
the actual challenge application and explicitly matches the walk before its
projection. The fresh combined two-connected-cycle proof exercises this order.
Local trace/ambient folds also removed accidental unfolding in the transitive
path adapter (372,343 → 4,383 exported steps). The existing simple-splicing
lemma avoided a second loop-erasure proof. Remaining friction is missing
mathematical arguments, not an unavailable kernel operation or tool.


## 2026-11-16 — repairs from the arc-proof audit

The theta consumer previously rejected a legitimate single-edge ear. Six checked
results now admit nonempty arms without refining the grid or changing the old
K3,3 statement. Two simple arms with endpoint-only intersection cannot both be
one edge: their common midpoint would violate the intersection hypothesis.
Select the longer arm to use the existing two-arm polygon constructor; retain
exact trace and edge-set equations throughout. The general theta proof uses
edge zero for its interior point. The old length-two route retains edge one.

A separate genuine gap was using finite minima for continuous contact sets.
`closed-real-minimum-exists` takes the supremum of the real lower bounds of a
nonempty closed lower-bounded real set. If the supremum were outside the set,
a disjoint ball would give a strictly larger lower bound. The choice wrapper
and compact-interval specialization are then small applications. No finiteness
assumption is introduced on the contact set.

| New theorem | Exported steps | Generated steps | Bytes |
|---|---:|---:|---:|
| one-step-walk-trace | 4,802 | 6,978 | 59,614 |
| nonempty-grid-arms-length | 11,305 | 15,761 | 143,735 |
| nonempty-grid-arms-polygon | 16,386 | 23,103 | 209,406 |
| nonempty-three-arcs-grid-polygons | 9,753 | 13,166 | 123,492 |
| nonempty-three-arcs-grid-separators | 16,161 | 22,027 | 204,532 |
| nonempty-three-arcs-grid-separation | 31,023 | 44,118 | 400,379 |
| closed-real-minimum-exists | 12,143 | 16,191 | 156,201 |
| closed-real-minimum | 29 | 53 | 362 |
| compact-interval-minimum | 2,745 | 3,690 | 33,999 |
| Total incremental preparation | 104,347 | 145,087 | 1,331,720 |

These are sequential continuation costs, beginning at the two-connected-cycle
checkpoint. Reports are `build/proof-dev/arc-nonempty-verified/report.json` and
`build/proof-dev/arc-closed-minimum-verified-2/report.json`. Every result passed
continuation, fresh construction, reuse, and independent checking; reuse uses
four exported steps. The subsequent `arc-interface-regression-final` checks the
new theta theorem and old K3,3 route with the final shared implementation.
Fresh old K3,3 remains exactly **2,404,409 exported steps / 24,367,678 bytes**.

Statement tests check the weaker nonempty-arm hypotheses and absence of a
finite-set premise for compact interval minima. The definitions suite checks
896 challenges. Source-index/module tests and obligation-ledger tests passed;
the arc regressions still reject the unavailable final targets without writing
certificates. The ledger connects the repaired interfaces to their consumers,
but still lists ear extraction, pruning, chain surgery, filled-block coverage,
and continuous subarc/contact construction as unproved.

Proof infrastructure avoided low-level set unfolding. Two mistakes during
construction were caught by the checker pipeline: treating opaque projections
as defined folds, and requesting generic ite propagation for upair. The repairs
use existing normalized projection and object-congruence laws. Keeping both old
and nonempty theta modes in one builder preserves the original certificate cost.
No kernel, axioms, checker, implementations, or Mathematics.md changes were made.

## 2026-11-16: chain surgery and minimum (2.6 remains incomplete)

The exact chain non-trapping challenge is now encoded, including N=0 and
non-neighbor **closed-support** disjointness. It has no callback. The
finite-union induction, minimal-span selection, and exclusive-run/separated-
bridge construction remain explicit contract-only obligations in `arc-plan.json`.

The new checked portion starts from the retained 2.5 theory:

| Result | Exported steps | Generated calls | Bytes | Generation/export/save CPU s |
|---|---:|---:|---:|---:|
| `three-cycle-trapped-cover` | 9,532 | 13,168 | 122,195 | 0.490 |
| `grid-cycle-bridge-decrease` | 18,240 | 24,544 | 234,148 | 0.782 |
| `grid-trapping-cycle-minimum` | 6,507 | 8,715 | 82,480 | 0.542 |
| Sequential total | 34,279 | 46,427 | 438,823 | 1.814 |

Report: `build/proof-dev/arc-chain-surgery-final/report.json`. All three passed
continuation, fresh-from-axioms, reuse and independent checking. Reuse exports
four steps. The bridge decrease includes 7,072 generated prerequisite calls;
the remaining 17,466 target calls plus six outside calls complete its total.
The minimum builder includes 242 prerequisite calls and 8,467 target calls.
These are single-run times, not stable benchmarks.

The reusable cardinal result `finite-difference-decrease` was also checked from
finitary axioms in `build/proof-dev/arc-chain-cardinal-final/report.json`:
389,081 exported steps, including the entire prerequisite cardinal library.
It had cost 5,001 exported / 7,078 generated in the initial continuation trial.

An omitted `gridCrosscutC` fold in the selected witness caused the first
successful bridge-decrease trial to generate 4,887,089 calls and export
1,616,827 steps. Keeping the operation folded, with its existing proved context
law, reduced these to the figures above. No new normalization rule or axiom was
needed. Phase profiles now separate marked selection, containment, trapped
selection, strict decrease and final witness construction.

Fresh checking also caught cardinal prerequisites being built under the outer
cardinal builder's fold scopes. Moving their preparation into the normal
preparation phase fixed it; the new finite lemma passes without universes.
Statement tests check binder placement, the exact decrease expression, and the
absence of a supplied crosscut/minimum in the final chain premise. The registry
test now recognizes multiline formatted declarations. Trial dumps/certificates
are pruned; reports and the current continuation state are retained.

This is partial progress on 2.6, not a proof of chain non-trapping, simple-arc
nonseparation, or accessibility. Token usage is unmeasured.


## 2026-11-16 — Complete milestone 2.6: finite chain non-trapping

The original `grid-chain-nontrapping` challenge is proved. This finishes the
finite combinatorial theorem, not the analytic construction of an arc
neighborhood chain. No kernel, axiom, or checker changes were needed.

The completed argument uses three-family gluing and a prefix induction,
replacing the proposed span minimization/maximal-run detour. Reachability after
deleting two marks supplies Boolean labels. Cyclic parity forces the middle
family to meet both classes; its connectivity supplies the separated bridge.
Minimum outside-edge cardinality and checked cycle surgery finish gluing.
The induction carries prefix connectivity and exteriority together, permitting
an empty left prefix at its first step.

All results below passed continuation, fresh construction, saved-result reuse
and independent checking. Costs are incremental in this displayed order from
the earlier surgery/minimum checkpoint; inclusive preparation is not summed.

| Result | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| `simple-grid-closing-polygon` | 3,935 | 6,082 | 49,708 |
| `grid-cycle-two-edge-cut` | 14,878 | 19,932 | 189,471 |
| `polygon-cut-parity` | 13,293 | 26,110 | 170,002 |
| `grid-cycle-single-cut-impossible` | 7,729 | 11,377 | 97,756 |
| `grid-edge-label-congruence` | 1,971 | 3,357 | 24,525 |
| `grid-joined-class-transport` | 2,579 | 4,096 | 32,322 |
| `grid-cycle-separator-contacts` | 31,472 | 55,491 | 412,240 |
| `grid-two-connected-joined` | 11,245 | 15,074 | 145,331 |
| `grid-cycle-separated-bridge` | 12,597 | 18,539 | 161,938 |
| `grid-two-connected-shared-edge` | 3,806 | 6,195 | 47,433 |
| `grid-three-family-nontrapping` | 21,308 | 29,609 | 274,571 |
| `grid-chain-nontrapping` | 22,365 | 33,024 | 285,525 |
| **Total** | **147,178** | **228,886** | **1,890,822** |

The final induction alone takes 22,365 exported steps; the complete fresh
certificate from one-universe axioms takes 2,674,357 steps / 27,123,013 bytes
(4,909,566 generated calls, including its full mathematics library). The earlier
surgery/minimum package added 34,279 exported steps, so sequential library
construction for all of 2.6 adds 181,457. Each saved-result reuse exports four
steps. Report: `build/proof-dev/arc-chain-verified/report.json`.

The useful tools were incremental continuation, fresh/reuse verification,
proof search, and structural mismatch diagnostics. Concrete friction involved
raw/applied projections, `natSucc` versus ordinal `succ`, and the shared term
`graphApply(p1,0)` also having the folded name `walkStartC`. The induction
explicitly opens that irrelevant walk alias while keeping its actual family
and state definitions folded. Indexed edges stay folded during quantifier
evaluation; their trace-to-axis conversion is explicit. No matching budget
increase or global normalization was needed. Temporary test states are pruned;
small reports and the final continuation state are retained. Token usage is
unmeasured (no external counter supplied).


## 2026-11-16 — Finite uniform grids (arc milestone 2.7)

Completed the twelve-law finite axis package, starting from the checked 2.6
chain state. Axes have an affine origin, avoiding signed-index enumeration and
a global floor operation. The Archimedean theorem supplies a natural upper
bound; finite-sequence crossing supplies half-open brackets. Natural successor
and real-order compatibility are proved once through the rational/integer
embeddings. Positivity gives order reflection; this proves that adjacent natural
indices are neighboring axis coordinates and that nearby brackets differ by
at most one.

| Result | Exported steps | Generated calls | Bytes |
|---|---:|---:|---:|
| `uniform-coordinate-successor` | 5,633 | 8,470 | 71,416 |
| `uniform-coordinate-order` | 4,194 | 8,861 | 52,897 |
| `uniform-axis-finite` | 3,149 | 4,655 | 38,810 |
| `uniform-axis-member` | 1,038 | 1,599 | 12,657 |
| `uniform-axis-next` | 5,180 | 8,820 | 66,482 |
| `uniform-axis-bracket` | 4,888 | 7,165 | 61,689 |
| `uniform-axis-size-bound` | 4,902 | 8,118 | 61,465 |
| `uniform-bracket-close` | 2,015 | 2,468 | 25,710 |
| `uniform-grid-padding` | 1,043 | 10,547 | 13,773 |
| `uniform-grid-cover` | 4,971 | 6,446 | 63,157 |
| `uniform-coordinate-four-steps` | 1,185 | 1,671 | 15,053 |
| `uniform-grid-interior-indices` | 2,792 | 3,498 | 36,125 |
| **Total** | **40,990** | **72,318** | **519,234** |

These are sequential incremental costs, including new arithmetic preparation.
Fresh certificates include the prerequisite set/number/topology libraries;
for example the final interior-index result exports 914,142 steps / 9,221,701
bytes from bare one-universe axioms. Every saved-result reuse takes four steps.
Report: `build/proof-dev/arc-uniform-grid-final/report.json`.

Fresh verification caught missing prerequisite preparation outside fold scopes
and reliance on an already registered successor unary law. Explicit preparation
fixed both. Restricting preparation to actual consumers reduced the fresh
finite-bracket generation from 824,022 to 319,415 calls; its exported size stayed
about 89k (most of those exports are reusable prerequisite proofs). This was
initialization work, not a change in the mathematical argument.

The useful tools were theorem search (finding finite-real-crossing), structural
mismatch diagnostics, and fresh/continuation/reuse checks. Raw versus applied
projections still require explicit alignment at interface boundaries. The new
code uses the existing field operations and finite graph interface, never
unfolding real numbers into cuts for geometric reasoning. No kernel, axioms,
checker, or Mathematics.md changes were made. Token usage is unmeasured.

The four standalone real embedding/order bridge laws also passed all three
modes in `build/proof-dev/arc-grid-natural-final/report.json`. Fresh checking
of `real-natural` additionally required registering the rational set as
context-constant before its local folds. That independent check prevents the
unused embedding convenience lemma from relying on the larger grid state.
Superseded trial dumps/certificates (855 MiB) were removed; reports and logs
remain. The workspace is about 2.5 GiB.

## 2026-11-16 — 2.8 completed: constructed thick sample blocks

The earlier 16 cell/block and one-dimensional window results are now connected
to the padded finite grid through 15 checked results in `sample-grid.c`.
`sample-grid-block` selects its own bracket indices and proves two-connectivity,
filled h-ball coverage and the 2h bound on edge support. `sample-grid-overlap`
proves nonempty intersection of the actual elementary-edge families whenever
the samples are less than one mesh apart. Both points use the same automatically
constructed axes. The only sample premises are a positive real mesh and
membership in the bounding rectangle.

The overlap proof chooses the larger bracket index on each axis. The close-index
bounds show that its interval is the middle or last interval in both windows.
The common cell then supplies an actual shared side. This avoids 81 cell-pair
comparisons and leaves reusable core-cell containment/validity laws. The metric
proof separately identifies an indexed window with a three-step affine window,
then uses the sup-metric coordinate characterization. The common `SGSample` view
obtains and retains the brackets and index facts once per sample.

| Incremental group, after preceding groups | Exported steps | Generated calls | Bytes |
|---|---:|---:|---:|
| Indexed windows, common-cell and plane metric interfaces (first 12) | 35,422 | 50,912 | 454,501 |
| Automatic bracket selection | 6,283 | 8,485 | 79,716 |
| Final block properties | 7,754 | 10,926 | 99,161 |
| Final close-sample overlap | 2,594 | 3,997 | 34,342 |
| New work beyond the earlier 2.8 checkpoint | 52,053 | 74,320 | 667,720 |
| Entire 2.8 after 2.7, including the earlier 16 results | 129,432 | 187,524 | 1,660,891 |

The 15-result continuation sequence used about 9 CPU seconds in the initial
verified run, including export and saving theory states. This is not a timing
of just the final proof. Fresh standalone certificates include the prerequisite
library: 1,682,033 steps / 17,017,014 bytes for block properties, and 1,245,772 /
12,588,586 for overlap. Reusing any saved theorem exports four steps.

Final report: `build/proof-dev/sample-grid-final/report.json`. All 15 passed
continuation, fresh construction, reuse and independent certificate checking.
The previous 16 passed the same checks in `arc-block-verified` and
`arc-window-final`. Definition checks cover all 990 Jordan challenges, including
explicit assertions that the final sample consumers assume no overlap witness.
The module registry, source index, obligation-plan tests and sample-grid package
regression passed. Final retained state is
`build/proof-dev/sample-grid-final/sample-grid-overlap-theory.umd`.

Friction was confined to expression interfaces: a folded definition can share
its root node with its body, so opening a definition alone does not necessarily
make a matcher see an explicit pair. Local constructor unfolds and checked
projection equations resolved this. Object congruence was needed when moving
real sums, whose definitions contain binders. The full definition test caught
four unused middle-coordinate nodes in the filled-block-only constructor; it
now allocates only the extreme coordinates. Unneeded overlap preparation was
removed from the geometry builder, saving 29,700 generated calls in its fresh
build. No normalization budgets, kernel, axioms or independent checker changed.

2.8 is complete; 2.9 must still construct the arc-wide chain and establish its
separation and exterior conditions. The full arc nonseparation/accessibility
challenges remain unavailable. Trial dumps/certificates were pruned; small logs
and reports remain. Token usage is unmeasured.

## Archived continuation through arc milestone 2.10 (2026-11-18)


Updated 2026-11-18. **Arc milestone 2.10 is complete:** a simple arc does not
separate the plane. Grid Jordan and grid K3,3 remain proved; accessibility and
the full arbitrary-curve Jordan theorem remain unproved.

## Completed 2.10 — simple-arc nonseparation

`arc-exterior-witness`, `arc-complement-path-joined`, and
`arc-complement-connected` now have checked proofs with their original
hypotheses. No neighborhood, enclosure, or path witness is assumed.
The witness proof consumes the chain constructed in 2.9, applies finite-chain
nontrapping, selects the unique unbounded component of the compact grid support,
and uses exterior monotonicity plus filled coverage to exclude the arc.

New reusable results: `compact-finite-union` and `grid-family-support-compact`.
See [the contracts](Interfaces.md#arc-nonseparation-210) and
[the integration proof](arc-exterior.c). Compact finite union specializes the
existing set-theoretic finite-union closure theorem.

All five results passed **continuation, fresh, saved-result reuse, and independent
checking**. The 1,031 definition-only challenges and module-isolation tests pass.
The nonseparation regression also verifies that the still-unproved accessibility
challenges remain unavailable. No kernel, axiom, or checker changes.

Report: `build/proof-dev/arc-nonseparation-final/report.json`.
Current continuation: `build/proof-dev/arc-nonseparation-current-binary/arc-complement-connected-theory.umd`.
After simplifying the completed theorem dispatchers for source-index discovery,
the final theorem was rechecked in all three modes with the current binary;
report: `build/proof-dev/arc-nonseparation-current-binary/report.json`.
Its fresh certificate has the same step count and byte size as the batch below.
Use `python3 tools/proof-dev.py latest topology` if retention later retires it.

The measurement below starts at a freshly rebuilt **2.9** theory. That theory
contains sampled geometry but does **not** contain the finite-chain nontrapping
proof. Consequently the exterior-witness row rebuilds substantial already-proved
geometry, including ears, surrounding cycles and chain induction. It is not a
million-step cost for the new assembly.

| Result | Exported steps | Generated calls | Own target calls |
|---|---:|---:|---:|
| `compact-finite-union` | 3,202 | 4,370 | 4,364 |
| `grid-family-support-compact` | 3,887 | 5,188 | 5,106 |
| `arc-exterior-witness` | 1,032,134 | 1,708,118 | 18,544 |
| `arc-complement-path-joined` | 2,009 | 2,862 | 531 |
| `arc-complement-connected` | 2,299 | 3,482 | 3,476 |

Sequential total: **1,043,531 exported / 1,724,020 generated / 13,707,787 bytes**,
8.98 s generation wall time for these five commands. Generated calls partition
into **32,021 target**, **1,691,969 named preparation**, and **30 outside**.
The new exterior assembly owns 18,544 calls; its named preparation is 1,689,568.
A separate run with more geometry already loaded exported 17,962 steps for that
assembly (68,514 generated, including 48,618 named preparation); different input
states make this contextual evidence, not an optimization comparison.

The final standalone connectedness certificate from one-universe axioms has
**3,209,861 steps / 32,602,611 bytes**, generated in 5,838,604 calls (3.04 s in the
recorded run). Reusing any of the five saved results exports four steps.

```sh
python3 tests/test-jordan-arcs.py --package nonseparation \
  --report build/proof-dev/arc-nonseparation-final
python3 tools/proof-plan.py prover/jordan/arc-plan.json \
  --report build/proof-dev/arc-nonseparation-final
# Rebuild all prerequisites if starting from bare axioms:
python3 tools/proof-dev.py topology arc-complement-connected \
  --state build/proof-dev/bare-walk-core-verify/base.umd \
  --base build/proof-dev/bare-walk-core-verify/base.umd \
  --mode verify --profile
```

**Next: 2.11, restrict and reparametrize simple arcs**, as specified in
[ArcMilestones.md](ArcMilestones.md). Then complementary boundary arcs (2.12),
first-contact restriction (2.13), and reference accessibility (2.14).
Do not mistake nonseparation for accessibility or the full Jordan theorem.

Workflow: prepared component and chain interfaces made the final assembly direct.
Fresh verification exposed no additional mathematical gap. An old connectedness
wrapper unfolded `pathJoinedC` inside a quantifier (888,049 calls before failure).
Folding that predicate fixes matching and reduces the successful wrapper to
3,482 generated / 2,299 exported calls. Reuse library predicates under binders
rather than opening path witnesses. This is documented in the interface above.
The retention policy keeps current checkpoints and compact reports; the temporary
comparison-baseline pin has been removed after verification. Token use unmeasured.

## Historical continuation notes through 2.9

The notes below predate 2.10. Their “next” labels and saved dump paths are
historical; use the current next milestone and checkpoint above.

## Completed 2.9 — arc neighborhood chains (2026-11-18)

**`arc-neighborhood-chain` is proved**, with no supplied neighborhood witness.
For any simple arc and any two points outside its image, it constructs
`((last index, family graph), grid)` satisfying `arcNeighborhoodChainC`:
two-connected families, adjacent common edges, disjoint non-neighbor supports,
both points exterior to each family and adjacent union, and filled coverage
of the entire arc. Coverage excludes the exterior; it does not put the arc
in the union of grid edges.

Implementation: [neighborhood-chain.c](neighborhood-chain.c). Its coarse cells
use affine reparametrizations and the checked `curveGridFamilyC` sampler, with
independently chosen fine counts on one common finite grid. Endpoints are
included. The selected radii satisfy `4*epsilon <= rho`, `2*h <= epsilon`,
and `4*h < eta`; the paired-support enclosure fits inside the clearance.
See [the interfaces](Interfaces.md#sampled-curve-families-and-arc-chains-29)
and [the mathematical argument](ArcAudit.md#3-analytic-construction-what-must-actually-be-built).

Verification: continuation, fresh construction from one-universe axioms,
saved-result reuse, and independent checking all pass.

| Run | Exported steps | Generated calls | Bytes |
|---|---:|---:|---:|
| From prepared geometry | 70,947 | 155,190 | 927,164 |
| Fresh, including all prerequisites | 2,154,948 | 3,861,937 | 21,824,843 |
| Reuse | 4 | 6 | 40 |

The continuation includes 48,826 generated calls in named prerequisites,
106,358 in the target, and 6 outside. Generation took 1.73 s (one run).
Inclusive assembly scopes: choices 11,466; connectivity 8,491; overlap 19,384;
non-neighbor separation 16,631; exteriority 42,818; coverage 9,234.
These scope counts include their called recipes and must not be added to
prerequisite totals as a separate cost partition.

Report: `build/proof-dev/arc-neighborhood-final-verify/report.json`.
**Checked continuation state (may later be retired by retention):**
`build/proof-dev/arc-neighborhood-final-verify/arc-neighborhood-chain-theory.umd`.
Base: `build/proof-dev/bare-walk-core-verify/base.umd`.
Use `python3 tools/proof-dev.py latest topology` for the latest retained state.
Historical reports keep their counters and hashes when artifacts are retired.

```sh
python3 tests/test-jordan-arcs.py --package neighborhood \
  --report build/proof-dev/arc-neighborhood-final-verify
# Independent reproduction, rebuilding all missing prerequisites:
python3 tools/proof-dev.py topology arc-neighborhood-chain \
  --state build/proof-dev/bare-walk-core-verify/base.umd \
  --base build/proof-dev/bare-walk-core-verify/base.umd \
  --mode verify --profile --output build/proof-dev/arc-neighborhood-recheck
```

**Next: 2.10.** Apply `grid-chain-nontrapping` to this witness, obtain the
full union's open connected exterior, and use `exterior-antitone` plus filled
coverage to show that it avoids the arc. Finish `arc-exterior-witness`,
`arc-complement-path-joined`, and `arc-complement-connected`. These are still
unproved, as are accessibility and the full continuous Jordan theorem.

Workflow: separate sampler contracts and the `ACPiece` view kept the final proof
at the level of intervals, images, neighborhoods and finite families. Remaining
integration friction was folded context handling: set intersection/disjointness
must stay folded during binder congruence, and explicit guard extraction cannot
replace definitional alignment. Fresh verification passed on the first run of
the completed proof. No kernel or axiom changes were needed.

The historical migration and earlier milestone notes below predate completion
of 2.9. Their older continuation dumps may have been pruned; use the state above.

## Vertex-list migration — checked through the current mathematical boundary

Walks are **bare nonempty vertex lists**. A zero-edge walk is `[a]`;
`walkLength(w) = bigunion(listLength(w))`. Index with `graphApply(w,i)`.
`zeroWalkC` uses `list_singleton`, `appendWalkC` uses `listSnoc`, and prefixes
are actual lists `sliceWalk(w,(0,n))`. Endpoint tuples and generic finite
sequence `(count,function)` records remain pairs.

**105 named migration targets pass continuation, fresh construction, saved-result
reuse, and independent checking.** Their dependencies include the grid Jordan
and K3,3 proofs, both directions of the edge-set/walk bridge, loop deletion and
simple reduction, ears, surrounding polygons, finite-chain nontrapping, and the
sampled-grid block/overlap results. All **991 definition-only challenges** pass
construction/reuse/stream tests, including checks for the new list representation.
The separate list library remains finitary; geometric prerequisites use one
universe as before. This is a representation migration, not new progress toward
nonseparation of arbitrary continuous arcs.

Fresh full certificates, including mathematical prerequisites:

| Target | Exported steps | Generated calls | Bytes |
|---|---:|---:|---:|
| Grid Jordan | 1,986,096 | 3,624,546 | 20,120,655 |
| Grid K3,3 | 2,417,121 | 4,363,957 | 24,503,110 |
| Surrounding polygon | 2,656,629 | 4,809,851 | 26,938,906 |
| Finite-chain nontrapping | 2,694,997 | 4,970,902 | 27,339,544 |
| Sample grid block | 1,708,470 | 3,117,893 | 17,288,603 |
| Sample grid overlap | 1,286,686 | 2,265,451 | 13,003,207 |

Latest checked continuation state:
`build/proof-dev/list-sample-verify2/sample-grid-overlap-theory.umd`.
Base: `build/proof-dev/bare-walk-core-verify/base.umd`.
Saved-result replay takes four exported steps.

Reports under `build/proof-dev/` (some earlier reports stop at a subsequently
fixed next target; the successful entries remain valid):

- Core39: `bare-walk-core-verify{,3,4}/report.json`.
- Prefixes/simple transforms/polygon curves26: `list-prefix-verify{,2}`,
  `list-consumers-verify`, `list-polygon-verify`.
- Grid parity/Jordan19: `list-grid-verify`, `list-grid-verify3`.
- Edge count/support/K3,3 six: `list-edge-count`, `list-k33-verify`.
- Reverse traversal six: `list-traversal-verify`, `list-traversal-verify2`.
- Loop deletion/reduction three: `list-loops-verify`.
- Ear/short arm two: `list-ears-verify`, `list-surrounding-verify`.
- Surrounding polygon: `list-final-verify7`; finite chain: `list-chain-verify6`.
- Sample blocks/overlap: `list-sample-verify2`.

```sh
python3 tools/proof-dev.py topology grid-chain-nontrapping sample-grid-block sample-grid-overlap \
  --mode verify --profile \
  --state build/proof-dev/list-sample-verify2/sample-grid-overlap-theory.umd \
  --base build/proof-dev/bare-walk-core-verify/base.umd \
  --output build/proof-dev/list-migration-repeat
```

Reusable interfaces live in `prover/topology/walk-lists.c` and
[Interfaces.md](Interfaces.md#vertex-list-walks-and-prefixes). The structural
law is a theorem about lists, not an identification with the old record.
`edge-walk-length` supplies the unconditional two-vertex count. Append/count
laws avoid unfolding graph construction in geometric consumers.

The final integration exposed two recurring issues: opaque `walkStartC` aliases
at raw graph-application interfaces, and rebased selection predicates. Open the
endpoint alias only at that boundary; `fol_equal` now compares selections via
membership at a bound element, without assuming pair eta. A regression in
`test-fol` checks that behavior. Fresh checks also caught arithmetic aliases
created before unary laws; positive-part and natural multiplication regression
challenges pass all modes (`list-arithmetic-regression/report.json`).

The grid/Jordan definitions and theorem metadata use the v2 epoch, as do the
rectilinear definitions. Rebuild historical v1 geometric dumps. Trial dumps and
certificates are pruned; small reports/logs remain. Older measurements below
are historical; use the table above for the migrated representation.

**Historical migration frontier: 2.9, now completed above.** See [ArcMilestones.md](ArcMilestones.md). No remaining
walk-record conversion blocks that work. Nonseparation and accessibility remain
unproved.

## Completed 2.8 — thick sample blocks

**Milestones 2.1–2.8 are complete and independently checked.** Given a positive
real mesh h and a sample p in a closed bounding rectangle, the construction
chooses half-open brackets on the common padded finite axes and builds the full
3×3 cell block. No connectivity, bracket, or overlap witness is assumed.

The two public consumers are:

- `sample-grid-block`: the constructed edge family is two-connected, its filled
  rectangle contains the open h-ball about p, and every point of its edge support
  has distance at most h+h from p.
- `sample-grid-overlap`: two admissible samples at distance less than h have a
  common elementary edge in their constructed families.

The second proof selects the larger bracket index on each axis. Each selected
interval is the middle or last interval of both blocks, so the resulting common
cell supplies a common side. It does not compare every pair of cells or equate
edge support with filled coverage.

Code: `definitions/jordan/sample-grid.c`, `prover/jordan/sample-grid.c`, and the
preceding `sample-blocks.c` modules. See the
[exact consumer layouts](Interfaces.md#thick-sample-blocks-28).
Retained continuation state:
`build/proof-dev/sample-grid-final/sample-grid-overlap-theory.umd`.

Verification reports:

- `build/proof-dev/arc-block-verified/report.json`: 14 cell/block results.
- `build/proof-dev/arc-window-final/report.json`: 2 coordinate estimates.
- `build/proof-dev/sample-grid-final/report.json`: 15 grid adapter, metric,
  choice and final consumer results.

Every result passed continuation, fresh construction, saved-result reuse, and
independent checking. The last 15 add **52,053 exported steps / 74,320 generated
calls / 667,720 bytes** after the earlier 2.8 checkpoint. All of 2.8 after 2.7
therefore costs **129,432 exported steps / 187,524 generated calls / 1,660,891
bytes** across the sequential library builds. These are increments beyond the
existing library, not fresh standalone certificate sizes. The final
`sample-grid-block` fresh certificate has 1,682,033 steps / 17,017,014 bytes;
`sample-grid-overlap` has 1,245,772 / 12,588,586. Reuse is four steps each.

```sh
python3 tests/test-jordan-arcs.py --package sample-grid --report build/proof-dev/sample-grid-final
python3 tools/proof-plan.py prover/jordan/arc-plan.json --report build/proof-dev/sample-grid-final
```

**Historical next step at completion of 2.8: 2.9 (now complete).**
Use clearance and uniform/inverse continuity to choose subdivisions and the mesh,
then union these blocks into coarse families and establish the full 2.6 interface.
Filled coverage still has to be connected to exterior exclusion. Nonseparation
and accessibility are not yet proved.

Workflow observations: the separately checked metric-window and common-cell
interfaces made final assembly small (7,754 and 2,594 exported steps with helpers
loaded). The shared sample view reuses selected brackets and their bounds.
Remaining friction was local representation matching (packed records versus
projections, and folded definitions sharing their body node); explicit small
constructor conversions resolved it without unfolding real arithmetic or
increasing matching budgets. No kernel, axioms, checker, or Mathematics.md changes.

## Arc nonseparation and accessibility (incomplete)

**Milestones 2.1–2.7 are complete and independently checked (2026-11-16).**
The finite uniform-grid constructor now supplies positive-mesh axes around any
bounded real interval, half-open bracketing (including mesh-line points),
neighboring-coordinate laws, close-bracket index bounds, and four spare index
positions on both sides. The axes are affine progressions `a+k*h`, rather than
requiring zero alignment. Apply the axis constructor to each coordinate for a
plane grid. See [consumer layouts](Interfaces.md#finite-uniform-grids).

All twelve grid results passed continuation, fresh construction, saved-result
reuse, and independent checking. The incremental package from the 2.6 state is
**40,990 exported steps / 72,318 generated calls / 519,234 bytes**, including
new natural-to-real arithmetic preparation. Reuse is four exported steps each.
Report: `build/proof-dev/arc-uniform-grid-final/report.json`.
The four standalone real arithmetic bridges were also checked in all modes
in `build/proof-dev/arc-grid-natural-final/report.json`.
Retained continuation state:
`build/proof-dev/arc-uniform-grid-final/uniform-grid-interior-indices-theory.umd`.

```sh
python3 tests/test-jordan-arcs.py --package uniform-grid --report build/proof-dev/arc-uniform-grid-final
python3 tools/proof-plan.py prover/jordan/arc-plan.json --report build/proof-dev/arc-uniform-grid-final
```

The completed finite-chain result from 2.6 remains available in this state.

The finite chain theorem `grid-chain-nontrapping` is now proved with its original
hypotheses: natural last index, two-connected families, shared neighboring
edges, disjoint closed supports of non-neighbors, and exterior membership for
neighboring unions (plus the one-family base case). No cycle, crosscut,
separated bridge, or decrease witness is assumed.

The proof first establishes three-family gluing. For L,B,R with disjoint outer
supports, minimize the number of edges outside B in a trapping cycle. Choose
one exclusive edge in L and one in R. Label vertices by reachability after
removing these marks. Cyclic parity forces B to meet both labels, so its
connectivity supplies the separated bridge. The checked marked-edge surgery
then constructs a strictly smaller trapping cycle. This replaces the former
proposed span minimization and maximal-run construction.

The final finite induction carries connectivity and exteriority of each prefix
together. Its left family is allowed to be empty, so no predecessor selection
or separate geometric induction step is needed.

2.6 report: `build/proof-dev/arc-chain-verified/report.json`.
Earlier continuation state:
`build/proof-dev/arc-chain-verified/grid-chain-nontrapping-theory.umd`.
All twelve results passed continuation, fresh construction, saved-result reuse,
and independent checking. The new work after the surgery/minimum checkpoint
costs **147,178 exported steps / 228,886 generated calls / 1,890,822 bytes**.
The final induction alone adds **22,365 / 33,024 / 285,525** respectively.
Including the earlier surgery/minimum work, milestone 2.6 adds 181,457 exported
steps in the sequential library builds. These are incremental package totals,
not the size of one dependency-pruned certificate from bare axioms.
A complete fresh build of the final theorem, including its mathematical library,
exports **2,674,357 steps / 27,123,013 bytes** (4,909,566 generated calls).

```sh
python3 tests/test-jordan-arcs.py --package chain --report build/proof-dev/arc-chain-verified
python3 tools/proof-plan.py prover/jordan/arc-plan.json --report build/proof-dev/arc-chain-verified
```

**Next is 2.9: the neighborhood chain around an arc**, with the exact bounds in
[ArcMilestones.md](ArcMilestones.md). Arc neighborhood construction,
nonseparation, and accessibility are still unproved. Follow
[ArcAudit.md](ArcAudit.md#3-analytic-construction-what-must-actually-be-built)
and [ArcComplement.md](ArcComplement.md); do not mistake the completed finite
chain theorem for the analytic construction of a chain around an arbitrary arc.

The main friction was expression interfaces: raw versus applied projections,
natural versus ordinal successor, and a shared graph-at-zero term which is also
named `walkStartC`. Explicit conversions and keeping indexed edges folded
resolved these without widening normalization budgets. Fresh/reuse checks caught
no additional preparation bugs. No kernel, axioms, or checker changes were used.

## Completed K3,3 argument

The unchanged `grid-k33-obstruction` states that a grid polygon with six ordered
attachments a<b<c<d<e<f cannot have pairwise disjoint proper crosscuts
P:a→d, Q:b→e, R:c→f. No side, separation or auxiliary-polygon hypotheses were
added to that statement.

`grid-k33-three-arcs` constructs these actual walks:

```
A = slice(w, a, c-a)
B = concat(slice(w, c, d-c), reverse(P))
C = concat(R, concat(slice(w, f, n-f),
                    concat(edge(last(w), start(w)), slice(w, 0, a))))
z = w[e]
marks = (w[b], w[d], w[f])
connections = (trace(Q), trace(slice(w,d,e-d)), trace(slice(w,e,f-e)))
```

A runs a→c and B,C run c→a. The adapter proves simplicity, grid edges,
length at least two, matching endpoints and endpoint-only intersections.
It puts the marked points in the corresponding arm interiors and z outside
all three arms. Each connection is connected, contains z and its mark, and
avoids the other two arms. The proof retains the cases a=0 and f=n, including
zero-length slices in the wrapped arm.

`three-arcs-grid-separation` supplies the separating-cycle result via the
three pairwise cycles, component containment and parity cancellation.
`three-arcs-grid-connected-obstruction` turns the three connected attachments
into a contradiction. The final K3,3 builder applies that theorem to the
adapter's checked conclusions. There is no remaining grid-K3,3 obligation.

Implementation: [k33.c](k33.c), [k33-adapter.inc](k33-adapter.inc), and
[k33-boundary.inc](k33-boundary.inc). The seven new general trace/index laws are
registered in `definitions/jordan/walks.c`; they do not assert new axioms.
They keep vertex graphs opaque and use bounded evaluation laws:

- `prefix-trace-monotone`, `slice-walk-trace-formula`;
- `simple-grid-prefix-slice-intersection`;
- `walk-prefix-vertex`, `slice-walk-prefix-containment`;
- `simple-grid-slice-vertex`, `one-edge-grid-walk`.

The final consumer is matched one conjunction leaf at a time. Its large
anonymous predicate is explicitly opened once; a whole-formula normalization
or increased matching budget is unnecessary.

## Verification and costs

`build/proof-dev/k33-verified/report.json` passed continuation, fresh
construction from axioms, saved-result reuse and the independent checker.

| Scope | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| All new finite-boundary work and final K3,3, after the previous geometric-core checkpoint | 202,924 | 337,828 | 2,662,122 |
| Final application, with the adapter already loaded | 1,986 | 3,327 | 25,714 |
| Fresh from axioms, including the complete prerequisite library | 2,404,409 | 4,339,764 | 24,367,678 |
| Reuse of the saved final theorem | 4 | 6 | 40 |

The first row starts from
`build/proof-dev/k33-geometric-core-final/simple-grid-prefix-vertex-theory.umd`.
The 1,986-step final-application measurement is recorded separately in
`build/proof-dev/k33-obstruction-final/report.json`; it is not the whole proof cost.
Fresh generation/export/state-saving used about 2.22 CPU seconds here;
the continuation measurement used 2.82 seconds, including its loaded-state work.
These are single-run observations, not a benchmark of the proof alone.

Retained continuation state:

`build/proof-dev/k33-verified/grid-k33-obstruction-theory.umd`

```sh
python3 tests/test-jordan-crosscuts.py --package theta-k33 \
  --report build/proof-dev/k33-verified
python3 tools/proof-plan.py prover/jordan/theta-plan.json \
  --report build/proof-dev/k33-verified
# Reproduce from the retained one-universe axioms:
python3 tools/proof-dev.py topology grid-k33-obstruction \
  --state build/proof-dev/grid-frame-cells-final/base.umd \
  --base build/proof-dev/grid-frame-cells-final/base.umd \
  --mode verify --profile --output build/proof-dev/k33-repeat
```

Trial dumps and certificates are pruned; small logs and reports remain.
The kernel, axioms, independent checker and implementations/ were unchanged.

## Next full-JCT consumer

Follow [Plan.md](Plan.md#remaining-route-to-the-full-jct): arc nonseparation and
accessibility, finite embedding-to-grid transfer, and the two arbitrary-curve
failure cases. The grid target uses the six-cycle/opposite-chord representation;
the continuous transfer must supply exactly that representation, including
simple edge paths and disjoint interiors. Do not assume it preserves faces or
the entire complement of a drawing.

The [walk/edge-set bridge](EdgeSets.md) remains available. Walks suit ordered
subarcs and concatenation; edge sets suit geometric supports and parity. No
face-count, Euler-characteristic or full planar-graph theory was needed here.

The main remaining workflow constraint is explicit interfaces: keep the next
consumer's whole argument visible, prepare only the facts it actually uses,
and match large conjunctions at their leaves. The new disjunction-case diagnostic
reports mismatched guards/conclusions rather than a generic failure. Token usage
is unmeasured; no external turn-wide token counter was provided.


## Arc milestone 2.11 — completed subarc constructors (2026-11-18)

`subarcC(f,(a,b))` parametrizes the restriction in either orientation. Its
endpoints, exact image, simplicity, and endpoint-deleted image are proved.
The latter uses a reusable graph/image deletion lemma, without continuity.
The proper interval of a simple closed curve is also an arc.

`wrappedSubarcC(f,(a,b))`, for a<b in [0,1), goes b -> 1=0 -> a.
When a=0 it omits the degenerate final piece. Its simplicity, endpoints f(b),f(a),
and exact image of `wrappedParameterSpan(a,b)` are proved. The parameter
collision theorem handles the only failure of injectivity on the closed unit
interval: the seam pair (0,1). Existing reversal and concatenation theorems do
the geometric assembly; no new axioms or additional enclosure hypotheses.

**All ten results pass continuation, fresh construction, saved-result reuse,
and independent checking.** All 1,041 definition-only challenges, source-index
checks and module-isolation tests pass. The arc regression checks that deferred
accessibility challenges still fail as unimplemented.

Report: `build/proof-dev/subarcs-complete/report.json`.
Current continuation: `build/proof-dev/subarcs-complete/closed-wrapped-subarc-theory.umd`.
Base: `build/proof-dev/bare-walk-core-verify/base.umd` (one universe).
Use `python3 tools/proof-dev.py latest topology` if retention later retires it.

| Result, sequentially after 2.10 | Exported steps | Generated calls |
|---|---:|---:|
| `interval-arc` | 3,927 | 5,417 |
| `subarc-endpoints` | 3,298 | 5,212 |
| `subarc-image` | 1,816 | 2,255 |
| `arc-subarc` | 8,498 | 11,738 |
| `parameter-span-endpoints` | 2,416 | 3,833 |
| `curve-image-delete-pair` | 6,737 | 9,743 |
| `subarc-interior-image` | 3,165 | 4,696 |
| `closed-curve-parameter-equality` | 8,556 | 16,784 |
| `closed-interval-arc` | 6,708 | 9,515 |
| `closed-wrapped-subarc` | 18,928 | 29,498 |

Package total: **64,049 exported / 98,691 generated / 820,571 bytes**;
4.65 s summed generation wall time in this run. Generated calls partition into
**94,469 target**, **4,162 named preparation**, and **60 outside**.
Fresh `closed-wrapped-subarc` (including its real/curve prerequisites) exports
664,116 steps / 6,680,951 bytes, with 1,165,389 generated calls. Fresh certificates
for different targets share prerequisites and should not be summed. Reuse
exports four steps per result.

```sh
python3 tests/test-jordan-arcs.py --package subarcs \
  --report build/proof-dev/subarcs-complete
python3 tools/proof-plan.py prover/jordan/arc-plan.json \
  --report build/proof-dev/subarcs-complete
# Rebuild the wrapped constructor from bare axioms:
python3 tools/proof-dev.py topology closed-wrapped-subarc \
  --state build/proof-dev/bare-walk-core-verify/base.umd \
  --base build/proof-dev/bare-walk-core-verify/base.umd \
  --mode verify --profile
```



## Arc milestone 2.12 — complementary boundary arc (2026-11-18)

`complementary-boundary-subarc` assumes only a simple closed curve f and a
simple arc A with image contained in f. It produces a simple arc B, with
B(0)=A(1), B(1)=A(0), union of images equal to the closed curve, and intersection
exactly {A(0),A(1)}. No decomposition or parametrization of A is assumed.

The proof selects half-open preimages of A's endpoints (moving 1 to 0 at the
seam), constructs the two parameter directions from 2.11, and identifies A
with one of their images. Its endpoint-deleted image is connected and avoids
the overlap of the two closed pieces. A connected subset of an arc containing
both endpoints is the whole arc. The other direction, reversed if necessary,
is the witness. This uses compactness and connectedness directly; it does not
construct an inverse graph.

All five new results pass **continuation, fresh construction, saved-result
reuse and independent checking**. All 1,046 definition-only challenges,
module isolation, source-index checks and the complementary-arc regression pass.
The regression still rejects deferred accessibility challenges. Report:
`build/proof-dev/complementary-arcs/report.json`.
Current continuation:
`build/proof-dev/complementary-arcs/complementary-boundary-subarc-theory.umd`.
Base: `build/proof-dev/bare-walk-core-verify/base.umd` (one universe).
Use `python3 tools/proof-dev.py latest topology` if retention retires this state.

| Result, sequentially after 2.11 | Exported steps | Generated calls |
|---|---:|---:|
| `connected-closed-cover` | 14,498 | 20,934 |
| `arc-connected-endpoints` | 17,311 | 26,390 |
| `closed-curve-two-arcs` | 26,244 | 47,468 |
| `arc-in-decomposition` | 9,328 | 13,091 |
| `complementary-boundary-subarc` | 23,047 | 35,173 |

Total: **90,428 exported steps / 143,056 generated calls / 1,170,706 bytes**,
2.47 s summed generation wall time. Calls partition into **136,050 target,
6,976 named preparation, 30 outside**. The final assembly's 23,047 steps exclude
building those prior lemmas. From bare axioms the final certificate is
1,315,159 steps / 13,302,218 bytes, with 2,331,884 generated calls (1.17 s).
Fresh certificates overlap in their prerequisites; do not sum them. Reuse is
four exported steps per result.

```sh
python3 tests/test-jordan-arcs.py --package complementary \
  --report build/proof-dev/complementary-arcs
python3 tools/proof-plan.py prover/jordan/arc-plan.json \
  --report build/proof-dev/complementary-arcs
```


## 2026-11-18 — Milestone 2.13: first-contact restriction


Definitions: [first-contact.c](../../definitions/jordan/first-contact.c).
Proof: [first-contact.c](first-contact.c).
Argument: [FirstContact.md](FirstContact.md).
Contracts: [Interfaces.md](Interfaces.md#first-contact-restriction-213).

Given a simple arc f starting outside a closed target K and meeting K somewhere,
`firstContactArc(f,K)` is an arc that starts at f(0), ends in K, stays in the
original image, and intersects K exactly at its final endpoint. Every parameter
in [0,1) avoids K. The target need not be compact, and f(1) need not belong to K.
Contact at the original parameter 1 is allowed. No finite-contact assumption.

The construction selects the real minimum of `curveContactParameters(f,K)`.
The contact set is compact as the relative complement of an open preimage in
[0,1]. A meeting supplies a contact witness; the existing compact-interval
minimum theorem then gives the first contact. Starting outside forces positive
parameter. The subarc laws from 2.11 handle simplicity and reparametrization;
minimality and injectivity discharge exact intersection and earlier avoidance.

All four results pass **continuation, fresh construction, saved-result reuse
and independent checking**. All 1,050 definition-only challenges, module
isolation, source-index checks and the first-contact regression pass. Deferred
accessibility challenges still fail honestly as unimplemented.

Report: `build/proof-dev/first-contact-complete/report.json`.
Current continuation:
`build/proof-dev/first-contact-complete/first-contact-restriction-theory.umd`.
Base: `build/proof-dev/bare-walk-core-verify/base.umd` (one universe).
Use `python3 tools/proof-dev.py latest topology` if retention retires the state.

| Result, sequentially after 2.12 | Exported steps | Generated calls |
|---|---:|---:|
| `curve-contact-compact` | 20,081 | 27,611 |
| `curve-contact-nonempty` | 2,426 | 3,635 |
| `closed-real-first-contact` | 15,432 | 20,393 |
| `first-contact-restriction` | 9,315 | 13,455 |

Total: **47,254 exported steps / 65,094 generated calls / 606,983 bytes**,
2.23 s summed generation wall time. Generated calls partition into **27,203
target, 37,867 named preparation, 24 outside**. In particular the minimum result
has 2,624 own calls and 17,763 prerequisite calls; it is not a 20k-step minimum
application. The final restriction has 10,682 own calls and 2,767 preparation.
From bare axioms the final certificate exports 1,135,744 steps / 11,469,062 bytes,
with 1,950,467 generated calls (1.12 s). Fresh certificates overlap; do not sum
them. Reuse exports four steps per result.

```sh
python3 tests/test-jordan-arcs.py --package first-contact \
  --report build/proof-dev/first-contact-complete
python3 tools/proof-plan.py prover/jordan/arc-plan.json \
  --report build/proof-dev/first-contact-complete
```


## 2026-11-18 — Milestone 4.1: closed-target arc surgery

Completed the general closed-target restriction and two-arc joining corollary.
Detailed contracts, measured costs and verification report are recorded in
[SeparationMilestones.md](SeparationMilestones.md#41-completion-and-measurements).
The new module keeps the double first-contact construction explicit. The old
boundary-following proof now proves containment too; its former interface is a
projection of this stronger result, avoiding duplicate geometric proofs.

The compact source cards and existing first-contact/subarc interfaces were
sufficient for the mathematics. Profiling exposed a concrete term-handling
mistake: missing folded auxiliary operations inflated joining to 89,719 exported
steps. The corrected proof exports 10,662 on the same input state. Restoring the
unit interval's folded constant view before witness introduction also prevented
unnecessary unfolding into the real-set construction. No new general tooling
was needed. Managed artifact retention kept the workspace around 1.8 GB.

## 2026-11-18 — Milestone 4.2: protect one arm

Checked `arc-split-interior`, `two-arcs-recenter`, and
`three-arcs-protected-arm`, including fresh construction and saved-theory reuse.
The main theorem preserves the full leaf-avoidance predicate and original trace
containment, while isolating the first arm from the other two except at their
new center. See [contracts and measurements](SeparationMilestones.md#42-completion-and-measurements).

The local reference proof confirmed the first-contact/arc-surgery argument.
The 4.1 interfaces were sufficient once explicit interior splitting was added;
no alternate topology or graph representation was necessary. A named two-arm
recentering lemma shares the nontrivial surgery across the two contact-location
branches. Factoring their common final assembly removed 21% of exported steps
and 24% of generated calls on the same input. The final incremental target adds
25,489 exported / 35,105 generated steps after those helpers.

The existing runner, source index, folded term views and profiling were useful.
The main implementation friction was matching equivalent raw/projection term
views at elementary contradiction calls. Local boundary normalization resolves
it with kernel equalities; no matching budget or trust boundary was changed.
No new workflow tool was needed. All 1,128 definition checks and source-index/
module tests pass. Temporary benchmark state retention is removed after the
comparison; ordinary managed retention applies again.

## 2026-11-18 — Milestone 4.3: disjoint three-arm stars

Completed `arc-endpoints-distinct`, `protected-arcs-disjoint-star`, and
`three-arcs-disjoint-star`, including all three exact contacts, explicit
nondegeneracy, labelled endpoints and containment in the original union.
The proof follows the reference last-contact/split/concatenate construction,
with one old-center versus moved-center case split and no finite-overlap
assumption. No kernel or axiom change was made.

Sequential development from a fresh 4.2 checkpoint costs 39,753 exported /
57,150 generated / 509,855 bytes. Fresh final construction costs 1,309,752 /
2,287,675 / 13,242,432 including prerequisites. All three results pass fresh,
continuation, reuse and independent checks (four-step reuse certificates).
See `disjoint-star-verified/report.json` and the milestone cost table.

The workflow caught two exact-term interface mismatches in the composition:
an opaque pair witness cannot be equated with its reconstructed projections,
and trace-union claims had raw versus folded nodes. Predicate-specific
unfold/refold and bounded normalization resolved them without changing the
mathematical argument. Managed cost/verify runs and source-index checks were
sufficient; no new tool was needed.

A separate star-from-intersection-bounds theorem reduced its two consumers'
work but increased the full development by 2,315 exported / 2,397 generated
steps. It was removed; the common C assembly remains. Full earlier JCT theory
is preserved in `disjoint-star-retained`; temporary benchmark pins are removed
and normal artifact retention applies. All 1,131 definition checks pass.

## 2026-11-18 — Milestone 4.4: six stars form a labelled embedding

Proved `three-arc-star-arms` and `six-stars-k33-embedding`. The latter constructs
an embedding witness using six applications of 4.3, two three-element vertex
lists and nine concatenated arcs. Complete-star trace unions first bound
cross-side intersections; the extracted stars' leaf exclusions remove wrong
junctions. This addresses the fact that extraction preserves containment in
the whole original star, not in a particular original arm.

New development: 332,438 exported / 527,500 generated / 4,353,692 bytes from
4.3. Fresh final proof: 1,947,779 / 3,470,119 / 19,735,870 including prerequisites.
Both new results pass fresh/continuation/reuse and independent checks. See
`six-stars-final/report.json` and the milestone cost table. Existing rectilinear
and grid realization paths also pass fresh independent checks after their
finite incidence assembler was generalized to continuous arcs.

Workflow: registered statements and compact phase profiles were sufficient;
no new tool was necessary. The diagnostics caught a missing natural-predicate
fold and an inappropriate direct congruence call through a defined set
intersection; the existing folded argument-congruence interface resolved the
latter without expanding context composition. One printer assertion was
adjusted for the documented omission of parentheses after a binder. The main
remaining cost is the shared indexed-contract assembler, not the geometric
star extraction. All 1,133 definition checks and source-index/module checks pass.
Temporary runs stay under managed retention, with the full earlier JCT library
preserved in the final continuation state.

## 2026-11-18 — Milestone 4.5: arbitrary boundary cuts and three windows

Proved `closed-curve-cut-points` and `closed-curve-three-windows` without new
axioms or analysis prerequisites. The first chooses half-open preimages and
swaps ordinary/wrapped arcs for reversed parameter order. The second constructs
three explicit restrictions with marked interior points and pairwise disjoint
traces, reusing injective-image disjointness.

Added 37,927 exported steps / 64,524 generated calls / 492,984 certificate bytes
to the retained 4.4 library. Fresh, continuation, independent checking and
saved-theorem reuse pass. See the milestone cost table for report scopes.
The source index, module checks, all 1,135 definitions and the windows package
pass. Existing proof interfaces and tools sufficed; no new workflow machinery
was needed. Next: 4.6, the nine access arcs and intersection classification.

## 2026-11-18 — Milestone 4.6: nine access arcs and intersection rules

Proved `arc-joined-path-joined`, `curve-outside-prefix-joined`,
`outside-prefix-separated`, and `three-component-access-family`. The last
retains one 3-by-3 tuple of parametrized witnesses, their original outside-prefix
laws and boundary-window contact bounds, plus all 27 row and 27 column
intersection restrictions. It does not strengthen access to single contact.

Increment over the full 4.5 state: 66,492 exported steps / 91,612 generated
calls / 863,277 bytes. All four results pass continuation, fresh, independent
checking and reuse. The general disjoint-intersection-bound recipe is proved
once and reused. Report: `build/proof-dev/access-family-final/report.json`;
see the milestone table for phases and cost scopes.

Bounded mismatch diagnostics and explicit profile phases located a unit-interval
folding mismatch. Scalar expansion is scoped and restored before binder work.
All 1,139 definitions, source-index/module tests and the access-family package
pass. Workspace remains about 1.6 GB under managed retention. Next: 4.7,
private terminal tails within each row.

## 2026-11-18 — Milestone 4.7: private terminal tails

Proved `last-contact-restriction` and `access-private-terminal-tails`. The first
reflects first contact on the reversed arc to an original parameter t, and
proves the suffix subarc(E,(t,1)) has exactly one contact with K. The second
constructs all nine tails, retaining their parameter terms, and proves each
contact lies outside the boundary. Shared window, endpoint, compactness and
column data prevent nine copies of the setup.

Increment over the full 4.6 library: **40,773 exported / 58,757 generated /
526,707 bytes**, about 1.75 s generation wall time. The generic lemma accounts
for 7,956 / 12,270 / 100,923; the family application for 32,817 / 46,487 /
425,784. See [the measurement scopes](SeparationMilestones.md#47-completion-and-measurements).
Fresh, continuation, independent checking and four-step saved reuse pass.
Reports: `build/proof-dev/terminal-contact-fourth/report.json` and
`build/proof-dev/terminal-tails-final/report.json`. The latter starts with the
generic lemma saved and therefore reports a four-step initial continuation.
The complete continuing state is
`build/proof-dev/terminal-tails-final/access-private-terminal-tails-theory.umd`.

Bounded mismatch diagnostics exposed a redundant unary application retained
by the definition builder. Converting its explicit defining theorem to an
alias equation fixed the mismatch without broad unfolding. The existing
runner, scoped folds and set recipes were sufficient; no tooling expansion
was needed. All 1,141 definitions, module/source-index checks and terminal-tail
package pass. Managed artifact retention keeps the workspace below 2 GB.
Next is 4.8: private junctions and the full six-star intersection table.

## 2026-11-18 — Milestone 4.8: private junctions and six stars

Proved `arc-outside-after`, `private-access-split`, and
`three-component-six-stars`. Original parameter witnesses are recovered from
exact subarc images; the split lemma proves outside prefixes, private suffixes
and exact singleton intersections. The final builder proves all 210 leaves of
the existing six-star predicate, with terminal arms transposed into columns.

Increment over full 4.7: **117,697 exported / 160,843 generated /
1,525,615 bytes**, about 3.36 s generation wall time. Breakdown and measurement
scopes are in [SeparationMilestones.md](SeparationMilestones.md#48-completion-and-measurements).
Reports: `access-split-outside4`, `access-split-private5`, and
`access-splitting-final`, under `build/proof-dev/`.

The profiled assembly initially used 133,546 exported / 196,841 generated steps.
Shared set recipes and symmetric table entries reduced this to 90,955 / 122,148:
31.9% smaller export and 37.9% less generated work on the same input. Individual
comparison runs took 4.79 versus 2.03 seconds. The added reusable preparation
costs 1,454 own calls; target work falls by 76,147. These recipes now live in
the general set library. The oriented subarc-image helper is shared with the
existing arc-surgery proof rather than duplicated.

All three results pass fresh, continuation, reuse and independent checks.
The final fresh certificate has 1,393,986 steps and 14,084,456 bytes, including
its mathematical prerequisites; saved-result reuse exports four steps. All
1,144 definition checks, module/source-index checks and access-splitting package
pass. Fold-boundary diagnostics prevented interval constants from being expanded
through binders. Managed retention keeps workspace usage below 2 GB. Next: 4.9,
apply the six-star embedding theorem and continuous K3,3 obstruction to exclude
three complementary components.

## 2026-11-18 — Milestone 4.9: the continuous-curve upper bound

Proved `jordan-at-most-two-components`: a simple closed curve's complement has
at most two path components, using the unchanged predicate. A hypothetical
pairwise-unjoined triple supplies the access family, six stars and a continuous
K3,3 embedding, contradicting the established obstruction. All witnesses and
the triple quantifier are discharged; no new geometric premise remains.

Increment over complete 4.8: **14,783 exported / 23,215 generated / 189,589 bytes**,
0.82 s generation wall time. Fresh from one-universe axioms: 8,063,192 exported /
16,501,617 generated / 87,171,134 bytes, 8.89 s. Saved reuse is 4 / 6 / 40.
All three pass independent checking. Report:
`build/proof-dev/jordan-upper-bound-verified/report.json`; continuing state:
`build/proof-dev/jordan-upper-bound-verified/jordan-at-most-two-components-theory.umd`.

Fresh integration found endpoint-alias mismatches in private-tail membership
and first-contact interior exclusion that isolated builds had not exposed.
Explicit theorem alignment before strict set/contradiction rules fixes both;
the integrated fresh check is the regression for their preparation order.
`logic_contradiction` now has bounded guard/claim diagnostics, tested with a
negative case in the existing proof-development suite. No successful proof
semantics changed in that diagnostic improvement.

All 1,145 definitions, source-index/module checks, the upper-bound package and
proof-development tests pass. Existing witness/quantifier tools made the
integration short; fresh checking and the improved diagnostics resolved the
remaining friction. Managed retention leaves about 1.7 GB in the workspace.
Next: 4.10, attained coordinate extrema, beginning the independent lower bound.


## 2026-11-18 — 4.10, attained coordinate bounds

Completed `closed-curve-coordinate-extrema`, via the stronger result for every
continuous curve. Nine checked laws cover distance-dominated continuity,
signed coordinate curves, compact real minima, and attained coordinate bounds.
See [the costs](SeparationMilestones.md#410-completion-and-measurements).
Incremental total: 52,872 exported / 75,096 generated / 674,001 bytes. Fresh
final construction: 1,019,959 / 1,738,714 / 10,289,419. Saved reuse is four steps.

The source index located the existing closed-real minimum and metric interfaces;
continuation/fresh/reuse checks covered every new result. Profiling identified
four copies of the compact-image minimum argument. Packaging `real-curve-minimum`
saved 2,654 exports including its preparation, and gives later users a direct
extreme-value interface. The former plan's extra interval enclosure was not
needed: the compact bounding ball directly supplies a real lower bound.

Friction was limited to two static helper-name collisions in the existing
included topology module; names now distinguish signed observations. The
mathematical proofs passed on their first compiled continuation runs and also
passed fresh verification. No new generic tooling was necessary. The source
registry, definition checks (1,154 challenges), and coordinate-extrema package
pass. No kernel, axioms, independent implementation or Mathematics.md changes.


## 2026-11-18 — 4.11, positive coordinate spans

Completed the positive-span theorem for every attained-extrema record of a
simple closed curve. The independent lower-bound branch now has coordinate IVT
for connected sets and nonflatness of complementary simple arcs. The final
proof uses the fixed decomposition between parameters 0 and 1/2; extremum
preimage selection and reordering are unnecessary.

Nine results add 73,864 exports / 104,500 generated calls / 943,674 bytes over
4.10. The final span theorem alone adds 5,576 / 8,009 / 71,705. Fresh final
construction: 809,679 / 1,432,413 / 8,165,965; this includes required library
preparation but does not reprove 4.10's separate existence theorem. All nine
pass fresh, continuation, independent replay and four-step reuse checks.
See [measurements](SeparationMilestones.md#411-completion-and-measurements).

The source search found an existing internal half-plane openness proof and the
midpoint/arc-intersection laws. Naming the openness results avoids repeating
metric proofs in IVT consumers. The only failed proof attempt was a canonical
unary-node mismatch at the connectedness boundary, fixed by explicit checked
matching. The completed chain then passed fresh verification without additional
changes. Existing diagnostics, profiling, registry checks and managed retention
sufficed; no new tooling was needed. All 1,163 definition checks and the new
coordinate-span package pass. Kernel, axioms, implementations and Mathematics.md
were not changed.


## 2026-11-19 — 4.12, the outer crosscut

Completed `closed-curve-outer-crosscut` with only the simple-closed premise.
The witness packages the attained-extrema record and a top-to-bottom arc with
exact endpoint contacts and the coordinate bound needed for 4.13.
The reusable `closed-set-outer-crosscut` needs a closed set, an extrema record,
and a positive vertical span; no connectedness is needed.

Two incoming horizontal segments stop at first contact with the closed set.
The reversed top arm, descending outer vertical segment and bottom arm are
joined by two uses of `two-arcs-join`. Endpoint preservation and trace
containment suffice; no new segment-intersection theory was needed.

Increment: 28,993 exported / 38,538 generated / 374,442 bytes over 4.11.
Fresh final construction: 1,443,692 / 2,522,994 / 14,607,235. Both results pass
fresh, continuation, independent replay and four-step reuse. See
[measurement scopes](SeparationMilestones.md#412-completion-and-measurements).
All 1,165 definition checks and the outer-crosscut package pass, together with
source-index and module checks.

The source index and existing surgery interfaces were sufficient: the first
compiled proof passed continuation and fresh checks without a correction.
The new proof module compiles independently, avoiding the large topology
translation unit during local iteration. No new generic tooling was needed.
Temporary proof applications are released by the usual builder scope, and
managed retention keeps only current checkpoints. Kernel, axioms,
implementations and Mathematics.md were not changed.

## 2026-11-19 — Step 4.13: two disjoint crosscuts

Completed `closed-curve-two-crosscuts` with only the simple-closed-curve
premise. The witness `(E,((A,B),(J,D)))` keeps the attained extrema, oppositely
oriented complementary boundary arcs, outer arc, and horizontal middle arc.
D's endpoints lie in the interiors of A,B, its contact with Q is exactly those
two points, and its trace is disjoint from J. See the
[interface](Interfaces.md#two-disjoint-crosscuts-413) and
[measurements](SeparationMilestones.md#413-completion-and-measurements).

Relative to the 4.12 continuation: 26,260 exported steps, 35,852 generated
calls, 340,527 bytes. Fresh: 1,499,278 exported steps, 2,620,409 generated calls,
15,169,406 bytes. Reuse: 4 steps / 6 calls / 40 bytes. Report:
`build/proof-dev/two-crosscuts-verify/report.json`. All independently checked.

The source cards and consumer contracts led directly to existing coordinate IVT
and closed-target surgery; set distributivity avoided reproving the total
contact pointwise. Bounded diagnostics caught two API mismatches (opaque set
congruence, application-shaped truth), and separate compilation made their
corrections local. No missing mathematical interface or new workflow machinery
was needed. Definition/source/module/build tests and the new crosscut package
pass. Pruning kept the workspace at 1.7 GB. Steps 4.14–4.16 remain unproved.

## 2026-11-19 — Step 4.14: a joining arc and the five-arc witness

Completed `disjoint-crosscuts-join` and `connected-complement-five-arcs`.
The fifth arc lies in the complement and joins interior points of the two
crosscuts, with exactly those endpoint contacts. All earlier boundary/crosscut
data are retained. Connectedness of the complement remains an explicit
assumption for the K3,3 contradiction. See the
[interface](Interfaces.md#joining-the-crosscuts-and-five-arc-data-414) and
[measurements](SeparationMilestones.md#414-completion-and-measurements).

Beyond 4.13: 15,507 exported steps / 20,163 generated calls / 197,936 bytes.
General joining contributes 11,183 exports; assembly contributes 4,324.
The fresh final check uses 1,875,639 exports / 3,337,553 generated calls /
18,990,841 bytes. Each saved reuse is 4 exports / 6 calls / 40 bytes.
Report: `build/proof-dev/five-arcs-verify/report.json`; both results pass all
three modes and independent checking.

The endpoint-target surgery theorem saved an unnecessary intermediate pair
of restriction parameters. Its general joining proof passed on the first
attempt. Final assembly initially lacked the extrema predicate's fold scope,
causing large unnecessary expansion and failed matching; the explicit scope
fixed it. This preparation issue is recorded in the continuation notes.
The bounded diagnostic/profile tools localized it, and only the new proof
module recompiled for the fix. The definition print test also needed the
actual metadata name `cpxComplement`. Package, definition, registry/module,
build and dependency-ledger checks pass. The remaining tasks are 4.15–4.16
and final Jordan assembly; no separation conclusion has been assumed.

## 2026-11-19 — Step 4.15: five arcs give K3,3; complement disconnected

Completed `five-arcs-k33-embedding` and `jordan-complement-disconnected`.
Four interior splits, six reversals and the original joining arc produce the
nine edges. Ten cached parent bounds and opposite-endpoint exclusions discharge
all 36 contact obligations; all six labels are proved distinct complex points.
The existing indexed-family assembler now has a reusable checked API, sharing
its vertex-list construction with the earlier six-star proof.

Beyond 4.14: 247,906 exports / 383,967 calls / 3,257,499 bytes. Embedding:
243,669 exports; final contradiction: 4,237. Report:
`build/proof-dev/five-arcs-k33-folded/report.json`. The largest embedding phase
is finite-family assembly (287,133 generated calls), rather than geometry.

Fresh checks: embedding 903,036 exports; disconnectedness including continuous
nonplanarity and all its dependencies 6,567,070 exports / 13,649,328 calls /
73,055,181 bytes. Report: `build/proof-dev/five-arcs-k33-verify/report.json`.
It starts from the proved checkpoint, so continuation rows there are retrieval;
use the earlier folded report for incremental generation costs. All reuse rows
are 4 exports / 6 calls / 40 bytes. The earlier six-star theorem also passed
fresh independent checking and reuse after its shared-list refactor.

Keeping the unused extrema predicate folded reduced the final contradiction
from 837,603 exported steps to 4,237. Profile diagnostics made this unnecessary
expansion visible. A false-elimination predicate-shape mismatch was also fixed
without changing any mathematical assumptions. Source-index/module/build checks,
1,170 definition checks and the new proof package pass. Workspace remains
1.7 GB after retention/pruning. Retention retired the earlier 4.14 input during
an unrelated regression; its cost report was preserved and verification used
the latest checkpoint. Explicit comparison baselines should be temporarily
pinned before such runs. Step 4.16 and final Jordan assembly remain unproved.

## 2026-11-19 — 4.16: exact two-path-component witness

Completed `two-path-components-from-bounds` in general plane topology and
`jordan-two-path-components` as its curve-complement specialization. The first
extracts an unjoined pair from failure of path connectedness and uses the
three-point upper bound for coverage. Pair reconstruction is checked through
pathJoined's projection-only definition; no pair eta is assumed. The result
matches the existing final Jordan consumer without extra hypotheses.

Incremental 4.15-state measurements (`build/proof-dev/two-components-trial3/report.json`):

| Result | Exported | Generated | Bytes | Wall seconds |
|---|---:|---:|---:|---:|
| General two-component lemma | 4,097 | 5,469 | 52,391 | 0.874 |
| Jordan specialization | 1,893 | 3,008 | 22,961 | 0.874 |

Total: 5,990 exports / 8,477 calls / 75,352 bytes. Times include theory loading.
Fresh verification and saved reuse: `build/proof-dev/two-components-verify2/report.json`.
Fresh general lemma: 533,197 exports / 907,804 calls / 5,345,766 bytes.
Fresh final witness: 8,040,884 exports / 16,121,185 calls / 92,677,410 bytes,
8.29 s wall / 8.25 s CPU. These include overlapping prerequisites and should
not be added. Each saved reuse is 4 exports / 6 calls / 40 bytes. Verification's
continuation input already contains both results, so those rows are retrieval.

The initial local failure was a unary alias in the complementary predicates
required by `logic_contradiction`. Fresh replay then exposed an older alias
mismatch in `arc-in-decomposition`'s endpoint subset helper, invisible in the
continuation state. A checked alignment before exact implication composition
fixed it. The runner's fresh mode and structural mismatch diagnostics were
useful; no broad normalization, new tooling, or additional mathematics was
needed. All 1,172 definitions, registry/build/module tests, the two-theorem
package, and the separation dependency ledger pass. Step 4 is complete;
step 5 remains the application of `jordan-from-path-components` to the original
challenge. Kernel, axioms, implementations and Mathematics.md were not edited.

## 2026-11-19 — Step 5: original Jordan curve theorem completed

The original `jordan-curve` challenge now has a proof callback. Under simplicity,
apply `jordan-two-path-components`, retain simplicity, and apply the established
`jordan-from-path-components` converter. No new definition, axiom, hypothesis or
mathematical decomposition was needed. The callback keeps geometric predicates
folded. The only repair was a checked unary-alias alignment when the converter
extracts continuity from simplicity (`fol_rewrite` replaces exact rewrite).

Verification: `build/proof-dev/jordan-final-verify2/report.json`.

| Mode | Exported | Generated | Bytes | Wall s | CPU s |
|---|---:|---:|---:|---:|---:|
| Continuation from 4.16 | 7,350 | 10,137 | 92,503 | 0.924 | 0.866 |
| Fresh one-universe axioms | 8,044,027 | 16,126,023 | 92,745,243 | 8.840 | 8.780 |
| Saved reuse | 4 | 6 | 40 | 0.616 | 0.608 |

The incremental generated calls partition into 10,069 named preparation,
62 final assembly, and 6 outside builders. Preparation includes
`two-path-components` (8,292 own), the converter (1,284 own), and a context
recipe (493). Fresh final assembly owns 332 calls including lazy initialization.
Exported costs do not admit the same additive per-lemma partition.

A second, deliberately retained export is in
`build/proof-dev/jordan-final-certificate/`: `jordan-curve.umd` and `.ump`.
Both input and certificate hashes match fresh verification. This run also saves
its theory: 15,921,376 generated calls, 35.36 s wall / 35.06 s CPU. The mode
changes initialization and state-saving work, so use the certificate-only fresh
row above for proof-generation timing. The proof is still 8,044,027 steps and
92,745,243 bytes, SHA-256
`ca06fe741c13798d50e028e8edb673de6e36c4a62312936bee227d332ea4c2a6`.

The final theorem package, all 1,172 definitions, source registry, module tests,
and proof-plan validation pass. The separation DAG now ends at the original
Jordan challenge; its source dependencies agree with the callback. Tests that
previously required Jordan to be unavailable now check a deferred alternative
crossing theorem instead. `make check-jordan` runs the focused full theorem
verification. The three unused alternate statements remain unimplemented and
are not hidden assumptions of the completed proof. Workspace: 1.8 GB; the final
certificate is retained deliberately, while ordinary managed pruning remains.
