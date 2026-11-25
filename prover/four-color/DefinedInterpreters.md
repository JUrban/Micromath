# Defined diagram interpreters

## Decoded diagrams and matching witnesses

`decoded.c` and `witnesses.c` replace the final six opaque semantic operations
on the default model path. All construction uses definitions only and the
finitary fragment. The three parametric predecessor operations now receive
this defined goodness interface. Legacy comparison modes remain unchanged.

The code `(interiorEdges,(boundaryGroups,interiorVertices))` decodes to a graph
and an ordered ring. Interior labels are `(0,descriptor)` and boundary labels
are `(1,descriptor)`, so their projection-path namespaces cannot collide.
Edges are the union of interior pairs, cross-neighbor pairs, and the implicit
boundary cycle. Lists are normalized with `toList`. Validity requires a simple
graph and an injective ring with at least three entries; this checks endpoints
and excludes loops as well. Duplicate interior list entries are harmless.
The host encoder rejects boundary chords and absent cycle edges, rather than
losing or inventing edges. Its callers already checked the cycle; the reusable
constructor now enforces the same contract itself and rejects short rings.

`diagramCodeGood(code,trace)` is semantic `diagramGoodAtTrace` on the decoded
diagram when both code and trace are valid, and True otherwise. This totalization
is needed by the globally instantiated schemas, whose arguments are arbitrary.
`diagramModelGood((code,seeds),trace)` is the existing seed Boolean polynomial
OR that semantic goodness. Seed soundness must eventually prove the seed term
redundant on valid inputs; defining the operation does not prove this fact.

`diagramCodeBad(code,boundaryBits)` requires valid code, rounded values of the
boundary bit projections, a proper boundary trace, and failure of code goodness.
The scalar color reader uses ite to produce 0..3. The roundedness condition
connects those scalar colors to the compiler's Boolean tests, which otherwise
also admit non-rounded Boolean values. This is a computational bad-boundary
predicate, **not yet an occurrence predicate in a minimal planar counterexample**.
The occurrence and contraction adapter remains a separate obligation.

When goodness fails, `diagramBadFamily` chooses a Kempe-closed family containing
the trace and containing no directly extendible trace. For a direction,
`diagramBadMatching` chooses a noncrossing matching whose permitted selections
all stay in that family. A shared natural-recursion constructor encodes its
chords as nested pair rows, with entry `(i,j)` equal to `matching(i)=j` for
`i<j`. Each row and the matrix end in False. The three selector wrappers read
only `(model,trace)` and ignore their second argument and the model's seeds.
Outside the existential hypotheses choice is arbitrary; no unsupported
existence assertion is hidden in these definitions.

These definitions stay folded during computational replay. No enumeration of
families or interpretation of the choice predicates is performed per state.
The global sufficient-flips and observation laws still need mathematical proofs.
There are still **405 fixed global admissions, zero generated admissions**.

Seven new ordinary-axiom tests pass fresh/continuation/reuse and independent
checking: both decoder projections, bad-implies-valid, invalid-implies-good,
empty seed model, empty chord matrix, and witness second-argument independence.
The matrix and empty-seed tests include the existing recursion foundation
(roughly 100k exported steps when fresh); witness independence exports 30 steps.
The complete finitary, shared-batch, extension and cover regression suites pass,
including malformed shape rejection and definition-only dump checks.

| Input | Before generated / exported / bytes | After generated / exported / bytes |
|---|---|---|
| Six shared graphs | 2,216,039 / 1,220,283 / 17,110,046 | 2,216,029 / 1,220,273 / 17,110,788 |
| cf219 | 9,211,306 / 6,847,086 / 99,775,151 | 9,211,176 / 6,847,076 / 99,775,036 |

The small byte increase is negligible symbol-index overhead, not extra matching
work. Shared-batch slot extent is 519,780 and peak RSS 249,252 KiB; cf219 uses
1,711,353 slots and 1,201,552 KiB. Single-run export times were 1.23 s and 7.18 s;
these timings do not establish a speed improvement. Large files were removed.
Reports: `build/four-color/defined-witnesses-{small,cf219}/summary.json` and
`build/four-color/witness-regressions.log`. Ordinary proof reports are under
managed `build/proof-dev`; use `proof-dev.py latest four-color-finitary`.

The existing on-demand definition and theorem interfaces sufficed. The main
semantic care was totalizing invalid inputs without identifying arbitrary
objects with pairs, and preserving the choice-family and mask binder scopes.
Printer inspections now have regression assertions for these scopes. No new
proof tooling was needed.

## Matching coverage and parametric predecessors

`definitions/four-color/matching-code.c` now defines matching factor, partner
traversal, move coverage and the cover predicate. They replace four more opaque
operations without adding assumptions.

A factor is a finite Boolean sum of matching products. The finite matching set
is selected from the powerset of the port square using `noncrossingMatching`.
Choice enumeration visits its elements; a natural-recursion fold takes their
Boolean disjunction. Each product folds conjunction over the smaller endpoint
of each chord, using Boolean equivalence of the two mask bits and the specified
triangular chord weight. This preserves unrounded Boolean-algebra values;
quantified truth evaluation would not be a suitable replacement.

This semantic definition is **not executed by the concrete certificate
generator**. The compiler continues to specialize its cached Catalan recurrence
and cover lemmas. Their mathematical correspondence to the definition is still
an admitted global obligation. Thus the potentially large matching set is a
mathematical object, not an additional host or kernel enumeration in replay.

Partner traversal is a bounded scan over odd candidate positions. It retains
the first port, remaining ports, accumulated interior and Boolean sum; exhaustion
leaves the state unchanged. Move coverage folds disjunction over move masks.
The cover predicate is exactly `fullFactor -> selectedFactors`. Shared projection
iteration and ordinal-gap definitions are reused from the mask module.

All three direction-specific predecessor operations now have **parametric
definitions** as well. `define_color_move_predecessors` takes an explicit
goodness operation `G(model,(trace,trace))`. It folds conjunction over the move
list, validates binary masks, selects one of the six zero-fixing palettes,
runs its mask program, and applies G. Unsupported palette values contribute
False. No property of G is asserted by the definition. The default experiment
supplied its then-opaque goodness interface; the decoder migration above
now supplies a defined operation. The no-model legacy experiment retains its old predecessor symbols.

Ordinary-axiom tests now additionally prove empty predecessor families, exhausted
partners, empty move coverage, and that empty cover equals negated full factor.
Fresh proofs include approximately 105,700 exported recursion-foundation steps;
after preparation the latter three export 111, 102 and 131 steps, respectively.
Fresh/continuation/reuse and independent checks pass. These base cases do not
establish the general Catalan or goodness soundness laws.

The final checked shared batch costs **2,216,039 generated / 1,220,283 exported /
17,110,046 bytes**, with 519,511 theorem-slot extent and 246,284 KiB peak RSS.
Cf219 costs **9,211,306 generated / 6,847,086 exported / 99,775,151 bytes**.
Both checkers and the complete finitary, sharing, extension and matching-cover
suites pass. Reports are under `build/four-color/defined-predecessors-small`,
`defined-predecessors-cf219`, and `defined-predecessors-tests.log`.

**At this earlier milestone, six semantic primitives remained opaque:** three
matching-witness selectors, residual goodness, counterexample condition and
model goodness. The decoder migration above now supplies these definitions.
The witness must
be chosen from the counterexample Kempe-closed family; choosing an arbitrary
matching is not sufficient. Graph structure and unavoidability generators
remain subsequent tasks. The global mathematical admission count remains 405.

## Mask, program and counter migration

`definitions/four-color/masks.c` replaces another **35 opaque operations**:
head/tail/code append, binary-mask validation, mask-port enumeration, 18 flip
program builders, and 12 parameterized counters. These are ordinary finitary
definitions; no new admission was added. The default experimental inventory
still contains 405 global recurrence/soundness schemas, whose proofs remain
separate work.

The program builders specialize one generic natural-recursion constructor.
It reads a normalized mask backwards, replacing only the active transitions'
continuations. Non-active transitions retain the program; the empty mask is
the palette program. Reverse indices use finite cardinality of an ordinal
difference, avoiding a dependency on integer arithmetic. The eventual shared
recurrence proof should hide that indexing machinery from applications.

Parameterized counters express the intended predicate directly: permitted trace
letters, matching lengths, the required number of letters unequal to the
direction, and total XOR equal to the parameter. Both length and active-count
parameters are represented by normalized tick-list lengths, as in the compiler.

Code append has an important distinction from list concatenation: at empty
left input it returns the right operand unchanged, even if that operand is not
a list. At nonempty left input it uses normalized concatenation. Its definition
therefore has an explicit empty-input branch. The code-head definition likewise
returns zero explicitly on empty input. Their base laws are proved from ordinary
axioms and pass fresh/continuation/reuse tests. Fresh proofs include about 16,800
exported steps of list-library preparation; the second law after preparation
takes 84 generated calls and 61 exported steps.

The shared six-graph batch costs **2,219,805 generated / 1,229,183 exported /
17,235,379 bytes**. Cf219 costs **9,211,427 generated / 6,847,089 exported /
99,775,187 bytes**. Thus exported costs did not grow; cf219 generation increases
by 2,929 calls relative to the preceding migration. Both checkers pass, as do
the full finitary, sharing, extension and matching-cover suites, including
comparison modes and corruption rejection.

Reports: `build/four-color/defined-masks-counts-small/summary.json`,
`build/four-color/defined-masks-counts-cf219/summary.json`, and
`build/four-color/defined-masks-counts-tests.log`.

**Thirteen semantic primitives remain opaque in the two uniform interpreters:**
matching factor, matching partner traversal, move coverage, cover predicate;
three predecessor and three matching-witness operations; residual goodness,
counterexample condition and model goodness. Define matching factors/coverage
over finite chord data next. Predecessor/witness definitions must then connect
to the encoded-graph decoder and existing semantic goodness, rather than merely
hide an opaque goodness predicate inside a new definition. Structural and
unavoidability compilers are not yet implemented.

## Seed and observation migration

Seed evaluation, all four seed-compatibility operations and all 96
palette/color observation operations now also have ordinary definitions and
are connected to the experimental compiler. Together with the first migration
below, this replaces 108 opaque interpreter operations. It does not discharge
their admitted global recurrence or semantic soundness laws.

All compatibility/observation operations share `diagramWeightedScan`. A state
is `(remainingTrace, ((v0,v1),(v2,v3)))`. Initially exactly the selected color
has weight True. Each row supplies four Boolean weights. On trace letter e,
the new weight for color d is the old weight for d XOR e multiplied by that
row's weight for d XOR e. The three permitted letters are combined by Boolean
disjunction. Invalid or absent letters reject; acceptance requires an empty
remaining trace and final color zero. This is a forward Boolean-semiring scan;
distributivity gives the existing backward branching recurrence. No intermediate
Boolean weight is rounded.

Compatibility rows are the complements of the four interior-neighbor tests.
Observation rows contain the supplied guard and palette-permuted boundary-color
test. Palette data is an ordinal-valued four-vector, with one generic weight
builder shared across all 24 permutations. Seed evaluation folds the disjunction
of interior-check AND compatibility over the supplied witness list. Non-lists
normalize to the empty list; genuine lists with invalid trace entries reject.

Three additional ordinary-theory challenges pass fresh, continuation and saved
reuse: `diagram-path-empty`, `diagram-seeds-empty`, `diagram-interior-empty`.
They share one base-case proof recipe applying `nat-recursion-zero` and
`list-length-empty`. Fresh proofs cost roughly 105,700 exported steps because
they prepare the existing recursion foundation. With that foundation loaded,
the seed/interior results export 89/91 steps (110 generated calls each).
These tests establish the stated base cases, not all automaton recurrence laws.

The full finitary, extension, sharing and matching-cover regression suites pass,
including independent checking. The repeated-size six-graph batch now costs
**2,218,930 generated / 1,229,364 exported / 17,238,462 bytes**, compared with
2,218,931 / 1,229,425 / 17,238,564 before this migration. Cf219 costs
**9,208,498 generated / 6,847,112 exported / 99,775,466 bytes**. No generated
admissions have returned; the fixed experimental global-schema count is 405.

Reports: `build/four-color/defined-observers-small/summary.json`,
`build/four-color/defined-observers-cf219/summary.json`, and the managed
four-color-finitary reports. Workspace remains about 2.2 GB.

Next consumers: define the generic predecessor/matching-witness operations and
connect encoded graph goodness to semantic `diagramGood`. Structure and
unavoidability compilers remain later stages of the accepted sequence below.

## First migration

The graph interpreter now uses ordinary finitary definitions for projection
path evaluation, interior-edge checking, the four neighbor-color scans, and
boundary collision. These replace seven opaque operations in the experimental
exporter. Their general recursive equations remain in the existing global
admission inventory pending their proofs; no new assumption was added.

Definitions live in `definitions/four-color/interpreters.c` and are obtained
through the ordinary definition getters. The module also supplies named edge
and color predicates, used by ordinary-theory testing challenges.

## Exact conventions

* A projection path is a list. Starting from Y, consume its entries in order;
  True selects p1 and any other entry selects p0. A non-list is empty, so its
  result is Y. Path evaluation returns an object, without rounding its result.
* A vertex is a pair of projection paths. The color predicates are the four
  Boolean combinations of their values. Concrete SAT data already supplies
  rounded bits, but the algebraic interpreter equations preserve arbitrary
  Boolean-algebra values.
* Edge checking compares both bits using Boolean equivalence. Interior checks
  fold conjunction over the normalized edge list. Neighbor scans fold
  disjunction over the normalized vertex list.
* A boundary row is `(boundaryVertex, interiorNeighbors)` and runtime data is
  `(interiorBits, boundaryBits)`. Its collision predicate is the disjunction
  of the four matching-color cases. Boundary collision folds disjunction over
  all rows.
* Folds use natural recursion on list length. They do not use quantified truth
  evaluation: that would round intermediate Boolean values and change the
  unconditional recurrence contracts. No valid-list premise is needed.

## Checked laws and cost

`diagram-edge-irreflexive` and `diagram-colors-partition` are ordinary proofs,
not additional experimental assumptions. Fresh/continuation/reuse verification
passed, as did the complete finitary suite with both kernel implementations.

| Fresh challenge | Generated calls | Exported steps | Bytes |
|---|---:|---:|---:|
| diagram-edge-irreflexive | 943 | 223 | 2,046 |
| diagram-colors-partition | 2,913 | 2,098 | 19,556 |

The second result includes Boolean library preparation. From the first result's
state it uses 2,535 generated calls, 1,964 exported steps and 18,362 bytes.
Saved-result reuse exports four steps each.

On the same six-graph batch described in `SharedInterfaces.md`, exported steps
remain **1,229,425**. Certificate size changes from **17,238,161** to
**17,238,564 bytes**; generated calls change from 2,219,308 to 2,218,931.
The snapshot additionally contains the ordinary definitions and their dependency
definitions. The changed symbol indices can change encoded byte counts without
changing the number of proof operations.

Reports: `build/four-color/defined-interpreters-small/summary.json` and the managed
`four-color-finitary` proof-dev reports. Extension, matching-cover and sharing
regressions pass, including malformed input and corrupted witness rejection.
The global admission fingerprint changes intentionally because it unfolds the
new definitions; tests still require agreement across graphs.

## Remaining implementation sequence

This is the first part of the accepted plan, not completion of its definition
gate. Continue in this order:

1. Seed/trace compatibility and observation interpreters are now defined.
   Define generic predecessor and matching-witness operations. Connect residual goodness to
   the existing semantic `diagramGood`. Keep the compiler's folded endpoints
   and shared model-parametric rules; prove easy equations and leave the harder
   global laws explicitly admitted.
2. Define occurrence/patch correspondence and contraction validity using the
   pinned reference conventions. The computational bad-coloring predicate must
   remain distinct from occurrence in a minimal counterexample.
3. Generate structural proofs from H/Y/R construction programs: graph/map
   correspondence, ordered ring, edge partitions, off-ring contraction,
   sparseness and four-edge triad witnesses. Cache common construction prefixes.
   Test small and nontrivial contraction cases before all 633 structures.
4. Define discharging neighborhoods, degree intervals, rule application,
   integer-scaled charges and hubcaps. Build proof DAGs for exhaustive splits,
   symmetry transports, catalog matches and charge bounds. Use fixed global
   soundness lemmas; concrete search outcomes must have generated proofs.
5. Replay representative branches of every inference form, then the complete
   unavoidability argument, including symbolic unbounded-degree cases. Wire its
   occurrence predicate and catalog directly to the structural certificates.

No structural or unavoidability compiler has been implemented by this migration.
Those are next consumers, not results established by the new tests. Keep the
existing 5 GB workspace bound and measure each new compiler before scaling it.
