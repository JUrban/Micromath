# Proving the structural interfaces

The indexed structural + encoding backend has 184 interface equations:
**158 ordinary finitary proofs, 15 derivations using generic admitted laws,
and 11 remaining experimental assumptions.** The foundation-only suite also
checks adjacent-summary join associativity and three numeric-range algebra
equations (153 equations). Both map and summary suites now need no assumptions;
bulk still uses two generic fold assumptions. All four general query laws are proved; the query suite only assumes
bit-list transitivity. Numeric sorted-summary characterization
is now proved, including the empty case, as is the range-from-sorted bridge.
All irreflexivity, natural/edge ordering, and name-order composition are proved.

This does not discharge structural/encoding soundness, Kempe theory, or
unavoidability. The coloring compiler's 405 fixed interfaces are a separate,
unchanged inventory.

## Mathematical argument and exact consumer contracts

The provider in [structural-laws.c](structural-laws.c) builds equations
`lhs = rhs X Y`, with exactly the endpoints previously supplied by admissions.
It uses existing list, set-theory, arithmetic and equality theorem getters.
It neither imports the experimental assumption inventory nor calls `_set_thm`.

- **62 fold equations:** zero and normalized successor for 31 scans. Open just
  the scan's definition, apply `nat-recursion-zero` or
  `nat-recursion-normalized-step`, and evaluate the step binder while retaining
  its named row operations. This covers counting, conjunction, sorted-view
  verification and the bit-order scan. The bit scan additionally uses
  `toNat` idempotence to identify `natSucc(toNat X)` with `natSucc X`.
- **Four empty summaries:** use `length(0)=0` and select the definition's empty
  branch. No evaluation of the unreachable recursive branch is needed.
- **List interfaces:** length of empty/cons and normalization of empty/cons/
  concat follow from the existing list library. Empty lookup and occurrence/
  intersection base cases reduce to empty membership or recursion at zero.
- **Small natural/equality interfaces:** normalization of zero/successor,
  `structureLt(0,0)=false`, addition at zero, and equality of logical pairs.
  Pair equality uses both projection injectivity and constructor congruence;
  it does not assume pair eta on arbitrary objects.

The generic recurrence provider also serves the discharge, local-bound,
quiz and presentation consumers. Its result must match the requested equation
exactly; unsupported or mismatching proofs do not silently become admissions.

## Recording, sharing, and validation

The experimental builder reserves empty slots for supported equations. The
recipe compiler may inspect their declared *syntax*, but no proof can consume
that syntax as evidence. After recording starts, ordinary proofs fill the slots
via kernel rules. The direct evaluator checks every resulting theorem against
its exact declared shape before starting.

`lemma_require` caches these results using the definition identifier of the
operation and the schema name. Thus the same equation in a shared session is
proved once, and a loaded named result is accepted only with matching endpoints.
Local applications retain the previous native theorem shapes. Separate
standalone graph processes still repeat the background proof; this is not a
catalog-wide deduplicated archive.

Reports now distinguish:

- `schema_count`: the entire fixed interface inventory;
- `admissions`: equations still assumed in the experimental snapshot;
- `proved_schemas`: equations supplied by recorded proofs;
- `foundation_schemas` / `conditional_schemas`: split those into ordinary
  finitary derivations and specializations of admitted generic laws;
  classification follows dependencies (an instance of the proved empty-map
  equation remains an ordinary proof);
- `schema_preparation`: generated calls for those proofs, including lazy library
  prerequisites and copies into the reserved application slots;
- `.proved-laws.tsv`: preparation calls per equation in construction order.
  A cold prerequisite is charged to its first consumer, not every later use.

The independent library check is:

```sh
make -j2 build/four-color/structure-certificate check-solution build/four-color/independent-check
python3 tests/test-four-color-structural-laws.py
```

For manual inspection, `structure-certificate - PREFIX --proved-laws-only`
builds the conjunction of the 92 currently supported ordinary equations. It reads no graph, admits
none of the remaining experimental schemas, and exports their proofs together.
The normal experiment commands now prove these schemas by default.

## First measurements

Fresh, optimized runs from the ordinary finitary setup:

| Certificate | Generated calls | Exported steps | Bytes |
|---|---:|---:|---:|
| All 79 supported laws, no experimental assumptions | 618,253 | 410,520 | 4,097,341 |
| cf219 including recorded preparation | 766,697 | 546,587 | 5,522,201 |
| Previous cf219, all interfaces admitted | 154,755 | 140,955 | 1,436,834 |

The cf219 run assigns 612,522 calls to schema preparation, leaving 154,175
outside it. The 62 fold equations collectively take 32,848 preparation calls
in that order; their natural-recursion prerequisites were already charged to
addition at zero. Most cold preparation establishes the existing natural
recursion and list theories. These generated costs do not constitute per-lemma
exported costs. The two certificates share dependencies and should not be added.

The approximately 4 MB increase is shared mathematical background in a combined
recording, not 4 MB of additional mathematical checking required for each graph.
No whole-catalog measurement with the new proved prefix is claimed here.
For cf219, the measured generator process used 0.888 CPU seconds (previously
0.221), 242,566 theorem slots (previously 149,084), and peak RSS 117,448 KiB
(previously 53,392). These are fresh runs including the new library preparation,
not steady-state application costs. Timings were not isolated.

## Integration finding

Loading ordinary mathematics can establish that a closed expression is constant
under kernel X/Y substitution. That does **not** mean it has been evaluated.
The native evaluator formerly skipped such expressions, leaving an unrecognized
catalog list in the local-bound checker. Its fast path now recognizes actual
constructor data and registers their list/numeral views; other closed
expressions still run their compiled programs. Library preparation order must
not determine which expressions the checker can evaluate.

## Next obligations

Continue with nonempty table access/concatenation and count laws, then sorted
summary joins and their query consequences. Those require genuine list/finite
induction; the empty-summary proofs do not establish them. Bulk-tree fold and
readback soundness also remain open. Keep the current native application
endpoints and prove their background once. Structural/encoding semantic
soundness and the difficult map mathematics remain distinct later obligations.

## Verification for this batch

- Foundation-only conjunction of all 79 equations, both checkers; an empty
  certificate cannot establish the target.
- Generic and indexed structural/encoding regressions, malformed witnesses,
  alternate list layouts, and raw lookup/query certificates through length 128.
- Parts, discharge, all native consumer tests, and all legacy consumer tests:
  quiz/matching, local/guarded bounds, hubcap assembly, scoped presentations and
  typed splits, including their corrupt-input regressions.
- Combined coloring/structure export on two fixtures, including mismatched
  coloring code/contracts. Its old hard-coded 86/491 inventory report was stale;
  the actual generic structural interface has 92 equations (68 proved, 24
  admitted), and the exporter now reads the counts from the provider.

These tests check the covered computations relative to the remaining assumptions;
only the separate 79-law certificate has no experimental assumptions. The full
repository `make check` and a new all-633 campaign were not run for this batch.

## Generic bulk fold interface (2026-11-22)

[bulk-laws.c](bulk-laws.c) derives all eight constructor equations for the
values, list, range and read interpreters from two input-independent schemas.
For algebra `A = (default, (leafBody, joinBody))`, they state:

```
fold(leaf(x), A) = let(x, leafBody)
fold(fork(x,y), A) = let((fold(x,A),fold(y,A)), joinBody)
```

The actual generic fork theorem packs `(x,y)` in X and puts the algebra in Y.
The bodies bind one context argument. These laws concern the existing
set-coded trees and the existing choice-defined fold; no opaque replacement
or new mathematical definition is introduced. Proving their well-founded
recursion justification remains mathematical work. Bulk readback and sorted
query soundness remain separate obligations.

Each specialization opens its interpreter once, instantiates the generic
law, evaluates the small leaf/join body, and folds the exact consumer endpoints.
List constructors and query operators stay folded during body evaluation.
Named getters share these proofs across graphs; runtime lookup recipes are
unchanged. This adds no per-tree, per-length, or per-graph admission.

Standalone check:

```
build/four-color/structure-certificate - PREFIX --bulk-laws-only
```

The eight-equation conjunction passes both checkers with exactly two assumptions:
26,652 generated calls, 17,669 exported steps, 165,566 bytes. Most of the cold
preparation (23,973 calls attributed to the list-leaf equation) is the existing
list context infrastructure, also used in the ordinary foundation preparation.
It is not a cost per leaf or per graph lookup.

For cf219, same indexed structure+encoding input and optimized build:

| | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Previous ordinary-law baseline | 766,697 | 546,587 | 5,522,201 |
| Generic fold specializations | 769,781 | 548,848 | 5,545,063 |
| Added shared preparation / certificate | 3,084 | 2,261 | 22,862 |

Both checkers pass. This is a 0.41% exported-step increase to remove six net
assumptions. It is a single cold graph recording, not a new full-catalog total.
Reports: `build/four-color/generic-fold-cf219/summary.json` and
`build/four-color/proved-laws-final-cf219/summary.json`.

## Artifact retention

Obsolete 4CT experimental outputs were pruned on 2026-11-22: about 1.06 GB
removed, with reference inputs, executables, current comparison reports and
compact historical summaries retained. Detailed historical profiles may no
longer exist. The cleanup manifest is
`build/four-color/cleanup-20261122.json`.

`experiment/structure-survey.py` now retains only compact per-graph summaries
and the aggregate report by default. `--keep-details` explicitly retains
per-graph diagnostic profiles; dumps and certificates are still deleted after
checking, including on failure. A single `structure-replay.py` run keeps its
small diagnostics for active investigation.

Validation for this change: the foundation-only and two-law specialization
certificates; indexed structural/encoding tests; all native quiz, local-bound,
hubcap, presentation, scope and typed-split consumers; combined coloring/structure
assembly; and lookup/order regressions through length 128. These include
corrupted witness rejection and both independent checkers. The new survey
retention policy was exercised on cf001/cf002 in both compact and detailed modes.
This was not a new 633-graph campaign or a full repository `make check`.

cf219 generation used 0.529 CPU seconds, 243,234 theorem slots and about
114 MiB peak child RSS in the latest run. The prior run's elapsed time is not
an isolated performance baseline; the useful comparison here is certificate
cost and the extra 668 theorem slots. Reports record both timings.

## Generic list-map interface

The shape-preserving group/edge key maps now use the standard list definition
`listMap(xs,F)`. It maps the one-bound-variable body F over `toList(xs)` using
a function graph with domain `listLength(xs)`. The internal index binder rebases
F using `ctxKeep`, so its element argument remains bound and its free data refer
to the caller's context. No infinity or universe assumption is involved.

The two experimental equations are:

```
listMap(cons(a,xs),F) = cons(let(a,F),listMap(xs,F))
listMap(concat(xs,ys),F) = concat(listMap(xs,F),listMap(ys,F))
```

The equation `listMap(0,F)=0` has an ordinary proof from empty length and empty
function-graph/image laws. It is a named list-library theorem, `list-map-empty`.
The cons/concat theorems remain explicitly admitted here, not in the library.
[The specialization provider](list-map-laws.c) plugs `p0(bvar0)` or
`pair(p0(bvar0),p1(bvar0))` into those equations. It evaluates the head body and
folds the two residual map calls back to the consumer's named operation.
It never assumes pair eta for arbitrary elements and does not traverse a list.

All six adapter results are named/cached; generated calls per adapter are
23, 69, 42 for group keys and 25, 101, 48 for edge keys in the cf219 run
(empty, cons, concat).
Those include the slot copy. They do not multiply by the number of lists.

`--map-laws-only` checks the six adapters plus empty-map theorem with exactly
two assumptions: **28,711 generated calls / 18,780 exported steps / 175,385
bytes**, both checkers. `--proved-laws-only` now checks 82 equations with zero
experimental assumptions: **619,947 calls / 411,534 steps / 4,107,554 bytes**.

| cf219, indexed + encoding | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Previous generic-fold baseline | 769,781 | 548,848 | 5,545,063 |
| Shared list-map interfaces | 771,331 | 549,967 | 5,556,345 |
| Difference | +1,550 | +1,119 | +11,282 |

The extra cost is about 0.20%; four net assumptions were removed. Schema
preparation is 617,166 calls; outside preparation is 154,165, versus 154,169
before. Slots increase by 273 to 243,507. The concurrent regression run recorded
0.970 CPU seconds and 113.97 MiB peak child RSS; timings are not an isolated
speed comparison. This is not a new full-catalog estimate.

The graph input is identical. The two key-map definition bodies now explicitly
use the shared map, so snapshot/proof byte identity is not expected. Ordinary
axioms and the consumer propositions have not changed. Old experimental
certificates remain self-contained and independently checkable.

Reports: `build/four-color/generic-map-final-cf219/{summary,comparison}.json`.

Verification for the map migration: foundation, bulk and map suites; direct and
indexed structural/encoding tests; all native consumers including scoped
presentations and typed splits; combined coloring/structure assembly; lookup
regressions (numeric, edge and name keys, duplicate/loop/malformed witnesses).
Both kernel checkers passed. The new ordinary list theorem also passed the
managed fresh/continuation/reuse workflow on finitary axioms:
`build/proof-dev/list-map-empty/report.json` (16,848 exported steps cold,
4 on saved-result reuse). This is not a full repository test run.

The schema-level preparation counters and standalone assumption-isolated suites
made the source of the new cost explicit: list-library setup is shared, while
projection adapters themselves cost tens of calls. No new expression-handling
machinery or per-list cache was needed. The source-quiz/native unavoidability
consumers do not use these key maps, and retain their previous schema counts.

## Shared adjacent-summary constructors

The three sorted-summary models now use `adjacentSummaryFold(list,model)`,
where `model=(leafBody,comparisonBody)` contains one-context-argument bodies.
The leaf produces a summary `(flag,(first,last))`; the comparator receives a
pair of keys. Bodies are rebased with `ctxKeep` under the recurrence index.
The natural model retains its natural-valuedness flag and normalized endpoints;
edge/name leaves retain their original endpoints. No pair eta is assumed.

The common join is:

```
join((a,b),less) =
  (flag(a) && (flag(b) && let((last(a),first(b)),less)),
   (first(a),last(b)))
```

It is associative for **arbitrary** bodies and summaries, not just strict orders.
Its proof opens the three projections and applies Boolean associativity and one
commutativity instance. This is an ordinary kernel proof. A trial with general
Boolean search cost 5,204 cold calls; direct algebra costs 630. Graph replay
skips this currently unused preparation; it will be useful when proving the
common concat equation rather than assuming it.

Two fixed mathematical equations remain admitted:

```
fold(cons(x,0),model) = let(x,leafBody(model))
fold(concat(a,b),model) =
  ite(length(a)=0, fold(b,model),
    ite(length(b)=0, fold(a,model),
      join((fold(a,model),fold(b,model)),comparisonBody(model))))
```

Empty-fold is proved from empty length and its defining conditional. The
[compiler](summary-laws.c) instantiates these equations for each model, evaluates
only the leaf or boundary-comparison body, and folds residual applications back
to the existing consumer symbols. The recurrence itself stays folded. Six
specialized singleton/concat assumptions disappear; the existing three empty
summaries become small specializations of the proved empty-fold equation.
No per-list, per-key, per-length, per-graph or per-comparator admission is added.

This does **not** establish that adjacent comparisons imply uniqueness or bounds
for an arbitrary comparator. Those query laws retain their existing separate
admissions. A future generic query interface must explicitly require the
necessary order properties and relate valid leaf endpoints to actual values.

Isolated suite `--summary-laws-only`: two assumptions, 11 proved equations
(five ordinary, six conditional), both checkers; **42,867 generated calls /
28,103 exported steps / 263,567 bytes**. The foundation-only suite now checks
84 equations with no experimental assumptions: **620,646 calls / 412,182 steps /
4,114,508 bytes**.

| cf219, indexed + encoding | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Previous shared-map baseline | 771,331 | 549,967 | 5,556,345 |
| Shared summary constructors | 774,301 | 552,159 | 5,578,648 |
| Difference | +2,970 | +2,192 | +22,303 |

Four net assumptions removed for about 0.4% exported-step growth. Preparation
is 620,152 calls; outside preparation is 154,149 versus 154,165 before. Per-query
algorithms and theorem shapes are unchanged. Slots: 244,101 (+594). Latest
non-isolated timing: 0.495 generation CPU seconds, peak child RSS 116,884 KiB.
The input is identical; generic summary definitions change the snapshot prefix,
so byte identity is not expected. This is not a new 633-graph campaign total.

Reports: `build/four-color/generic-summary-final-cf219/{summary,comparison}.json`.
The isolated suite tests arbitrary comparator associativity and all three
constructor models; lookup regressions include duplicates, malformed keys,
alternate tree layouts and corrupted permutation witnesses. Both checkers also
validate the actual cf219 consumer. The complete targeted regression run passed: direct and indexed structural/
encoding replay, native quiz/local-bound/hubcap/presentation consumers (including
scoped presentations and typed splits), coloring/structure assembly, the four
isolated law suites, and lookup/order tests through length 128. Malformed
witnesses and corrupted proofs were rejected. This was not a full repository
`make check` or a new full-catalog survey.

## Shared query semantics (2026-11-22)

`validSummaryModel((leafBody,comparisonBody))` now defines the semantic
requirements previously implicit in twelve per-order query assumptions.
Writing `leaf(x)=let(x,leafBody)` and
`R(x,y)=roundBool(let(pair(x,y),comparisonBody))`, the contract is:

- for every x, if `roundBool(flag(leaf(x)))` then both endpoints of `leaf(x)`
  equal x;
- for every x, `!R(x,x)`;
- for every packed triple x,y,z, `R(x,y) && R(y,z) => R(x,z)`.

The bodies are correctly rebased with `ctxKeep` under their universal binders.
All three predicates use the ordinary finitary definitions. No totality or
pair eta is required. Rounding is explicit because consumers use these values
as ite conditions. False leaf flags allow arbitrary endpoints.

Four general admitted equations license the existing native results, always
under `validSummaryModel(model)` as well as the original local guard:

1. A successful summary and a query outside its endpoints imply count zero.
2. A successful summary and a present value imply count one.
3. Two successful, separated summaries imply intersection count zero.
4. A successful summary of the right concatenation lets intersection counts
   distribute over that concatenation.

Intersection counts occurrences in the LEFT input whose value occurs somewhere
in the right input; it is not the product of the two multiplicities. Hence the
fourth statement needs the right concatenation's uniqueness condition.

Three additional fixed assumptions certify the natural-, edge- and name-key
models. These are substantial mathematical obligations, now explicit. The
natural leaf's `eq(x,toNat(x))` flag ensures its normalized endpoints describe x;
edge/name leaves retain x itself. Their order proofs remain to be supplied.
The twelve old per-order query equations are no longer assumed.

[query-laws.c](query-laws.c) requires BOTH a generic law and the exact model
certificate, instantiates the law, and rewrites its guard using the certificate.
A bounded syntax memo shares repeated fold occurrences, folds them back to the
named summary, and evaluates only the two endpoint comparisons when present.
Native count, intersection, list-absence and length functions stay folded.
No concrete list is traversed. The four abstract guarded laws are excluded from
runtime recipe compilation; only their derived native consumer forms are used.

Cf219 generated calls per cached specialization (including its slot copy):

| Model | Count zero | Count one | Intersection zero | Right split |
|---|---:|---:|---:|---:|
| Natural | 284 | 84 | 300 | 73 |
| Edge | 281 | 80 | 299 | 68 |
| Name | 277 | 80 | 299 | 68 |

All are once-per-model preparation, not cost per lookup/query. A cold standalone
suite charges context/library preparation to the first comparator consumer;
that preparation is already shared with the constructor laws in cf219.

`--query-laws-only`: exactly seven assumptions and twelve derived equations;
**26,754 generated / 17,571 exported / 164,312 bytes**, both checkers.

| cf219, indexed + encoding | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Previous shared-summary baseline | 774,301 | 552,159 | 5,578,648 |
| Shared query interfaces | 776,520 | 552,937 | 5,586,911 |
| Difference | +2,219 | +778 | +8,263 |

Five net assumptions removed for about 0.14% certificate growth. Preparation
is 622,385 calls; outside preparation falls from 154,149 to 154,135. Slots:
244,625 (+524). Latest generation CPU: 0.558 seconds; peak child RSS: 117,772 KiB.
Timings are not an isolated benchmark. Input and consumer theorem shapes are
unchanged; the newly defined semantic contract changes the snapshot prefix.
This is not a new full-catalog campaign.

Reports: `build/four-color/generic-query-final-cf219/{summary,comparison}.json`.

Validation: both checkers on the isolated query suite and cf219; all existing
constructor/foundation suites; direct/indexed structural and encoding replay;
lookup tests through 128; native unavoidability consumers including scoped
presentations and typed splits; coloring/structure assembly; corrupted proof
and malformed witness rejection. Final opacity/dependency-accounting adjustments were rechecked with all
isolated suites and cf219; the challenge and proof remained byte-identical
(`generic-query-final-cf219/final-check.json`).

The supplementary `tests/test-four-color-query-model.py` exhausts 152 models
(all 19 strict partial orders on three values, each with eight leaf-validity
masks) and 93,784 bounded query cases. It also checks explicit counterexamples
when faithfulness, irreflexivity, or transitivity is removed. These host tests
help review the admitted contract; they are NOT kernel evidence. No full
repository `make check` or new 633-graph survey was performed.


## Proved model leaves and explicit order premises (2026-11-22)

`validSummaryModel(M)` now factors into two named definitions:

- `faithfulSummaryLeaf(p0(M))`: whenever the leaf flag rounds to true, both
  endpoints equal the original input.
- `strictSummaryOrder(p1(M))`: the rounded comparison is irreflexive and
  transitive. Its bound pair is preserved under the internal quantifiers;
  transitivity quantifies a single packed triple.

This preserves the previous contract; it neither assumes pair eta nor weakens
order validity. [model-laws.c](model-laws.c) proves both concrete leaf families.
For normalized naturals the flag is `eq(x,toNat(x))`, so equality symmetry alone
proves both endpoints; no arithmetic or valid-output theorem is required. The
identity leaf `(true,(x,x))` uses reflexivity and is shared by edge and name
orders. The three complete model-validity certificates are then kernel
conjunctions of leaf faithfulness and the supplied strict-order theorem. All
premise endpoints are checked exactly before use.

The previous three model admissions have become three **order-only** admissions;
the total number of assumptions remains 63. This is a reduction in their
mathematical content, not a reduction in the admission count. Proving/sharing
strict-order facts (natural order, lexicographic products and bit-list order)
remains the next obligation. The four generic query laws remain admitted.

Measured cf219, same indexed structure+encoding input and optimized build:

| Measurement | Before | After | Change |
|---|---:|---:|---:|
| Generated calls | 776,520 | 778,718 | +2,198 |
| Exported steps | 552,937 | 554,197 | +1,260 |
| Certificate bytes | 5,586,911 | 5,599,729 | +12,818 |
| Schema preparation calls | 622,385 | 624,583 | +2,198 |
| Outside preparation | 154,135 | 154,135 | 0 |
| Theorem slots | 244,625 | 244,956 | +331 |

Leaf preparation costs 1,225 calls (natural) and 793 calls (identity), and each
model assembly costs 83–84. These are generation costs in this preparation
order, not additive exported costs. Every native query adapter retains its
previous call count. Generator CPU was 0.496 s, peak child RSS 117,436 KiB;
timings are not isolated. Reports and comparison:
`build/four-color/model-validity-final-cf219/{summary,comparison}.json`.

The zero-admission suite checks all 86 ordinary equations, including both leaf
families: 622,923 generated / 413,498 exported / 4,128,112 bytes. The isolated
query suite checks 17 derived equations against seven assumptions (four query
laws, three strict orders): 29,691 generated / 19,145 exported / 179,217 bytes.
Both pass both checkers. The providers still use ordinary named theorem getters
and scratch lifetimes, with no new per-graph assumptions or runtime unfolding.

Workflow: exact endpoint checks caught an evaluation-view mismatch during
universal introduction. The proof now opens only the leaf while matching its
endpoints, keeps `toNat` folded, and restores the same leaf view for quantifier
introduction. Explicit equality-roundedness avoids unfolding the normalizer.
No general search-budget increase or context-engine change was needed.

Verification also passed direct/indexed structure and encoding, lookup/order
queries through length 128, finite-model contract tests, all native consumer
regressions (quiz, local/guarded bound, hubcap, scoped presentation, typed split),
and two combined coloring/structure fixtures. Corrupt witnesses remain rejected.
A final binder-metadata correction produced a byte-identical kernel certificate
and identical measured costs; the final cf219 dump passed both checkers again.
Compact logs are beside the report. No new 633-graph campaign or full repository
`make check` was run. Workspace remains about 2.2 GB; trial dumps were deleted.


## Natural and edge order certificates (2026-11-22)

[order-laws.c](order-laws.c) removes `summary-order-0-strict` and
`summary-order-1-strict` from the assumption snapshot. No definition or ordinary
axiom changes were needed.

The mathematical proof is:

1. Rewrite `a in toNat(b)` as `natural(b) && a in b`. Only the normalizer's
   outer definition, membership in the empty set, and ite/Boolean laws are
   involved. The left argument is **not** clamped.
2. Irreflexivity follows from the library theorem `a not in a`.
3. If `lt(a,b)` and `lt(b,c)`, the latter gives `natural(c)`, hence an ordinal
   and transitive set. The shared `set_theory_transitive_member` recipe gives
   `a in c`; combine with `natural(c)` and fold the comparator.
4. A lexicographic edge comparison has four transitivity cases. Strict/strict
   uses component transitivity; strict/equal and equal/strict transport the
   comparison through equality; equal/equal combines equality transitivity with
   the other component's order. Irreflexivity reduces both component comparisons
   to false. This uses neither totality nor pair eta on arbitrary objects.
5. Close the two universal blocks in `strictSummaryOrder`, with a single packed
   triple for transitivity. The existing model and query adapters consume these
   ordinary certificates unchanged.

The guarded-membership characterization is a shared two-argument recipe.
The raw natural irreflexivity and transitivity statements have named, checked
`lemma_require` entries. Their witness-specific applications stay in scratch;
the edge proof instantiates the same retained laws. Equal-head transport uses
`fol_object_congruence`, preserving the named comparator through its context law.
This avoids expanding set operations to force the low-level equality-congruence
helper to accept them. The fixed four-case lexicographic helper can also serve
the later name-order proof; no sequence induction is performed here.

Optimized cf219, same indexed structure+encoding input:

| Measurement | Previous model proofs | With order proofs | Change |
|---|---:|---:|---:|
| Generated calls | 778,718 | 786,992 | +8,274 |
| Exported steps | 554,197 | 560,408 | +6,211 |
| Certificate bytes | 5,599,729 | 5,662,428 | +62,699 |
| Schema preparation | 624,583 | 632,859 | +8,276 |
| Outside preparation | 154,135 | 154,133 | -2 |
| Theorem slots | 244,956 | 246,421 | +1,465 |

Natural-order preparation owns 3,736 generated calls; edge-order preparation
owns 4,801, in this build order. Raw-rule sharing reduced the first combined
implementation from 789,823 calls / 562,673 steps / 5,685,635 bytes to the above:
**2,831 calls / 2,265 steps / 23,207 bytes saved**. This is actual exported work,
not only work discarded by export. Mathematical background is shared across
queries/graphs in a combined recording; no new full-catalog total is claimed.

The zero-admission suite checks 90 equations: 631,947 generated / 419,963 exported
/ 4,193,406 bytes. Query-only checks 19 derived equations against five explicit
assumptions: 43,752 generated / 29,184 exported / 273,531 bytes. Both checkers
passed. The remaining model order is `nameKeyLess`; its bit-list order requires
a sequence argument and is still explicitly admitted. Full 4CT remains open.

Reports: `build/four-color/strict-orders-final-cf219/`. Earlier
`natural-order-cf219`, `edge-order-cf219`, and `shared-order-cf219` retain only
small reports for the staged comparisons; trial certificate/dump artifacts
are removed.

Validation also passed direct/indexed structure and encoding, lookup/order tests
through size 128, finite contract-model tests, native quiz/local/guarded-bound/
hubcap/scoped-presentation/typed-split regressions, and combined coloring/structure
assembly. Malformed witnesses and corrupted certificates remain rejected.
The final cf219 proof is byte-identical to the shared-rule measurement above;
input hash and lookup options match the comparison baseline. Final measured
CPU was 0.653 s with reported child peak RSS 143,792 KiB (concurrent regression
work; the earlier identical proof ran in 0.527 s / 118,512 KiB). No isolated
performance claim is made. No full `make check` or new 633-graph survey was run.

Workflow: the cheap natural-order route was found by inspecting the comparator
and existing transitive-set interface instead of importing integer arithmetic.
The main integration friction was trying raw equality congruence on a set-based
operator; the existing binder-aware congruence API resolved it without changing
core logic. The preparation report then exposed repeated natural-order proofs,
which were replaced by retained named rules. Workspace remains about 2.2 GB.


## Diagonal bit scan and composed name order (2026-11-22)

[bit-order.c](bit-order.c) proves `!bitListLess(a,a)` by weak natural induction
on the scan depth. Its initial value is `lt(length(a),length(a))`, already false.
At each step, both observed entries are identical, so equality reflexivity
selects the previous value. If the index is outside the right list, the step
returns false as well. Thus the invariant holds without a bit-element, list,
or index-bound assumption. The final application uses the proved fact that
list length is natural. Empty and invalid lists are included.

The proof uses ordinary `nat-recursion-zero`, `nat-recursion-successor`, and
`nat-weak-induction`; these are fetched before local folds. The shared natural
order rule proves the initial comparison false. Operators for indexing,
subtraction, length and the scan remain folded throughout. No subtraction,
index-membership or entry-type calculation is needed in the invariant proof.

[order-laws.c](order-laws.c) then proves name-order irreflexivity and assembles
its complete strict-order certificate from **one bit-list transitivity premise**.
The two auxiliary comparators are shared defined terms, not opaque symbols:
`eq(x,0) && eq(y,1)` for tags and a lexicographic pair of bit-list comparisons.
A tag cannot be both 0 and 1; tag transitivity follows by contradiction at the
middle tag. The existing four-case lexicographic argument is applied twice,
with equality transported through the folded comparator using the binder API.
Neither pair eta nor totality is assumed. The actual runtime name comparator
and its recipes remain unchanged.

The strict-order contract rounds its comparisons. Rather than assume that the
recursive bit scan already has a rounded result, the proof rounds its proved
Boolean formulas and distributes rounding through the Boolean connectives.
This proves exactly the rounded contract while leaving general bit-scan
roundedness unneeded. The remaining admitted raw transitivity equation is:

```
(bitListLess(a,b) && bitListLess(b,c)) -> bitListLess(a,c)
```

The three values are packed into X. It is independent of every graph, concrete
list and query. The name-order assumption has been removed, but the admission
**count remains 61** because bit transitivity now occupies its place. This is
not a claim that bit transitivity or the full four-color theorem is proved.

cf219, same input/options and optimized build:

| Measurement | Previous orders | Current | Change |
|---|---:|---:|---:|
| Generated calls | 786,992 | 798,372 | +11,380 |
| Exported steps | 560,408 | 568,586 | +8,178 |
| Certificate bytes | 5,662,428 | 5,745,562 | +83,134 |
| Schema preparation | 632,859 | 644,229 | +11,370 |
| Outside preparation | 154,133 | 154,143 | +10 |
| Theorem slots | 246,421 | 248,331 | +1,910 |

Generation took 0.518 CPU s; reported child peak RSS was 119,836 KiB (not an
isolated timing benchmark). In that preparation order, bit irreflexivity takes
4,303 calls, name irreflexivity 1,021, and conditional name order 7,659. The
name-irreflexivity theorem is retained and instantiated at the order witness;
this saved 712 generated calls and 24 exported steps versus repeating its
proof. The exported saving is small, but the retained mathematical interface
also prevents future consumers from rebuilding its composition argument.

The foundation-only suite checks 92 equations with **zero experimental
assumptions**: 637,386 generated / 423,398 exported / 4,228,127 bytes. Query-only
checks 22 derived equations against five assumptions: 464,089 generated /
310,741 exported / 3,086,359 bytes. Its substantial cold increase prepares
natural recursion/induction, which the full structural run already needed.
Do not attribute that cold prerequisite cost to the 4,303-call invariant
application in cf219. Both suites pass both checkers.

Reports: `build/four-color/name-order-shared-cf219/`. The checked intermediate
`bit-irreflexive-cf219` showed that its unused proof was initially pruned; the
final name certificate now consumes it. Large trial dumps/certificates are
removed. No new full-catalog cost is claimed.

Workflow: induction and counterexample evaluation need consistent folding
scopes. Restoring the natural-predicate fold before universal elimination
avoided expanded ordinal/quantifier comparisons. The order compiler also
needed explicit Boolean rounding for the recursive comparator; proving the
rounded formulas avoided an unnecessary independent closure theorem.

Targeted verification additionally passed direct/indexed structural and encoding
replay, lookup/order cases through length 128, finite contract-model tests,
native quiz/local-bound/guarded-bound/hubcap/scoped-presentation/typed-split
regressions, and both combined coloring/structure fixtures. Corrupted witnesses
and certificates remain rejected. Compact logs accompany the latest report.
No full repository `make check` or new all-633 campaign was run. Workspace is
about 2.2 GB after removing the trial dumps.


## Empty comparisons and singleton summaries (2026-11-22)

Four fixed equations now have ordinary finitary proofs in `structural-laws.c`:

- `at(cons(a,b),0) = a`: list validity removes `toList`; the cons length law
  and the natural-ordinal zero law establish the bound; the existing function
  application theorem supplies the head. This is a retained named rule, reused
  by the summary proof rather than deriving the lookup again.
- `bitLess(0,b) = !eq(length(b),0)`: empty length and recursion-zero reduce the
  scan to `0 in length(b)`. List length is natural, so the existing ordinal-zero
  theorem gives the exact Boolean equation.
- `bitLess(cons(a,b),0) = 0`: expose only the final successor scan step. Its
  bound test is membership in the empty set, hence false. The previous scan and
  entry values are not evaluated. Operation folds keep that boundary compact.
- `summary(cons(a,0),model) = let(a,p0(model))`: the length is one; the initial
  empty test is false; truncated subtraction `1-1` is zero. Recursion-zero then
  returns the initial leaf body at the head. The small subtraction calculation
  uses natural recursion and union of a natural successor, not integer algebra.

These statements accept arbitrary elements, tails and model bodies. There is
no new bit-validity or strict-order assumption. Natural/edge/name singleton
adapters now specialize a proved equation. Only summary concatenation remains
assumed in the isolated summary suite. The bit-transitivity first-difference
argument was investigated but is still open; this milestone does not claim it.

Matched cf219, indexed orbits with encoding, fresh finitary base:

| Metric | Previous name-order milestone | Boundary laws | Change |
| --- | ---: | ---: | ---: |
| Generated calls | 798,372 | 852,115 | +53,743 |
| Exported steps | 568,586 | 592,151 | +23,565 |
| Certificate bytes | 5,745,562 | 5,984,672 | +239,110 |
| Schema preparation | 644,229 | 697,974 | +53,745 |
| Outside preparation | 154,143 | 154,141 | -2 |
| Theorem slots | 248,331 | 256,341 | +8,010 |
| Generation seconds | 0.510 | 0.644 | +0.134 |

The added certificate background is 4.16%, independent of graph size and
shareable across graphs. Preparation attribution is exclusive by schema:
`at-head` owns 54,978 calls including lazy named library prerequisites;
`bit-less-empty` 334; `bit-less-right-empty` 805; and
`summary-fold-singleton` 708. These are not per-lookup costs or separate exported
costs. Later consumers reuse the background. The generated/exported delta
includes preparation discarded by dependency export. Reported child peak RSS
was 122,648 KiB (the runner's cumulative child maximum, not isolated RSS).
No new full-catalog cost is claimed.

The isolated ordinary suite checks **99 equations, zero admissions**:
692,131 calls / 448,195 steps / 4,479,584 bytes. The isolated summary suite
checks 12 equations (9 ordinary, 3 conditional) from **one** assumption:
636,459 calls / 413,808 steps / 4,129,294 bytes. Its cold cost includes natural
recursion and list background already present in full graph replay. Bulk/map
suites and the conditional query suite are unchanged; the latter still uses
four general query laws plus bit transitivity.

Workflow: exact schema endpoint checks caught a preparation-order alias issue:
a saved theorem used an explicit `toNat(X,X)` node created before its unary
property was registered. The normalization helper now proves the small argument
conversion while keeping the natural predicate folded. Both the fresh summary
suite and the full preparation sequence exercise this case. No broad definition
normalization or extra assumptions were needed.

Reports and compact logs: `build/four-color/boundary-laws-cf219/`. Trial binary
artifacts are removed after checks; workspace remains about 2.2 GB.

Verification also passed the indexed/direct structure and encoding suites,
native quiz/match/local-bound/guarded-bound/hubcap/scoped-presentation/typed-split
consumers, and combined coloring/structure assembly with corrupt-witness tests.
The assembly test's old expected proof count was updated from 68 to 69 (23
admissions) after replacing `at-head`; certificates had already checked. Lookup
regressions through size 128 and the finite query-model test passed. No full
`make check` or new 633-graph survey was run.


## List-map laws from the ordinary function interface (2026-11-22)

`list-map-cons` and `list-map-concat` are no longer admissions. Six new named
list-library theorems provide validity, length, indexed evaluation, singleton,
concatenation and cons. No operation definition or 4CT consumer equation changed.
All arguments retain their existing normalization; the body is arbitrary and
binds one element. This uses finitary axioms only.

The proof plan is deliberately nonrecursive. Mapping is a `functionGraph`,
so its domain is exactly the normalized input length. The indexed-value law
supplies `let(graphApply(toList(input),index),body)`. To prove concatenation,
compare the two valid functions on the same domain. The established natural
interval partition separates left indices from shifted right indices. Apply
map evaluation and the existing concatenation value laws on each side. Finally,
cons is just concatenation with a singleton; it reuses the two proved laws.
There is no second list induction or elementwise certificate traversal.

The constructors live in the ordinary list library (`prover/lists/maps.inc`,
sharing its existing helpers), with challenge definitions in `definitions/lists.c`.
Getters retain each named theorem. Key-map adapters remain fixed-size consumers:
group cons/concat take 69/42 generated calls, edge cons/concat 101/48 in the
cf219 run, including recipe instantiation. Library and experimental schemas can
retain different `p0(X,X)`/`p0` nodes; the adapter proves this small conversion
while keeping map/cons/concat folded. Endpoint validation remains exact.

Matched cf219, indexed orbits and encoding, fresh finitary base:

| Metric | Boundary laws | Map laws | Change |
| --- | ---: | ---: | ---: |
| Generated calls | 852,115 | 895,281 | +43,166 |
| Exported steps | 592,151 | 632,435 | +40,284 |
| Certificate bytes | 5,984,672 | 6,392,595 | +407,923 |
| Schema preparation | 697,974 | 741,141 | +43,167 |
| Outside preparation | 154,141 | 154,140 | -1 |
| Slots | 256,341 | 262,699 | +6,358 |
| Generation seconds | 0.644 | 0.647 | +0.003 |

Added bytes are 6.82%, consisting of shared mathematical preparation. This is
not an all-graphs estimate. The first schema (`list-map-cons`) loads its
prerequisites and owns 43,133 calls; the subsequent `list-map-concat` schema
retrieval/conversion costs 35. Reported child peak RSS: 134,172 KiB (cumulative
runner child maximum, not an isolated process measurement).

The independent ordinary list-development run separates the new builders:

| Builder | Own generated calls | Named prerequisites | Exported continuation steps |
| --- | ---: | ---: | ---: |
| map valid | 820 | 29,418 | 21,630 |
| map length | 186 | 0 | 154 |
| map value | 549 | 9,557 | 4,370 |
| map singleton | 497 | 37,027 | 27,095 |
| map concat | 8,321 | 247,483 | 174,232 |
| map cons | 155 | 0 | 123 |

The large cold concat prerequisite count is existing arithmetic/list/function
preparation; it is not the cost of the extensionality argument itself. These
columns belong to the stated sequential run and are not per-lemma exported
costs independent of state. Each saved-result reuse costs four exported steps.
Reports: managed `build/proof-dev/list-map-verified/report.json` (retention may
retire this path; use `proof-dev.py latest lists`) and the cf219 directory above.

The ordinary 105-equation suite checks without experimental assumptions:
735,936 generated / 488,685 exported / 4,889,535 bytes. The isolated map suite
checks nine equations without admissions: 652,477 / 435,989 / 4,354,277 bytes.
Its cold setup includes background already shared in the full recording.
Bulk, summary and query suites retain their previous counts and costs.

Workflow: the first ordinary proofs passed immediately. The 4CT boundary
rejected projection aliases, exposing precisely the conversion needed; no
unfolding-budget increase or weaker assertion was used. The existing list
function-extensionality, interval and binder APIs avoided another recursive
proof. All six new challenges passed fresh/continuation/reuse checking.

All 52 list challenges passed fresh/continuation/reuse checks and definition
round-trip tests with finitary axioms. The structural ordinary/bulk/map/summary/
query suites passed both checkers. Targeted direct/indexed structure and
encoding, native quiz/match/local/guarded/hubcap/presentation/scoped/typed-split,
combined coloring/structure, and lookup tests passed, including corrupt inputs.
No full `make check` or all-633 survey was repeated. Compact logs and verification
metadata are in `build/four-color/map-laws-checked-cf219/`; experimental binary
artifacts were removed. Workspace remains 2.2 GB.


## Scalar successor interface (2026-11-22)

Ten fixed equations now have ordinary proofs. Write `S(x)=ordSucc(toNat(x))`,
`N(x)=toNat(x)` and `lt(a,b)=in(a,N(b))` (the first argument is not clamped):

- `eq(0,S(x))=0`, `eq(S(x),0)=0`: successor nonemptiness and equality symmetry.
- `eq(S(x),S(y))=eq(N(x),N(y))`: ordinal-successor injectivity in one direction,
  binder-aware congruence in the other. Boolean implication antisymmetry gives
  the exact equation directly; no extra proposition-equality conversion.
- `eq(1,0)=0`, `eq(0,1)=0`: equality elimination into Boolean implication and
  elementary Boolean equations. No new distinctness assumption.
- `lt(0,S(x))=1`: a natural ordinal is zero or contains zero. Successor membership
  then gives the result. This fact is retained once and reused for head lookup.
- `lt(S(x),0)=0`: membership in the empty set.
- `lt(S(x),S(y))=lt(N(x),N(y))`: the ordinary ordinal-successor comparison law,
  with normalization and natural-to-ordinal evidence supplied explicitly.
- `add(S(x),y)=S(add(N(x),y))`: the existing normalized natural-recursion
  successor rule evaluated under folded arithmetic operations.
- `sub(x,0)=N(x)`: natural recursion's initial-value equation.

The scalar adapter lives in `scalar-laws.c`; addition/subtraction use the
existing structural recursion provider. Its interface still has the exact old
endpoints. The intermediate chaining helper uses bounded `fol_match`, not fallback
normalization. The final alias conversion keeps comparison and normalization
operations folded. Retained zero-in-successor statements establish the unary
convention before constructing their cache key; otherwise later preparation
could change an explicit `S(X,X)` application into the bare unary operation.
Theorems store actual kernel evidence for every conversion.

Matched cf219, indexed orbits and encoding, fresh finitary base:

| Metric | Map laws | Scalar laws | Change |
| --- | ---: | ---: | ---: |
| Generated calls | 895,281 | 918,847 | +23,566 |
| Exported steps | 632,435 | 640,429 | +7,994 |
| Certificate bytes | 6,392,595 | 6,477,271 | +84,676 |
| Schema preparation | 741,141 | 764,709 | +23,568 |
| Outside preparation | 154,140 | 154,138 | -2 |
| Slots | 262,699 | 264,336 | +1,637 |
| Generation seconds | 0.647 | 0.612 | -0.035 |

The timing difference is a single-run observation, not an established speedup.
The added 1.32% certificate size is shared mathematical background. Source
order shifts attribution: zero-in-successor now owns 48,894 calls including
previously delayed ordinal background; head lookup drops to 32,785. Successor
injectivity owns 11,803 calls, successor comparison 13,166, and the addition step
23,691, all including lazy library prerequisites. Summing these as *new* costs
would double-count work previously prepared elsewhere. Tiny adapters include
successor/zero order (35 calls), subtraction-zero (58), and Boolean inequality
(111/109). The generated/exported increase differs because named preparation
can generate valid intermediate/background facts not used by the final export.
No new per-numeral or per-graph cache was introduced. Child peak RSS reported
134,796 KiB, the runner's cumulative child maximum rather than isolated RSS.

The foundation-only certificate now has **115 equations, zero admissions**:
760,268 calls / 496,794 steps / 4,972,903 bytes. Bulk, map and query isolated
suites retain their costs. The shared head-lookup rule also saves 28 exported
steps in the isolated singleton-summary suite (413,780 steps / 4,129,018 bytes).
All pass both checkers. The indexed inventory is
184 = 114 ordinary + 25 conditional + 45 still admitted.

Reports and compact logs: `build/four-color/scalar-laws-cf219/`.
No full 633-graph campaign or `make check` is claimed. Trial binary artifacts
are removed after checking, keeping workspace use around 2.2 GB.

Targeted direct/indexed structure and encoding, native quiz/match/local-bound/
guarded-bound/hubcap/presentation/scoped-presentation/typed-split, combined
coloring/structure assembly, and lookup regressions all passed. The finite
query-model test also passed (152 models / 93,784 checks). Native and assembly
regressions retain their malformed/corrupted witness checks. The combined
assembly expectation is now 79 proved / 13 admitted schemas in its smaller
nonindexed structural interface; its total schema count is unchanged.


## Arithmetic bridge and zero fixed point (2026-11-22)

[arithmetic-laws.c](arithmetic-laws.c) proves two more interface equations without
experimental assumptions. The structural addition definition iterates `natSucc`
starting at `toNat(Y)`, on its first argument. A single natural induction proves
both naturalness of this iterate and agreement with `intAdd(n,toNat(Y))`.
The base uses integer zero/normalization; the step uses integer successor/addition
compatibility and successor agreement on the preceding natural value. This
avoids importing order or re-proving integer algebra. The named bridge is
`lemma.fourcolor.arithmetic.add-natural.v1`. Applying it to list lengths and
`list-concat-length` yields the exact existing `length-concat` replay equation.

A separate named invariant, `lemma.fourcolor.arithmetic.subtract-from-zero.v1`,
proves `natural(n) => structureSubtract(0,n)=0`: its initial value is zero, and
its step is `bigunion(0)=0`. Specialize at `natSucc(Y)` for the replay interface.
The unguarded successor statement does not assume arbitrary inputs are naturals.

| cf219 indexed + encoding | Scalar baseline | Current | Difference |
|---|---:|---:|---:|
| Generated calls | 918,847 | 925,131 | +6,284 |
| Exported steps | 640,429 | 643,329 | +2,900 |
| Certificate bytes | 6,477,271 | 6,505,970 | +28,699 |
| Schema preparation calls | 764,709 | 770,994 | +6,285 |
| Outside preparation | 154,138 | 154,137 | -1 |
| Theorem slots | 264,336 | 265,413 | +1,077 |
| Generation seconds | 0.612024 | 0.626159 | +0.014135 |

Both runs use the same input hash and options; these are single-run timings.
The final run reports 133,532 KiB child peak RSS (the runner's cumulative child
maximum, not isolated per-stage memory). Runtime unfolds remain zero. The
addition-only trial exported 643,307 steps / 6,505,745 bytes. Most of the zero
fixed-point proof is pruned from cf219, whose used dependencies do not need it;
it is independently exercised by the foundation conjunction. Its preparation
is fixed library work, not a per-list or per-graph scan.

The 117-equation admission-free foundation suite uses 766,667 generated calls,
501,615 exported steps and 5,020,940 bytes. All isolated bulk/map/summary/query
suites also pass both checkers, with unchanged costs. The indexed full inventory
is 116 ordinary + 25 conditional + 43 admitted equations. See
`build/four-color/arithmetic-laws-final-cf219/` for compact measurements and logs.

The main implementation friction was a fold boundary: evaluating the recursion
step without a binder-aware `naturalRecursion` fold expanded it into membership
recursion. Keeping that operation folded made the previous iterate match its
named view directly. Existing bounded term diagnostics identified this without
larger normalization budgets. No new tooling or ordinary axiom changes.

Verification also passed `check-four-color-indexed-orbits`,
`check-four-color-direct-structure`, `check-four-color-native-consumers`, and
`check-four-color-structure-assembly`: malformed/corrupted inputs, native quiz/
match/local/guarded/hubcap consumers, scoped presentations, typed splits, and
combined coloring/structure fixtures. No full `make check`, saved-theory reuse
campaign, or 633-graph rerun was performed. Diagnostic dumps/proofs were removed;
workspace remains about 2.2 GB. No token telemetry was available.


## Successor cancellation and total tail access (2026-11-22)

Two more admissions are ordinary proofs, with unchanged replay equations:

- `subtract-successors`: `sub(natSucc(X),natSucc(Y))=sub(toNat(X),toNat(Y))`.
  The named invariant `lemma.fourcolor.arithmetic.subtract-successors.v1` is
  `natural(n) => sub(natSucc(X),ordSucc(n))=sub(toNat(X),n)`. The base applies
  the predecessor equation for a natural successor; the induction step applies
  bigunion to both preceding values. Both subtraction inductions now share the
  semantic recurrence-step helper. No signed-order or extra closure theory.
- `at-tail`: `at(cons(X0,X1),natSucc(Y))=at(X1,toNat(Y))`. Bounds agree by
  ordinal successor comparison and naturalness of the tail's length. Inside
  that bound use `list-cons-tail-value`; outside, both sides are zero. Its
  guarded equality rewrites just the true branch of the surrounding ite.
  In particular, no graphApply value outside its domain is assumed.

The ordinary list challenge `list-cons-tail-value` has X=(head,tail), Y=index:
`Y in length(X1) => graphApply(cons(X0,X1),ordSucc(Y)) = graphApply(toList(X1),Y)`.
Its proof reuses concat-right evaluation, singleton length, and natural
successor/addition. Fresh and continuation builds both spend 956 target calls;
fresh prerequisites cost 281,156 calls. The fresh certificate is 194,939 steps /
1,896,937 bytes; saved-result reuse is four steps / 40 bytes. Those cold library
costs are not an incremental cf219 cost, whose prerequisites already exist.
The report is `build/proof-dev/list-cons-tail-value-checked/report.json` (subject
to managed retention); the compact full-list test log is retained with cf219.

| cf219 indexed + encoding | Arithmetic baseline | Current | Difference |
|---|---:|---:|---:|
| Generated calls | 925,131 | 929,775 | +4,644 |
| Exported steps | 643,329 | 644,106 | +777 |
| Certificate bytes | 6,505,970 | 6,513,817 | +7,847 |
| Schema preparation calls | 770,994 | 775,639 | +4,645 |
| Outside preparation | 154,137 | 154,136 | -1 |
| Theorem slots | 265,413 | 266,045 | +632 |
| Generation seconds | 0.626159 | 0.718862 | +0.092703 |

Input hash/options match. Timings are single observations, not an optimization
claim. Evaluation/encoding calls and the zero runtime-unfold count are unchanged.
The admission-free foundation conjunction is now 119 equations, 771,459 generated
calls / 504,351 exported steps / 5,048,735 bytes. Both checkers accept it and the
unchanged isolated bulk/map/summary/query suites. The indexed inventory is
118 ordinary + 25 conditional + 41 admitted equations.

The existing named theorem/fold interfaces made these proofs straightforward:
no new diagnostics or increased normalization budgets were needed. The ordinary
list-value lemma is in the list library, while total-accessor adaptation stays
in `index-laws.c`. Detailed reports: `build/four-color/index-laws-cf219/`.

All 53 list challenges passed fresh/continuation/reuse verification, definition
round-trips and finitary-only checks. Structural verification also passed
`check-four-color-indexed-orbits`, `check-four-color-direct-structure`,
`check-four-color-native-consumers`, and `check-four-color-structure-assembly`,
including malformed/corrupted inputs, scoped presentations and typed splits.
The cf219 runner reports 135,352 KiB child peak RSS (a cumulative child maximum,
not isolated per-stage memory). Diagnostic dumps/proofs were deleted; workspace
remains about 2.2 GB. No full catalog run or token telemetry.


## Right-offset lookup and natural translation (2026-11-22)

The exact `at-concat-right` equation is now proved:
`at(concat(X0,X1),structureAdd(length(X0),Y)) = at(X1,Y)`.
Normalize the offset to `n=toNat(Y)`, let `l=length(X0), m=length(X1)`, and use
the existing addition bridge to identify its index with `intAdd(l,n)`.
The ordinary interval theorem supplies naturalness of that sum. The new
arithmetic challenge `natural-add-membership`, with X=(a,b), Y=c, states
`((natural(a) && natural(b)) && natural(c)) =>
 eq(in(intAdd(c,a),intAdd(c,b)),in(a,b))`.
Its induction on c uses integer successor/addition compatibility and ordinal
successor comparison. It is independent of signed-order/minimum lemmas.

Apply that theorem at (n,m),l to identify the bound on both sides, including
when n is outside m. Under this bound the existing `list-concat-right-value`
theorem identifies the function values. The shared `selected_branch` helper
rewrites only the true branch of ite; both false branches remain zero.
No claim is made about graphApply outside its domain. A separate bridge for
truncated subtraction is still needed for general `at-concat`.

The new arithmetic theorem passes fresh, continuation and saved-result reuse.
Fresh: 266,108 generated calls (260,219 named preparation / 5,879 target / 10
outside), 184,101 exported steps / 1,790,328 bytes. Reuse: four exported steps /
40 bytes. These cold prerequisite costs are already largely present in cf219.
In the initial comparison, replacing two binder-based membership congruences by one native binary
congruence saved 520 generated calls / 415 steps / 3,956 bytes on this same
challenge. The final saved-state/fresh/reuse report is
`build/proof-dev/natural-add-membership-refold/report.json` (managed retention).

| cf219 indexed + encoding | Tail-lookup baseline | Current | Difference |
|---|---:|---:|---:|
| Generated calls | 929,775 | 935,234 | +5,459 |
| Exported steps | 644,106 | 647,780 | +3,674 |
| Certificate bytes | 6,513,817 | 6,551,330 | +37,513 |
| Schema preparation calls | 775,639 | 781,100 | +5,461 |
| Outside preparation | 154,136 | 154,134 | -2 |
| Theorem slots | 266,045 | 266,911 | +866 |
| Generation seconds | 0.718862 | 0.726587 | +0.007725 |

Input hash/options match. Timings are single observations, not a speedup claim.
The runner reports 134,536 KiB child peak RSS (a cumulative child maximum, not
isolated per-stage memory). Evaluation and encoding calls are unchanged; runtime
unfolds remain zero. The 120-equation admission-free foundation conjunction
uses 777,558 calls / 508,036 steps / 5,086,354 bytes. Both checkers also accept the
unchanged isolated bulk/map/summary/query suites. Indexed inventory:
119 ordinary + 25 conditional + 40 admitted equations.

The long arithmetic continuation exposed a saved-state representation issue:
some laws retained an expanded intAdd body. The existing `addition_translation`
adapter now preserves the named inner sum, and `interval_sum_number` refolds
only the exact known addition application in a naturalness fact. No general
unfolding or larger budgets were used. A targeted continuation from an existing
ordered-ring/interval theory checks the fix: 27,364 calls (21,541 named
prerequisites / 5,817 target / six outside), 18,796 steps / 243,322 bytes.
The full arithmetic test now passes all 129 definitions/proofs and its long
saved-state continuation. Its expected count was updated for the new theorem. The new theorem is in the arithmetic
library, not a separate 4CT arithmetic theory. Compact reports and logs:
`build/four-color/concat-right-final-cf219/`.

Broad structural tests passed: direct/indexed structure and encoding, native
quiz/match/local/guarded/hubcap consumers, scoped presentations, typed splits,
and structural/coloring assembly, including malformed/corrupted inputs. These
ran before the saved-state conversion fix; afterward the final foundation suites
and fresh cf219 were independently rechecked. No full `make check` or catalog
rerun. Diagnostic dumps/proofs were deleted; workspace remains about 2.2 GB.
Token telemetry is unavailable.

## Total concatenation lookup (2026-11-22)

Removed `at-concat` with the exact existing equation:

```
at(concat(a,b),y) = ite(lt(toNat(y),length(a)),
                       at(a,toNat(y)),
                       at(b,subtract(toNat(y),length(a))))
```

This is total: there is no valid-index hypothesis, and graphApply is never
assumed to return zero outside its domain. Let n=toNat(y), l=length(a).
For n in l, interval inclusion and `list-concat-left-value` give the first
branch. Otherwise the new arithmetic challenge `natural-add-remainder` gives
k in succ(n) with n=intAdd(l,k). It follows directly from the two existing
interval decompositions (first succ(n)+l, then l+succ(n)), union membership,
and an image witness. Its statement is:

```
(natural(X) && natural(Y)) && !(X in Y)
  => existsAnd (b. b in succ(X)) (b. X = intAdd(Y,b))
```

A named structural recurrence theorem proves
`natural(k) && natural(l) => subtract(intAdd(l,k),l)=k` by induction on l,
using the already proved successor cancellation. Then `at-concat-right`
handles the second branch, including k beyond the suffix length. Two guarded
equalities are merged directly through ite. No signed-order/subtraction bridge
or second outside-domain proof is needed. Right-offset lookup is now retrieved
through a named theorem getter, shared between this proof and schema preparation.
This saved 564 generated calls compared with preparing it twice; the pruned
certificate was unchanged, and no broad result cache was introduced.

| cf219 indexed + encoding | Right-offset baseline | Current | Difference |
|---|---:|---:|---:|
| Generated calls | 935,234 | 952,134 | +16,900 |
| Exported steps | 647,780 | 661,576 | +13,796 |
| Certificate bytes | 6,551,330 | 6,691,061 | +139,731 |
| Schema preparation calls | 781,100 | 798,004 | +16,904 |
| Outside preparation | 154,134 | 154,130 | -4 |
| Theorem slots | 266,911 | 269,425 | +2,514 |
| Generation seconds | 0.726587 | 0.684419 | -0.042168 |

This replaces an assumption by shared proofs, adding 2.13% certificate bytes.
Input hash and options match; single-run timings do not establish a speedup.
Reported child peak RSS is 135,124 KiB (the runner's cumulative child maximum,
not isolated stage memory). Per-graph evaluation (110,933 calls), encoding
(28,850 calls) and zero runtime unfolding are unchanged. No full catalog rerun.
Reports and compact logs: `build/four-color/concat-total-cf219/`.

Indexed inventory: **120 ordinary + 25 conditional + 39 admitted = 184**.
The ordinary foundation conjunction has 121 equations (also join associativity):
793,970 generated / 519,819 exported / 5,205,667 bytes, both checkers passed.
The isolated bulk/map/summary/query suites also pass, with unchanged costs.
All 130 arithmetic challenges and their long saved-state continuation pass.
The new remainder theorem also passes focused continuation/fresh/reuse checks:
2,344 fresh target calls; from a saved ordered-ring/interval theory, 2,380 target
calls plus 3,409 named preparation and six outside calls, 3,659 exported steps /
45,522 bytes. Saved reuse: four steps / 40 bytes. Full fresh arithmetic includes
248,872 prerequisite calls; these are mostly already present in structural replay.
See `build/proof-dev/natural-add-remainder-refold/report.json` (managed retention).

Continuation testing caught exposed intAdd bodies in older interval/commutation
formulas. Explicit `interval_sum_view` conversions refold only those known
applications. No global matching budget increase or wholesale unfolding was
needed. This is now covered by the long continuation regression. Broad direct
and indexed structure/encoding, native consumers and structural/coloring assembly
checks pass, including corrupted inputs. Those broad checks preceded the final
arithmetic view fix; foundation suites and cf219 were rerun afterward. No full
`make check`. Diagnostic proof/dump artifacts were removed; workspace ~2.2 GB.

Next: bit-list transitivity, summary concatenation, and generic bulk/query
semantics. These remain explicit assumptions; the full 4CT proof is unfinished.

## Cons equality and empty intersection (2026-11-22)

Two more fixed admissions have ordinary proofs:

- `encoding-eq-cons`: the new library theorem `list-cons-equality` states
  `eq(cons(a,b),cons(c,d)) = eq(a,c) && eq(toList(b),toList(d))`.
  Apply head access and tail removal to a cons equality. Conversely apply cons
  congruence to the two component equalities and remove tail normalization.
  This is unconditional, including malformed raw tails. The consumer only
  specializes the named theorem and resolves projection aliases.
- `intersection-empty-right`: prove the named invariant
  `natural(n) => structureIntersection(n,(Y,0))=0`. Every row asks whether an
  object occurs in the empty list. Its count is zero, hence the row is false;
  induction preserves the zero accumulator. Specialize n to listLength(Y).
  No claim about values beyond a graph's domain is used.

The indexed inventory is **122 ordinary + 25 conditional + 37 admitted = 184**.
Bit-list transitivity was investigated but remains open; this milestone does
not claim to prove it or its first-difference invariant.

| cf219 indexed + encoding | Total-concat baseline | Current | Difference |
|---|---:|---:|---:|
| Generated calls | 952,134 | 960,236 | +8,102 |
| Exported steps | 661,576 | 661,576 | 0 |
| Certificate bytes | 6,691,061 | 6,691,061 | 0 |
| Schema preparation | 798,004 | 806,110 | +8,106 |
| Outside preparation | 154,130 | 154,126 | -4 |
| Theorem slots | 269,425 | 270,628 | +1,203 |
| Generation seconds | 0.684419 | 0.756655 | +0.072236 |

Neither newly proved rule occurs in cf219's final dependency graph: export
removes their preparation entirely. This is coverage improvement, not a
certificate-size optimization. The generator still prepares the whole interface
eagerly; demand-driven preparation is a separate possible improvement. Per-graph
evaluation/encoding calls and zero runtime unfolding are unchanged. Input/options
match. The child peak RSS reported by the runner is 136,448 KiB (cumulative child
maximum); timings are individual runs. No full catalog rerun.

The ordinary foundation conjunction explicitly verifies both new equations:
**123 equations, 803,001 generated calls, 525,175 exported steps, 5,259,876 bytes**,
with zero experimental assumptions and both checkers passing. Relative to the
121-equation baseline, it adds 5,356 exported steps / 54,209 bytes. The isolated
bulk/map/summary/query suites pass with unchanged costs.

The cons theorem has 1,358 target calls beyond named preparation. Its full cold
proof exports 204,743 steps / 1,997,317 bytes, mostly existing list/arithmetic
prerequisites; saved reuse exports four steps / 40 bytes. All 54 list challenges
pass fresh/continuation/reuse plus definition-only, idempotent-build and stdin/stdout
tests. The dedicated report is `build/proof-dev/list-cons-equality/report.json`
(managed retention). A trial replacing binder-aware congruence by direct primitive
congruence failed at context composition and was reverted. No propagation law
was assumed to bypass that failure. The existing folded API handles the proof.

Compact measurements/check logs: `build/four-color/cons-empty-inter-cf219/`.
Workspace remains about 2.2 GB; no retained diagnostic dumps were needed.

The targeted saved-prerequisite run (`list-cons-head`, `list-tail-cons`,
`list-cons-normalized`, then `list-cons-equality`) also passes all three modes.
The final theorem needs 1,195 target calls there, 3,766 named preparation and six
outside calls; its continuation certificate has 3,561 steps / 44,253 bytes.
Broad direct/indexed structure and encoding, native quiz/match/local/guarded/
hubcap consumers, scoped presentations, typed splits and structural/coloring
assembly all pass, including malformed/corrupted inputs. No full `make check`.

## Cons counting and head membership (2026-11-22)

Removed `list-count-cons` and `list-present-head` with ordinary finitary proofs
in [count-laws.c](count-laws.c). The unchanged cons equation is

```
count(cons(a,L),v) = ite(eq(a,v),natSucc(count(L,v)),count(L,v))
```

Let C(n,L,v) be the existing prefix counter. Natural induction proves
`C(succ(n),cons(a,L),v) = update(eq(a,v),C(n,L,v))`, where
`update(c,u)=ite(c,natSucc(u),u)`. The base uses head access; the step uses the
already proved total tail-access rule and

```
update(d,update(c,u)) = update(c,update(d,u)).
```

Two folded transports of natSucc through ite and one ite-interchange equation
prove this commutation, with no four-way case split. The count itself stays
folded. Its increments use totalized natSucc, so the proof does not need another
induction establishing count naturalness. Only index normalization is justified
under the actual natural-index premise. Specializing n to listLength(L) and
using the existing cons-length law yields the total rule, including malformed
raw tails.

`list-present-head` specializes the named cons theorem with v=a. Reflexivity
selects natSucc(count(L,a)), whose nonzeroness disproves the zero-count predicate.
It uses **165 preparation calls**; the cons theorem is retrieved, not rebuilt.
The cons schema's 10,362 preparation calls include its lazy prerequisite work;
that is not an exclusive mathematical-builder count. No graph-specific lemma,
extra definition, or new assumption was introduced.

| cf219 indexed + encoding | Previous baseline | Current | Difference |
|---|---:|---:|---:|
| Generated calls | 960,236 | 970,288 | +10,052 |
| Exported steps | 661,576 | 667,627 | +6,051 |
| Certificate bytes | 6,691,061 | 6,752,026 | +60,965 |
| Schema preparation | 806,110 | 816,163 | +10,053 |
| Outside preparation | 154,126 | 154,125 | -1 |
| Theorem slots | 270,628 | 271,908 | +1,280 |
| Generation seconds | 0.756655 | 0.743291 | -0.013364 |

The extra certificate cost is shared mathematical preparation (0.91% bytes).
Evaluation/encoding calls and zero runtime unfolding are unchanged. Input hash
and options match. Timings are individual observations, not a speedup claim.
Recorded child peak RSS: 138,020 KiB, a cumulative child maximum rather than
isolated stage memory. No full catalog rerun. Measurements and compact logs:
`build/four-color/count-head-cf219/`.

Indexed inventory: **124 ordinary + 25 conditional + 35 admitted = 184**.
Both checkers accept the admission-free foundation conjunction of 125 equations:
813,201 generated / 530,940 exported / 5,318,142 bytes. The isolated
bulk/map/summary/query suites also pass with unchanged costs. Bit-list
transitivity, concatenation counting and the remaining generic fold/query laws
remain explicit obligations.

Workflow: the existing prefix induction, folded congruence and total-access
interfaces sufficed. Direct primitive ite propagation through natSucc encounters
an opaque set constructor; `fol_ite_argument` supplies the appropriate proved
binder transport instead. The integrated build caught a symbol-name collision
with the separate finite-color state compiler; the new list-counter entry point
is `four_color_list_count_cons`. No changes to the older compiler were needed.
Diagnostic proof/dump artifacts were removed; workspace remains below 5 GB.

The final integrated regressions pass for direct/indexed structure and encoding,
native consumers, scoped presentations, typed splits and structural/coloring
assembly, including malformed-input and corrupted-proof rejection. Both checkers
accept the successful fixtures. Renaming the list-counter C entry point left
cf219 challenge/proof hashes and costs identical; see `rename-check.json` and
`regression-checks.log` in the milestone report directory.

## Concatenation counting and absence (2026-11-22)

Three more schemas now have ordinary finitary proofs: `list-count-concat`,
`list-absent-concat-left`, and `list-absent-concat-right`. No semantic definitions
or experimental assumptions changed. Totalization still applies to both lists.

Write C(n,L,v) for the prefix counter. The proof proceeds at the folded interface:

1. Cache `natural(n) => toNat(C(n,L,v)) = C(n,L,v)` by induction. Conditional
   increments and the zero seed preserve normalization. Naturalness then follows
   from `toNat` closure, without another induction.
2. Bounded list-index induction proves
   `C(length(A),concat(A,B),v) = C(length(A),A,v)`. Inside the bound the total
   concatenation accessor selects its left branch.
3. Suffix induction proves
   `C(length(A)+n,concat(A,B),v) = C(length(A),A,v)+C(n,B,v)`.
   The already proved right-offset accessor supplies each row. Addition commutes
   with the conditional increment by one ite transport and the natural
   successor equation; there is no branching over concrete entries.
4. Specialize n to length(B), fold full counts, and use the existing connection
   between structural and integer addition. This yields the exact consumer
   equation with structural addition, not a new representation.
5. A separate cached theorem tests zero in a structural sum. Its natural
   successor case is immediately false on both sides. Apply it to the two
   natural counts to obtain absence; reverse only the Boolean conjunction for
   the second orientation.

The generic results use `lemma_require`, with exact statement validation:
`lemma.fourcolor.count.normal-prefix.v1`, `lemma.fourcolor.count.concat.v1`,
`lemma.fourcolor.arithmetic.sum-zero.v1`, and
`lemma.fourcolor.count.absent-concat.v1`. They are shared across graph instances.
The per-schema preparation rows are 37,780 calls for count-concat, 5,518 for
absence-left, and **9 for absence-right**. These include lazy prerequisites;
they are not exclusive mathematical costs. Caching absence-left avoids 1,932
redundant generated calls when preparing absence-right; the pruned export is
unchanged by that cache.

| cf219 indexed + encoding | Previous | Current | Difference |
|---|---:|---:|---:|
| Generated calls | 970,288 | 1,013,579 | +43,291 |
| Exported steps | 667,627 | 687,487 | +19,860 |
| Certificate bytes | 6,752,026 | 6,952,265 | +200,239 |
| Schema preparation | 816,163 | 859,461 | +43,298 |
| Outside preparation | 154,125 | 154,118 | -7 |
| Theorem slots | 271,908 | 276,287 | +4,379 |
| Generation seconds | 0.743291 | 1.008690 | +0.265399 |

Input and options match. The 2.97% byte increase supplies shared mathematical
proofs previously admitted. Instance evaluation and encoding calls are unchanged,
and runtime unfolding remains zero. Generated preparation exceeds the exported
dependency subset; these counts do not imply a per-graph 43k-step surcharge.
Times are single observations. The recorded child maximum is 139,272 KiB
(cumulative runner child RSS, not a stage-isolated measurement). No catalog rerun.
Reports: `build/four-color/concat-count-cf219/`.

Both checkers accept the **128-equation** admission-free foundation:
856,718 generated / 550,832 exported / 5,518,735 bytes. The isolated bulk, map,
summary and query suites also pass with their previous costs and assumptions.
The indexed inventory is **127 ordinary + 25 conditional + 32 admitted = 184**.

Workflow: the existing bounded-induction and total-access interfaces avoided
reconstructing list graphs. Explicit evaluation of rounded let bodies was needed
at the induction boundary. The shared full-count node can already occur inside
an opened absence definition: the proof now recognizes that node directly and
uses the checked unfolding only when needed. Temporary dump/proof files were
removed after checking; small metrics and logs are retained.

Broad direct/indexed structural and encoding regressions, native consumers,
scoped presentation, typed splits and structural/coloring assembly also pass
with both checkers, including malformed witnesses and corrupt certificates.
Final source cleanup preserves the cf219 challenge/proof hashes and all counts.
Compact logs and `final-check.json` are in the milestone report directory.

## Indexed occurrence (2026-11-22)

`list-present-at` is now proved from ordinary finitary mathematics. Its consumer
shape is unchanged:

```
listAbsent(L, structureAt(L,i))
  = ite(structureLt(i,listLength(L)), 0,
        listAbsent(L, structureAt(L,i)))
```

The generic theorem `lemma.fourcolor.count.zero-excludes-index.v1` proves, for
natural n,

```
count(n, (L, structureAt(L,i))) = 0  =>  !(i in n).
```

The base is membership in the empty set. At a successor, propagating the zero
test through the conditional increment gives exactly
`!row(n) && (previousCount = 0)`. The induction hypothesis excludes `i in n`.
If i=n, ordinary accessor congruence makes the new row true; contraposition
therefore excludes i=n as well. The existing successor-membership equation
combines these two exclusions. This proof has no case enumeration, count-order
argument, or extra induction for accumulator naturalness. It works for total
accessors even beyond a list's length; the exported law uses the valid bound.

Specialize n to listLength(L), expose the absence and bound predicates, and
consume the resulting implication as a meet equality. Converting that meet to
the requested ite is exact Boolean reasoning. The raw index is not silently
normalized: structureLt(i,len(L)) tests actual membership in the length.
Dropping an initial pair of redundant contrapositions saved 39 generated calls
and 38 exported foundation steps. The final per-schema preparation row is
**6,335 calls**, including lazy dependencies and view preparation.

| cf219 indexed + encoding | Previous | Current | Difference |
|---|---:|---:|---:|
| Generated calls | 1,013,579 | 1,019,737 | +6,158 |
| Exported steps | 687,487 | 690,858 | +3,371 |
| Certificate bytes | 6,952,265 | 6,986,410 | +34,145 |
| Schema preparation | 859,461 | 865,623 | +6,162 |
| Outside preparation | 154,118 | 154,114 | -4 |
| Theorem slots | 276,287 | 277,048 | +761 |
| Generation seconds | 1.008690 | 1.018320 | +0.009630 |

Input hash and options match. The 0.49% byte increase is reusable preparation;
concrete evaluation and encoding calls are unchanged, with zero runtime unfolds.
Times are individual observations. Recorded child maximum RSS is 139,824 KiB
(cumulative runner measurement, not isolated stage memory). No full catalog
rerun. Reports: `build/four-color/occurrence-cf219/`.

Both checkers accept the **129-equation** admission-free foundation:
862,972 generated / 554,216 exported / 5,552,987 bytes. The isolated bulk, map,
summary and query suites retain their previous costs and assumptions. Indexed
inventory: **128 ordinary + 25 conditional + 31 admitted = 184**.

Workflow: the existing natural-induction, total-counter and Boolean meet
interfaces sufficed. Directional mistakes in the involution/meet equations were
caught by endpoint diagnostics and corrected, without unfolding the counter or
adding assumptions. No new tools were needed. Temporary certificates and dumps
were removed after verification; only compact reports remain.

Broad direct/indexed structure and encoding, native consumers, scoped
presentation, typed splits, and structural/coloring assembly all pass with both
checkers, including malformed-input and corrupted-certificate rejection.
Compact regression logs are stored with the milestone report. Workspace: 2.2 GB.

## Numeric range singleton (2026-11-22)

`listNumericRange(cons(X,0)) = numericRangeLeaf(X)` is now an ordinary proof.
There is no naturalness assumption on X: the leaf retains its validity flag
and normalized extrema. `singleton_fold_seed` shares the existing singleton
recursion reduction with `summary-fold-singleton`:

- singleton length is one, so the empty branch is excluded;
- the remaining iteration count is one minus one, hence zero;
- natural recursion returns its seed, independently of the step operation;
- head access returns X; each wrapper keeps its own leaf operation.

This helper does not identify the numeric and adjacent-summary joins. Numeric
range concatenation still needs its natural-extrema invariant and associative
fold split. The adjacent-summary join's existing associativity is insufficient
for the distinct numeric join.

The fixed subtraction proof is shared by the named getter
`lemma.fourcolor.arithmetic.one-minus-one.v1`. Compared with the first shared-code
version, it saves **261 generated calls** in foundation preparation; export is
unchanged because duplicate derivations were already pruned. This is deliberate
reuse of a fixed result, not a cache of arbitrary proof steps. The final schema
rows are 627 calls for numeric-range-singleton and 298 for summary-fold-singleton
(including their local/lazy preparation).

| cf219 indexed + encoding | Previous | Current | Difference |
|---|---:|---:|---:|
| Generated calls | 1,019,737 | 1,020,032 | +295 |
| Exported steps | 690,858 | 690,858 | 0 |
| Certificate bytes | 6,986,410 | 6,986,410 | 0 |
| Schema preparation | 865,623 | 865,918 | +295 |
| Outside preparation | 154,114 | 154,114 | 0 |
| Theorem slots | 277,048 | 277,076 | +28 |
| Generation seconds | 1.018320 | 0.949586 | -0.068734 |

Inputs/options match. The new range law is unused in cf219's pruned dependency
set; unchanged export is not a measure of its standalone proof cost. The
**130-equation admission-free foundation** includes it and passes both checkers:
863,322 generated / 554,330 exported / 5,554,160 bytes. Relative to the preceding
foundation this is +350 calls / +114 steps / +1,173 bytes. The four isolated
bulk/map/summary/query suites retain their previous costs and assumptions.

Both checkers also pass the direct/indexed structural and encoding suites and
structural/coloring assembly, including malformed witnesses, altered encodings,
and corrupted certificates. Full native-consumer suites were not rerun for this
local change. No full catalog rerun. Timings are single observations; the
139,060 KiB child RSS maximum is cumulative, not a stage-isolated measurement.
Reports: `build/four-color/range-singleton-cf219/`.

Inventory: **129 ordinary + 25 conditional + 30 admitted = 184**.
Workflow: reading the two fold definitions exposed the identical recursion
skeleton, avoiding a second singleton proof. Foundation testing is essential
here because the standard cf219 export does not use the new law. No new tooling
was required; compact reports were retained and workspace remains 2.2 GB.

## Numeric range algebra (2026-11-22)

The live consumer is the numeric-range branch of `direct-ground.cpp`: a
concatenated unsorted table uses `numeric-range-concat`; a sorted table can use
`numeric-range-from-sorted`. Thus not every graph exercises every schema.
The new algebra is preparation for the former's ordinary fold proof. It does
not yet remove that admission or alter the concrete certificate path.

Write `N(r) = (p0(r), (toNat(p0(p1(r))), toNat(p1(p1(r)))))`, using only existing
constructors, `L = numericRangeLeaf`, and `J = numericRangeJoin`. The three
foundation equations are:

- `N(L(X)) = L(X)`;
- `N(J(N(X),N(Y))) = J(N(X),N(Y))`;
- `J(J(N(p0(X)),N(p1(X))),N(Y)) = J(N(p0(X)),J(N(p1(X)),N(Y)))`.

`N` is expression notation, not an added symbol. Leaf normalization uses
`toNat` idempotence. Join normalization transports `toNat` through the two
selections. Associativity uses Boolean associativity for the flags, and the
existing integer min/max associativity for the extrema. The bridge to those
operations is proved once: integer extrema select their normalized endpoints
according to integer `<`; on natural endpoints that comparison is membership.
The maximum endpoint selection follows from minimum selection and absorption,
not a new sign case analysis. The two arithmetic selection interfaces are
retained library recipes, as are their structural-order specializations.

| Admission-free foundation | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Singleton milestone (130 equations) | 863,322 | 554,330 | 5,554,160 |
| Range algebra (133 equations) | 895,708 | 574,096 | 5,757,423 |
| Difference | +32,386 | +19,766 | +203,263 |

Per-schema generated rows: leaf normalization 94, join normalization 481,
associativity 31,596. The last includes cold arithmetic dependencies and is not
an application cost. These are graph-independent proofs; they are not repeated
per list entry. cf219 remains at 1,020,032 calls / 690,858 steps / 6,986,410 bytes,
with 277,076 theorem slots and zero runtime unfolds. Its measured generation
was 0.990 s (single observation). The foundation used 134,508 slots and
0.691 s generation; each independent check took about 0.022 s.

Both checkers pass the 133-equation foundation and all four isolated adapter
suites. `test-four-color-lookups.py` additionally uses raw replay so unused
intermediate diagnostic theorems are checked, including empty, singleton,
uneven/balanced tables through length 128, duplicates, gaps, all three key
orders and rejected malformed permutations. The direct/indexed structure and
encoding regressions and structural/coloring assembly cover further shapes.
No full633 campaign was rerun. Compact reports are in
`build/four-color/range-algebra-foundation/` and
`build/four-color/range-algebra-cf219/`; large proof/dump artifacts are discarded.

The recurring friction was exact interface shape: some older arithmetic facts
expose the negation-based max body or the expanded definition of `<`. Small
proved endpoint conversions resolved this; no matching budget was raised and
no definition/axiom was changed. The remaining consumer obligation is the
nonempty seed-fold split plus explicit empty branches, shared with adjacent
summary concatenation where possible.

## Intersection constructors (2026-11-22)

Removed three active schemas, with their original equations unchanged:

- `intersection-same`: `intersection(X,X) = length(X)`.
- `intersection-singleton-left`: `intersection(cons(X,0),Y)` is zero if X is
  absent from Y, and `natSucc(0)` otherwise.
- `intersection-singleton-right`: `intersection(X,cons(Y,0)) = count(X,Y)`.

These count occurrences in the **left** list. In particular, self-intersection
is its length even with duplicates; a singleton on the right does not turn the
left list into a set. No validity or natural-valued-entry premise was added.

For the self case, bounded index induction maintains that the intersection
prefix counter equals the index. At a valid index, `list-present-at` shows
that the observed value cannot be absent from its own list. The row is true,
so the successor equation increments once. The proof never unfolds the list's
function graph. The singleton-left proof uses length one and a single recurrence
step. For singleton-right, the occurrence count in the singleton is an equality
indicator; the intersection row becomes the ordinary equality-count row at
**every** index, even outside the left list's domain. Congruence of natural
recursion on the two equal bodies proves the complete scan equality directly.
No new induction or extensionality theorem is needed for that case.

| Measurement | Generated | Exported | Certificate bytes |
|---|---:|---:|---:|
| Previous foundation (133 equations) | 895,708 | 574,096 | 5,757,423 |
| Foundation (136 equations) | 902,518 | 577,305 | 5,789,801 |
| Previous cf219 | 1,020,032 | 690,858 | 6,986,410 |
| cf219 | 1,026,619 | 691,606 | 6,994,045 |

The cf219 increase is 748 steps / 7,635 bytes (about 0.11%). Its preparation is
872,508 calls; outside preparation 154,111; 277,798 slots. Concrete evaluation
(110,933) and encoding (28,850) calls are unchanged. The foundation explicitly
checks all three laws, while dependency pruning can remove unused laws from a
particular graph. Skipping an unused recurrence setup in the direct-body proof
saved 316 generated calls with an identical exported foundation certificate.
Foundation generation took 0.689 s and 105,308 KiB peak child RSS, using
135,256 slots; each checker took about 0.022 s. cf219 generation was 1.245 s
during concurrent regression work, so this is not a comparative timing result.

Both checkers pass the foundation and four isolated adapter suites, raw lookup
benchmarks (including all diagnostic intermediate facts), direct/indexed
structure and encoding tests on six shapes, and structural/coloring assembly on
two fixtures. Negative tests retain their rejection checks. No full633 rerun.
Small reports/logs are under `build/four-color/intersection-foundation/` and
`build/four-color/intersection-cf219-final/`; large artifacts are deleted.

Friction: a full-count definition retained an explicit `listLength(X,X)` alias
from before the unary convention was proved, and the two scan bodies used
`ctxLift(pair(X,Y))` versus the pair of lifted values. Explicit definition and
context-composition equations resolved those views without broad unfolding.
The occurrence prerequisite must be prepared before installing local fold
scopes; doing so prevents accidental expansion of its count recurrence.

Range/summary concatenation remains open. The next inexpensive consumers are
intersection cons/concat: reuse the existing count induction with the row
predicate abstracted, rather than duplicating its index/arithmetic proof.


## Shared count and intersection constructors (2026-11-22)

`intersection-cons-left` and `intersection-concat-left` now have ordinary
finitary proofs. The existing count proof implementation takes a checked row
observation: equality with a value, or membership in the right list expressed
through the proved absence definition. It shares index transport, the
conditional-increment interchange equation, bounded prefix induction, suffix
induction and the natural-valued accumulator invariant. The two scans still
have distinct exact induction theorems; sharing C code alone is not proof reuse.

Cons commutes the head increment past the suffix increments. Concatenation
first identifies the left prefix, then proves that the suffix accumulator is
the sum of the left count and the right prefix count. This counts left
occurrences, including duplicates, and preserves the existing totalizations.
There is no new concrete-list traversal or runtime unfolding.

Two private arithmetic recipes cache the guarded zero and ordinal-successor
adapters for natural addition. They are proved from the integer library and
shared between the count and intersection scans. Against the initial refactor,
this saves 1,636 generated calls, 801 exported steps and 8,140 bytes on cf219.
No new assumptions or definitions were introduced.

| Check | Generated calls | Exported steps | Certificate bytes |
|---|---:|---:|---:|
| Foundation before | 902,518 | 577,305 | 5,789,801 |
| Foundation now (138 equations) | 941,042 | 595,037 | 5,969,032 |
| cf219 before | 1,026,619 | 691,606 | 6,994,045 |
| cf219 now | 1,064,983 | 704,471 | 7,123,916 |

The cf219 increase is 12,865 exported steps / 129,871 bytes (+1.86%).
Schema preparation is 910,877 calls, outside preparation 154,106;
evaluation remains 110,933 and encoding 28,850. Slots are 281,672.
Generation took 0.944 seconds in this run; the runner reported 141,652 KiB
child peak RSS. Timing was not an isolated speed comparison. Foundation
construction took 1.249 seconds and used 139,170 slots.

The inventory is now 184 = 134 ordinary + 25 conditional + 25 admitted.
Both checkers passed the admission-free foundation, all four specialization
suites, cf219, raw lookup fixtures, six-shape direct/indexed structural and
encoding suites, and two structural/coloring assembly fixtures. Malformed
witness and corrupted-proof regressions passed too. No full633 rerun.
Reports: `build/four-color/count-sharing-foundation/`,
`build/four-color/count-sharing-cached-cf219/`.

The useful workflow improvement was to factor the existing recurrence proof
before adding another scan proof. Profiling then exposed repeated natural-add
adapters, which were shared as actual proved recipes. Remaining work is the
range/summary concatenation interface and the other fixed mathematical
admissions; these constructor proofs do not discharge them.


## Projected counts (2026-11-22)

The active `projected-group-count` and `projected-edge-count` equations are
ordinary finitary proofs. They preserve the existing operation definitions and
exact consumer formulas. Group counting equals occurrence counting on the
list mapped by the first projection. Edge counting maps each entry to its two
projections and counts both query orientations, except that a loop is counted
only once. This never assumes pair eta for arbitrary entries or queries.

The proofs share `projected_value`, a checked transport of list-map indexing
inside the original list's length, and `bounded_value`, which relates the total
structural lookup to function application under that bound. Map validity and
length preservation come from the existing list library. The counter step and
natural-prefix invariant reuse the occurrence-count implementation. Neither
proof scans a concrete list, and out-of-domain lookup is not treated as an
unconditional function equation.

The cached unordered-edge increment recipe has three cases:

- Equal query endpoints: the two orientation tests coincide, so one counter
  supplies the result.
- Distinct endpoints and a forward match: a backward match would equate the
  endpoints, a contradiction. Only the first counter increments.
- Distinct endpoints without a forward match: the backward test remains
  symbolic; addition distributes through that one conditional increment.

Thus the proof avoids enumerating eight loop/forward/backward combinations.
Natural-addition adapters are reused. The bounded scan invariant uses integer
addition internally, with one final conversion to the consumer's structural
addition. No new assumptions or definitions were introduced.

| Check | Generated calls | Exported steps | Certificate bytes |
|---|---:|---:|---:|
| Foundation before | 941,042 | 595,037 | 5,969,032 |
| Foundation now (140 equations) | 973,317 | 615,695 | 6,177,362 |
| cf219 before | 1,064,983 | 704,471 | 7,123,916 |
| cf219 now | 1,097,114 | 725,661 | 7,337,399 |

cf219 adds 32,131 generated calls, 21,190 exported steps and 213,483 bytes
(+3.00% in bytes). Schema preparation is 943,012 calls and outside preparation
154,102. Concrete evaluation is unchanged at 110,933 calls; encoding stays
28,850. Schema construction attributes 7,228 calls to the group equation and
25,011 to the edge equation, including lazily prepared dependencies. These are
not per-query costs or independent exported theorem sizes.

cf219 generation took 1.066 seconds, used 286,138 slots, and the runner reported
143,212 KiB child peak RSS. Foundation generation took 1.310 seconds and used
143,645 slots. Runs overlapped other tests; no isolated speed comparison is
claimed. Reports are in `build/four-color/projected-foundation/` and
`build/four-color/projected-final-cf219/`. The intermediate group-only cf219
report is `build/four-color/projected-cf219/`.

Both checkers passed the admission-free foundation, four specialization suites,
cf219, raw lookups (including multiplicities and loops), six-shape direct and
indexed structural/encoding fixtures, and two structural/coloring assembly
fixtures. Malformed witnesses and corrupted proofs are still rejected. Lookup
regressions now explicitly require both projected schemas in the proved
inventory and prohibit them in the admitted inventory. No full633 rerun.
The indexed inventory is 184 = 136 ordinary + 25 conditional + 23 admitted.

The initial range/summary investigation found no existing seed-fold split law;
those two concatenation admissions remain open. This milestone instead closes
two active counting consumers using the established list interface. The main
implementation friction was direct equality propagation through integer
addition: its binder-aware context interface was needed, rather than attempting
to recursively prove a raw ite law through every underlying definition.


## Aligned concatenation equality (2026-11-22)

`encoding-eq-concat` now specializes the ordinary finitary list theorem
`list-concat-equality`. With X=(a,b), Y=(c,d), the list law is

```
length(a)=length(c) =>
  eq(eq(concat(a,b),concat(c,d)),
     eq(toList(a),toList(c)) && eq(toList(b),toList(d)))
```

From equality of whole lists, length congruence and integer-addition
cancellation equate the suffix lengths. Existing left/right concatenation
index laws then give pointwise equality of each block. The list library's
function-extensionality adapter closes both block equations. Conversely,
constructor congruence and the normalization law give whole-list equality.
No induction, concrete scan or graph-definition expansion is added.
The compiler converts this checked implication directly to its existing
conditional kernel equation. Equal split lengths remain an explicit condition;
no claim is made that concatenation is unconditionally injective in both blocks.

The library implementation is in `prover/lists/destructors.inc`, with its
challenge in `definitions/lists.c`. `tests/test-lists.py` includes it in the
ordinary finitary library suite. It passes fresh, continuation and saved-result
reuse checks: fresh 306,295 generated calls / 203,778 steps / 1,987,195 bytes,
including prerequisite theory. Named preparation accounts for 296,063 calls,
target work for 10,222, and outside work for 10. Saved reuse is 6 generated /
4 exported / 40 bytes. Report: `build/proof-dev/list-concat-equality/report.json`
(managed retention).

| Check | Generated calls | Exported steps | Certificate bytes |
|---|---:|---:|---:|
| Foundation before | 973,317 | 615,695 | 6,177,362 |
| Foundation now (141 equations) | 982,773 | 622,844 | 6,250,238 |
| cf219 before | 1,097,114 | 725,661 | 7,337,399 |
| cf219 now | 1,107,188 | 725,661 | 7,337,399 |

Foundation adds 7,149 exported steps / 72,876 bytes. cf219 adds 10,074 generated
calls but retains no use of this shortcut in its final certificate, so exported
size is unchanged. Schema preparation is 953,090; outside preparation 154,098;
concrete evaluation remains 110,933 and encoding 28,850. The cf219 run used
287,738 slots, took 0.990 seconds to generate and reported 144,116 KiB child
peak RSS. Foundation generation took 0.762 seconds and used 145,262 slots.
Timing is observational, not an isolated speed comparison.

The admission-free foundation checks the equation even when a graph doesn't
use it. Raw lookup diagnostics additionally force actual application of the
concat shortcut to equal blocks with different representations, unequal first
or second blocks, empty prefixes and empty suffixes. An equal whole list with
different split positions checks the extensional fallback. Every diagnostic
fact remains in the raw certificate and passes both checkers. These are active
cases in the constructor-equality consumer, not newly invented compiler rules.

Both checkers pass foundation/specialization suites, cf219, raw lookups,
six-shape direct/indexed structural and encoding suites, and two assembled
structural/coloring fixtures. The assembly test's expected ordinary/admitted
counts changed from 88/4 to 89/3; malformed/corrupted input rejection remains.
No full633 rerun. Current indexed inventory: 184 = 137 ordinary + 25 conditional
+ 22 admitted. Reports: `build/four-color/concat-equality-foundation/` and
`build/four-color/concat-equality-cf219/`.

Reusing the existing extensionality adapter avoided a new scan proof. The
notable testing issue was that cf219 alone would not retain this lemma; forced
raw-replay consumers and the foundation conjunction cover that gap. The
remaining list-equality scan admission needs its own indexed-conjunction
characterization; range/summary concatenation is still open.


## List equality scan meaning (2026-11-22)

Removed `encoding-list-equality`, preserving the exact consumer equation:

```
eq(toList(X),toList(Y))
  = and(eq(listLength(X),listLength(Y)),
        encodingListEqualAll(listLength(X),pair(X,Y)))
```

The ordinary finitary proof in `list-equality-laws.c` has two parts:

1. One natural induction identifies the conjunction scan over a prefix with
   `allImpl(i in prefix, structureAt(left,i) = structureAt(right,i))`.
   The step uses the generic exact `set_all_insert` equation; `set_all_empty`
   closes the base. Neither theorem assumes the predicate is already rounded.
2. Equality gives length and entry equality by congruence. Conversely, equal
   lengths give both lookup bounds, so the scan supplies equality of ordinary
   function values; `list_extensionality` closes the result. The shared
   `four_color_bounded_value` interface retains its explicit natural-index and
   membership hypotheses. No unguarded claim about out-of-domain graphApply
   is used.

The prefix theorem is retained once as
`lemma.fourcolor.encoding.equality-prefix.v1`; the final equation is also named.
The set equations live in `sets/algebra`, and the callback-based list
extensionality interface lives in `lists/theorems`. The existing counter proofs
use the same bounded-lookup adapter. A small alignment fix handles equivalent
named length views, rather than expanding list graphs.

| Measurement | Previous | Now | Difference |
|---|---:|---:|---:|
| Foundation generated | 982,773 | 1,005,460 | +22,687 |
| Foundation exported | 622,844 | 638,807 | +15,963 |
| Foundation bytes | 6,250,238 | 6,411,882 | +161,644 |
| cf219 generated | 1,107,188 | 1,129,851 | +22,663 |
| cf219 exported | 725,661 | 725,661 | 0 |
| cf219 bytes | 7,337,399 | 7,337,404 | +5 |
| cf219 preparation | 953,090 | 975,756 | +22,666 |
| cf219 outside preparation | 154,098 | 154,095 | -3 |
| cf219 evaluation | 110,933 | 110,933 | 0 |
| cf219 encoding | 28,850 | 28,850 | 0 |
| cf219 theorem slots | 287,738 | 291,145 | +3,407 |

The equation's inclusive preparation is 38,010 calls in cf219; the net increase
is smaller because it prepares prerequisites previously owned by later builders.
These are fixed generic proofs, not scans of concrete lists. cf219 does not
retain the general equality fallback; its five-byte difference comes from
changed certificate indices. The admission-free foundation retains the equation
and its proof, so its increase is the relevant certificate cost for this lemma.
Generation was 0.838 seconds for the foundation and 0.985 seconds for cf219;
these short runs are not a timing benchmark.

Both kernel and independent checkers passed the foundation (142 equations),
cf219, raw lookup diagnostics, six-shape direct/indexed structural and encoding
suites, and two assembly fixtures. Negative/corrupted inputs remain rejected.
The raw diagnostics force the general equality rule on empty/equal/different
length lists, equal differently shaped lists and unequal entries, even where
node sharing or constructor shortcuts could otherwise bypass it.
No full633 rerun. Indexed inventory: **184 = 138 ordinary + 25 conditional +
21 admitted**. Reports: `build/four-color/list-equality-foundation/`,
`build/four-color/list-equality-cf219/`; small test logs in
`build/four-color/list-equality-trial/`. Generated proof/dump artifacts removed.

Workflow: the existing bounded diagnostics localized endpoint mismatches;
raw replay ensures the fallback really is tested. The main friction was named
versus opened length/domain views across the list and structural libraries.
The shared bounded-value adapter now aligns the checked bound, and the public
list extensionality wrapper uses its established domain view explicitly.
No increased unfolding budgets or new assumptions were needed.

## Right-intersection reindexing (2026-11-22)

Removed `sorted-view-inter-right` as an independent assumption. Its exact
consumer equation is now derived from the existing `sorted-view-count` theorem:

```
count(original(D),v)
  = ite(check(D),count(view(D),v),count(original(D),v))

intersection(L,original(D))
  = ite(check(D),intersection(L,view(D)),intersection(L,original(D)))
```

The second statement is a **conditional specialization**, not yet an ordinary
axiom-only theorem: count preservation remains admitted. Its actual kernel
proof is supplied to the builder and recorded as a dependency. No replacement
assumption was introduced.

At arbitrary natural prefix n, count preservation identifies the two tests
`not(eq(count(right,structureAt(L,n)),0))`. Thus both intersection counters have
the same initial value and take the same conditional-successor update. One
prefix induction, specialized at listLength(L), proves the result. The left
list and its multiplicities never change. Reindexing the *left* list requires
a different summation argument and remains open.

The proof lives in `intersection-laws.c`. Its guarded argument uses
`roundBool(check(D))`, then `ite_round_condition` restores the exact original
ite equation. There is no assumption that an arbitrary check equals its
rounded interpretation. A shared `arithmetic_natural_induction_rounded` entry
point preserves explicit rounding; existing arithmetic callers retain their
normalization behavior. All concrete operations and compiled consumer recipes
remain unchanged.

| cf219 measurement | Previous | Now | Difference |
|---|---:|---:|---:|
| Generated calls | 1,129,851 | 1,137,149 | +7,298 |
| Exported steps | 725,661 | 730,493 | +4,832 |
| Certificate bytes | 7,337,404 | 7,386,355 | +48,951 |
| Schema preparation | 975,756 | 983,060 | +7,304 |
| Outside preparation | 154,095 | 154,089 | -6 |
| Concrete evaluation | 110,933 | 110,931 | -2 |
| Encoding | 28,850 | 28,850 | 0 |
| Theorem slots | 291,145 | 292,271 | +1,126 |

The new schema's inclusive construction is 7,313 calls; small shared-preparation
changes explain the different net delta. Generation took 0.957 seconds; the
runner recorded 149,924 KiB peak child RSS. These short timing runs are not a
speed benchmark. The added certificate cost is fixed preparation, not an
induction repeated per graph query.

The admission-free foundation remains byte-size/step-count unchanged:
142 equations, 1,005,460 calls / 638,807 steps / 6,411,882 bytes. Indexed inventory
is now **184 = 138 ordinary + 26 conditional + 20 admitted**.

Verification:

- Both checkers passed cf219 and the six-shape direct/indexed structural and
  encoding suites, plus the two assembly fixtures and negative/corrupted inputs.
- Raw lookup tests exercise sorted views and intersections, including duplicate
  values, sparse overlaps, alternate representations and rejected permutations;
  the inventory asserts that right-intersection is proved while count
  preservation remains admitted.
- `structure-certificate - PREFIX --reindex-laws-only` checks the new equation
  with **only sorted-view-count admitted**, excluding all other structural
  interfaces. This fresh run used 444,136 calls / 296,763 steps / 2,943,098 bytes,
  including shared finitary theory preparation. Both checkers passed.
- The ordinary foundation and bulk/map/summary/query specialization suites pass.

No full633 rerun. Reports are in `build/four-color/reindex-cf219/summary.json`
and `build/four-color/reindex-trial/summary.json`, with small regression logs.
Intermediate certificates and dumps were removed; workspace remains 2.2 GB.
The main workflow friction was arithmetic induction's rounding normalization;
the separate preserving entry point resolves it without changing old proofs.

## Indexed uniqueness from summary uniqueness (2026-11-22)

`numeric-sorted-count-at` is now derived, preserving the exact equation
`count(X,at(X,Y)) = ite(sorted(X) && lt(Y,length(X)),succ(0),count(X,at(X,Y)))`.

1. Ordinary `list-present-at` proves that the in-range indexed entry is present.
2. Length is natural, so the raw bound implies membership in the length and
   hence nonempty length. The `numeric-sorted-summary` characterization reduces
   strict sortedness to the strict-summary flag in this branch.
3. Instantiate the existing `ordered-0-count-one` equation at the entry. Its
   summary flag and presence guard follow from the desired guard. Restrict its
   ite selection directly, preserving both endpoints.

There is no new induction, range enumeration, assumption, or per-instance
proof. This is a conditional proof: summary characterization and the generic
summary count-one law are still admitted. The numeric order/model certificate
is already an ordinary proof. The new general `conditional_selection_proof`
helper consumes checked support to materialize a selection at its ambient
guard, including unrounded guards. Tests cover both rewrite backends, different
gates, scratch reuse and raw replay (1,117 checks).

| Measurement | Before | After |
|---|---:|---:|
| Fixed admissions | 20 | 19 |
| Ordinary / conditional interfaces | 138 / 26 | 138 / 27 |
| cf219 generated | 1,137,149 | 1,139,410 |
| cf219 exported | 730,493 | 730,493 |
| cf219 bytes | 7,386,355 | 7,386,355 |
| cf219 preparation | 983,060 | 985,323 |
| cf219 outside preparation | 154,089 | 154,087 |
| cf219 slots | 292,271 | 292,423 |
| cf219 seconds | 0.957 | 0.932 |

The new builder takes 2,263 calls once. No runtime unfolding is introduced.
cf219 does not use the indexed-count shortcut; the unchanged export must not
be mistaken for a zero-cost proof of the new equation. The isolated query
conjunction actually exports it: 493,946 calls / 319,376 steps / 3,173,634 bytes,
with six assumptions and 23 proved interfaces. Raw numeric lookup diagnostics
also exercise the concrete shortcut (as well as repeated-query caching,
duplicates, gaps, boundary cases and rejected permutation witnesses).

All isolated structural-library suites pass both checkers. Six-shape indexed
and direct structural/encoding tests and two assembly fixtures are covered by
the integration suite, including corrupted inputs/certificates. Foundation
costs remain unchanged. No full633 run was needed for this fixed preparation.
Reports: `build/four-color/count-at-cf219/summary.json` and the small logs in
`build/four-color/count-at-trial/`.

Workflow: explicit dependency ordering and isolated conjunctions test a law
that cf219 does not use. The final comparison must preserve the consumer's
original unary application nodes. Folding an operation need not newly establish
its arity: here arity-neutral folds keep the already compiled direct recipes
stable. No unrelated core alias-normalization change was made.

## Adjacent-summary concatenation (2026-11-22)

The seeded prefix through length(left)-1 equals the left word's run by bounded
recursion congruence. For each natural n, one additional step observes the
right word at n, so natural induction and the existing join associativity prove
that the concatenation run equals a join of the left summary and the right
prefix. Specializing at length(right)-1 and handling each empty operand proves
the exact former `summary-fold-concat` admission. The model is arbitrary;
no sorting, faithfulness or strict-order assumption is used.

Prefix and suffix are retained under named lemma keys, with temporary theorem
slots released. Caching reduces isolated-suite generation from 859,409 to
806,647 calls with the same 526,827 exported steps / 5,270,655 bytes. The suite
contains 15 equations, all independently checked without admissions. These
numbers include shared library preparation; they are not per-graph costs.

cf219: 1,251,889 generated / 793,786 exported / 8,025,857 bytes, with
1,097,809 schema-preparation calls and 154,080 outside preparation. This is
+95,896 calls / +51,963 steps / +524,623 bytes against the bounded-recurrence
milestone. The cost is fixed proof preparation replacing an assumption;
concrete evaluation remains 110,927 calls with zero runtime unfolds.
See Current.md for checks and the next obligation.

## Numeric-range concatenation (2026-11-22)

`numeric-range-concat` is now proved using the same seeded-fold engine as the
adjacent summary. Min/max join associativity is only applied to normalized
records. The new ordinary invariant proves that every natural-length range
prefix has normalized extrema, including prefixes whose validity flag is false.
The public helper is `four_color_range_prefix_normalized`; it retrieves a named
lemma and applies the supplied natural-index evidence. The three fixed numeric
algebra equations are cached too. No concrete graph/list is scanned in this work.

Foundation: 147 equations, no admissions, 1,184,882 generated / 724,968 exported /
7,283,612 bytes (+65,335 / +23,114 / +234,867 versus summary concatenation).
The adjacent-only suite is byte-cost unchanged. Cf219: 1,348,531 calls /
793,728 steps / 8,025,262 bytes; fixed preparation 1,194,453. Its sorted-summary
shortcuts prune the new range proof, so the nearly unchanged cf219 export must
not be used as a standalone cost for this lemma. Both independent checkers pass
foundation, lookup, direct/indexed structure+encoding and assembly suites.

The production path also checks a preparation-order case that the standalone
foundation does not: a schema can retain an explicit unary f(X,X) before a
later proof makes f the canonical node. `DirectGround::start` now validates the
old node's exact definition and proves that alias conversion once, before
compiling its native application law. No runtime normalization was added.

## Numeric sorted-summary characterization (2026-11-22)

Removed `numeric-sorted-summary` without changing its definition or production
equation. The new generic endpoint theorem observes the low/high projections
of a raw adjacent prefix; it works for arbitrary leaf/comparator models and
does not assume pair eta. A numeric prefix induction identifies the flag with
the defining bounded universal over ordSucc(n). The preceding universal
supplies the last entry's natural-valuedness, allowing one boundary comparison
to shed its normalization. Existing length-predecessor and empty-quantifier
laws close the whole-list equation.

Cached theorems: lemma.fourcolor.summary.endpoints.v1 and
lemma.fourcolor.summary.numeric-prefix.v1. No per-entry proof generation or
runtime unfolding was introduced. Inventory is now
184 = 144 ordinary + 24 conditional + 16 admitted (14 computational + 2 global).

| Measurement | Previous | Current | Difference |
|---|---:|---:|---:|
| Foundation generated | 1,184,882 | 1,223,330 | +38,448 |
| Foundation exported | 724,968 | 750,793 | +25,825 |
| Foundation bytes | 7,283,612 | 7,545,136 | +261,524 |
| Cf219 generated | 1,348,531 | 1,386,882 | +38,351 |
| Cf219 exported | 793,728 | 793,728 | 0 |
| Cf219 bytes | 8,025,262 | 8,025,262 | 0 |

Cf219 fixed preparation: 1,232,819; outside: 154,063; evaluation: 110,927;
encoding: 28,850; runtime unfolds: zero; slots: 326,045; generation: 1.124 s;
reported peak child RSS: 164,140 KiB. The unchanged export size is because this
path does not need the new characterization, not because proving it is free.
Proof hashes differ; no byte-identity claim is made.

All six isolated suites pass both checkers. Foundation: 148 admission-free
equations. Summary: 16 admission-free equations, 816,490 generated / 533,325
exported / 5,336,028 bytes. Query: 24 derived interfaces with five assumptions
(the four general query laws and bit-order transitivity), 555,051 generated /
371,175 exported / 3,696,367 bytes. The query suite checks the new theorem from
a different preparation order. Raw lookup tests cover numeric/edge/name queries,
empty/duplicate/gapped data and rejected false permutation witnesses. Six-shape
direct/indexed structural and actual encoding suites plus two assembly fixtures
pass both checkers, with corrupted proofs and malformed witnesses rejected.
No full633 rerun.

Report: build/four-color/summary-invariant-cf219/summary.json.
Small logs: build/four-color/summary-invariant-trial/{tests,lookups,integration}.log.
Trial dumps/certificates were deleted after checking; workspace about 2.2 GB.

Workflow: the existing recurrence and endpoint contracts avoided a duplicate
scan proof. Small API mismatches were diagnosed locally: fol_evaluate supplies
an evaluated proposition (not an object-value endpoint), and guarded rewriting
of the defined comparison uses binder-aware fol_object_congruence. Registering
the leaf as unary during recurrence transport prevents eager internal expansion.
No general unfolding limits were raised and no prover validation was weakened.

## Numeric range from sorted summary (2026-11-22)

Removed `numeric-range-from-sorted`. One paired-recurrence induction proves:
for natural n, an adjacent prefix flag equal to True implies range-prefix =
adjacent-prefix and low=high or structuralLess(low,high). The checked natural
order transitivity law handles the only order step. Under the new comparison,
the minimum/maximum selectors reduce directly to the previous low and new high;
the two flags agree by Boolean algebra. No additional endpoint scan or integer
min/max theory is needed. The final native equation is unchanged.

The numeric characterization is now itself cached as
lemma.fourcolor.summary.numeric-sorted.v1. The coupled invariant is cached as
lemma.fourcolor.summary.range-prefix.v1. They contain no graph-specific data.
The original consumer guard p0(summary) is preserved, with its roundedness
established through the checked characterization in the nonempty case.

Inventory: 184 = 145 ordinary + 24 conditional + 15 admitted (13 computational,
2 global soundness). The admission-free foundation contains 149 equations:
1,242,519 generated / 761,438 exported / 7,653,364 bytes. Against the preceding
milestone: +19,189 calls / +10,645 steps / +108,228 bytes. Its new range bridge
builder costs 20,089 generated calls, including first-use helper preparation.

Cf219: 1,405,900 calls / 793,728 steps / 8,025,262 bytes. Fixed preparation
1,251,848; outside 154,052; evaluation 110,930 (+3), encoding 28,850, zero runtime
unfolds. Slots 328,720; generation 1.246 s; reported child peak RSS 163,264 KiB.
Versus summary-invariant-cf219: +19,018 generated, unchanged export size. The
optimized cf219 path prunes the new bridge; the foundation explicitly exports
it. Query suite: 554,694 calls / 371,163 steps / 3,696,200 bytes, five remaining
assumptions; the other isolated suites retain their previous counts.

Reports: build/four-color/range-sorted-cf219/summary.json and
build/four-color/range-sorted-trial/{tests,lookups,integration}.log.
All isolated suites and numeric/edge/name lookup diagnostics pass both checkers.
The six-shape direct/indexed structure and encoding suites and two assembly
fixtures also pass both checkers, including rejection of malformed witnesses
and corrupted proofs. No full633 rerun in this milestone.
Workspace about 2.2 GB; retain small reports, remove trial dumps/certificates.

Workflow friction: a raw projected recurrence flag is not syntactically a known
proposition. Asking the induction helper to remove its rounding causes unwanted
recursion unfolding. The invariant instead uses an explicit eq(flag,True)
guard; a purely Boolean conjunct-extraction proof and the already checked
numeric characterization connect it to the original consumer. This preserves
the exact target and avoids weakening any validity check. Generic summary query
work must honor rounded model observations rather than assume arbitrary flags
are propositions.

## Checked exterior count for arbitrary valid summary models

`summary-query-count-zero` is an ordinary finitary proof. A single prefix
induction carries both endpoint order (low=high or low<high) and zero count
for a query outside the endpoints. The extension uses the model's strict-order
transitivity and leaf faithfulness to exclude the new entry, then applies one
count recurrence update. Empty folds cannot have a successful flag.

The prefix is retained as `lemma.fourcolor.summary.exterior-count-prefix.v1`.
The invariant counts an explicit `(word,query)` pair, never assuming pair eta
for arbitrary X. Observations use Eq(round(value),True); arbitrary model flags
and comparators need not be rounded. The general equality library now proves
`eq_round_true`, and the nonempty prefix view shares existing predecessor and
fold-selection proofs. No concrete list scan or runtime unfolding was added.

Inventory: **184 = 148 ordinary + 22 conditional + 14 admitted**; 12 remaining
computational admissions and two global soundness assumptions. Numeric and
edge-order zero-count adapters are now ordinary; name ordering still depends
on bit-order transitivity.

Compared with range-sorted-cf219, same inputs/options:

| Metric | Before | After | Change |
|---|---:|---:|---:|
| Generated calls | 1,405,900 | 1,463,782 | +57,882 |
| Fixed preparation | 1,251,848 | 1,309,733 | +57,885 |
| Outside preparation | 154,052 | 154,049 | -3 |
| Exported steps | 793,728 | 829,545 | +35,817 |
| Certificate bytes | 8,025,262 | 8,388,772 | +363,510 |
| Theorem slots | 328,720 | 337,226 | +8,506 |

Generation 1.184 s; reported child peak RSS 173,716 KiB; zero runtime unfolds.
This is fixed proof preparation, not multiplied by the number of queries or
graphs. The admission-free foundation now checks 150 equations:
1,300,483 generated / 797,201 exported / 8,016,227 bytes (188,937 slots,
0.965 s in the standalone run). Its increase is 57,964 calls / 35,763 steps /
362,863 bytes. Both checkers pass all six isolated suites and raw lookup tests.
Cf219 also passes both checkers; report `build/four-color/summary-query-cf219/summary.json`.
The six-shape direct/indexed structural and encoding suites and two assembly
fixtures pass both checkers, including malformed witnesses and corrupt-proof
rejection. Logs: `build/four-color/summary-query-trial/`. No full633 run yet.

Workflow: exact guarded rewriting exposed harmless context aliases; a local
alignment wrapper now resolves those before applying existing checked rules.
The final explicit-pair mismatch was substantive and corrected in the invariant,
rather than bypassed. Existing bounded diagnostics and the isolated foundation
suite identified both; no larger unfolding budget was needed.

## Checked occurrence uniqueness for valid ordered summaries

`summary-query-count-one` is now an ordinary proof. A prefix induction proves
that every query has count zero or one. For a matching new entry, leaf
faithfulness and the boundary comparison put the query above the previous high
endpoint; the existing exterior-count prefix theorem gives previous count zero.
One counter update gives one. For a nonmatching entry the counter is unchanged.
The consumer's nonabsence condition excludes the zero alternative.

The proof is cached as `lemma.fourcolor.summary.unique-count-prefix.v1`; it
retrieves the already proved exterior-count prefix. Successful whole-summary
extraction is shared by both query builders. Counts still use explicit paired
data, and arbitrary model observations remain rounded. No new assumptions,
concrete scans, or runtime unfolding were introduced.

Inventory: **184 = 152 ordinary + 19 conditional + 13 admitted**: 11
computational admissions plus two global soundness assumptions. In addition
to the generic law, numeric and edge-order count-one adapters and the indexed
numeric uniqueness interface now have no experimental dependencies.

Same cf219 inputs/options as summary-query-cf219:

| Metric | Before | After | Change |
|---|---:|---:|---:|
| Generated calls | 1,463,782 | 1,488,940 | +25,158 |
| Fixed preparation | 1,309,733 | 1,334,893 | +25,160 |
| Outside preparation | 154,049 | 154,047 | -2 |
| Exported steps | 829,545 | 843,486 | +13,941 |
| Certificate bytes | 8,388,772 | 8,530,345 | +141,573 |
| Theorem slots | 337,226 | 340,446 | +3,220 |

Generation 1.287 s; reported child peak RSS 172,528 KiB; zero runtime unfolds.
The additional cost is fixed preparation. Admission-free foundation: 151
schemas, 1,325,717 generated / 811,145 exported / 8,157,789 bytes, adding
25,234 calls / 13,944 steps / 141,562 bytes. Both checkers pass all six isolated
suites, raw lookup diagnostics and cf219. Report:
`build/four-color/summary-one-cf219/summary.json`; logs:
`build/four-color/summary-one-trial/`. Six-shape direct/indexed structural and
encoding suites and two assembly fixtures also pass both checkers, with
malformed witness/encoding and corrupt-proof rejection. No full633 rerun.

Workflow: reusable exterior bounds and count-step interfaces made the new
induction straightforward. The first proof run succeeded. The inventory test
caught an additional newly independent consumer (indexed numeric uniqueness),
and its expected dependency counts were corrected to the actual checked graph.

## Checked zero intersection for separated summaries

`summary-query-inter-zero` is now proved over the ordinary finitary library.
A prefix induction on the left list keeps the right summary fixed. Each of
its two separation orientations transfers to the shorter left prefix, using
strict-order transitivity and the existing weak endpoint-order invariant.
Faithful leaf endpoints put the new entry outside the right summary's range;
the previously checked count-zero theorem makes its intersection row false.
One recurrence update then preserves zero. Empty left summaries cannot have
a successful flag; the singleton base uses the same count-zero interface.

The prefix is cached as
`lemma.fourcolor.summary.separated-intersection-prefix.v1`. The complete
exterior-count theorem is now cached too, avoiding 5,559 repeated generated
calls in this preparation without changing the exported dependency graph.
The right summary is an already computed value and must be lifted whole;
its internal model bodies are rebased only when actually evaluated. Dependency
preparation happens before the consumer's fold scope. No new assumption or
concrete list traversal was added, and runtime unfolding remains zero.

Inventory: **184 = 155 ordinary + 17 conditional + 12 admitted**; ten
computational admissions and two global soundness assumptions remain. Numeric
and edge-order intersection-zero adapters are now ordinary; name ordering
still needs bit-list transitivity.

Same cf219 input/options as summary-one-cf219:

| Metric | Before | After | Change |
|---|---:|---:|---:|
| Generated calls | 1,488,940 | 1,535,222 | +46,282 |
| Fixed preparation | 1,334,893 | 1,381,175 | +46,282 |
| Outside preparation | 154,047 | 154,047 | 0 |
| Exported steps | 843,486 | 870,344 | +26,858 |
| Certificate bytes | 8,530,345 | 8,802,865 | +272,520 |
| Theorem slots | 340,446 | 346,829 | +6,383 |

Generation 1.681 s; reported child peak RSS 175,356 KiB. Timing was collected
alongside regression tests and should not be interpreted as a speed comparison.
The added cost is fixed library preparation, not per-graph/query evaluation.
Admission-free foundation: 152 equations, 1,372,056 calls / 837,984 steps /
8,430,055 bytes (+46,339 / +26,839 / +272,266).
All six isolated suites and raw lookup tests pass both checkers, as does cf219.
Report: `build/four-color/summary-inter-cf219/summary.json`; logs:
`build/four-color/summary-inter-trial/`. Six-shape direct/indexed structural and
encoding suites and two assembly fixtures also pass both checkers, including
malformed witness/encoding and corrupt-proof rejection. No full633 rerun.

Workflow: exact diagnostics located a prerequisite prepared under the wrong
fold scope and a lifted-value/rebased-body confusion. Fixing these at their
interfaces let the induction and final assembly check without larger unfolding
budgets. The existing exterior-count result and intersection recurrence avoided
new arithmetic or membership theories.

## Checked right-concatenation intersection and completed summary queries

`summary-query-inter-right` now has an ordinary finitary proof. Three reusable
interfaces avoid any new concrete list processing:

- `lemma.fourcolor.arithmetic.small-sum.v1`: a natural sum equal to zero or one
  has a zero summand. Its symbolic successor case reuses the existing zero-sum
  test, with no integer-order theory.
- `lemma.fourcolor.count.small-concat-disjoint.v1`: a concatenated occurrence
  count of zero or one means the query is absent from at least one block.
  This reuses count concatenation and proved naturalness of the counters.
- `lemma.fourcolor.intersection.disjoint-right.v1`: if every object is absent
  from at least one of two right blocks, intersection with their concatenation
  adds the two intersection counts. A prefix induction shares the existing
  recurrence, count closure and conditional-addition recipes.

The summary-specific assembly uses ordered count uniqueness to discharge that
no-overlap premise at the quantifier's actual counterexample. It does not need
comparator totality or separately successful summaries for the two blocks.
The complete count-one theorem is now cached under
`lemma.fourcolor.summary.unique-count.v1`, just like count-zero.

All four generic summary queries are now ordinary proofs. Inventory:
**184 = 158 ordinary + 15 conditional + 11 admitted**. Nine computational
admissions plus the two global soundness assumptions remain. All numeric/edge
query adapters are ordinary. The name model still depends on bit transitivity.

Same cf219 input/options as summary-inter-cf219:

| Metric | Before | After | Change |
|---|---:|---:|---:|
| Generated calls | 1,535,222 | 1,564,712 | +29,490 |
| Fixed preparation | 1,381,175 | 1,410,665 | +29,490 |
| Outside preparation | 154,047 | 154,047 | 0 |
| Exported steps | 870,344 | 888,972 | +18,628 |
| Certificate bytes | 8,802,865 | 8,991,809 | +188,944 |
| Theorem slots | 346,829 | 350,896 | +4,067 |

Generation 1.372 s; reported child peak RSS 175,616 KiB; no runtime unfolds.
Admission-free foundation: 153 equations, 1,401,593 generated / 856,592 exported /
8,618,789 bytes (+29,537 / +18,608 / +188,734).
The isolated query suite is 954,311 calls / 618,227 steps / 6,201,671 bytes:
its larger increase also includes count-concatenation and arithmetic preparation
already present in the full structural pipeline. Only bit transitivity is
assumed there; 22 query/model interfaces are ordinary and six conditional.

Both checkers pass all six isolated suites, raw lookup diagnostics and cf219.
Report: `build/four-color/summary-right-cf219/summary.json`; logs:
`build/four-color/summary-right-trial/`. Six-shape direct/indexed structural
and encoding suites and two assembly fixtures also pass both checkers, with
malformed witness/encoding and corrupt-proof rejection. No full633 rerun.

Workflow: searching the existing counter library found both concatenation
absence and the generic sum-zero test, avoiding duplicate proofs. The one
proof mismatch was a base-case normalization: integer addition returned toInt(0),
so the base now uses the existing natural-sum-zero interface rather than trying
to unfold that normalization definition. No extra unfolding budget was needed.

## Bit-list cons comparison: ordinary reverse-scan proof

Removed `bit-less-cons` from the admission set. Its native equation is unchanged:
for X=(a,u), Y=(b,v),

    bitLess(cons(a,u),cons(b,v)) = (eq(a,0) && eq(b,1))
                                      || (eq(a,b) && bitLess(u,v))

The cached `lemma.fourcolor.bit.cons-prefix.v1` uses natural-recursion
congruence to compare exactly len(u) updates. The seed compares successor
lengths; each update uses at-tail, successor comparison and subtraction.
`four_color_subtract_before` reuses the existing bounded additive remainder and
prefix cancellation theorems to show that the relevant index is a successor.
It also supplies naturalness, so no index argument is silently assumed typed.
The final update uses the natural-recursion successor theorem directly, reads
the two heads, and refolds the tail comparison. An equality-transitivity argument
rules out equal heads simultaneously equal to 0 and 1, allowing the final
Boolean rearrangement. Equal arbitrary non-bit heads remain valid.

Both reusable facts are ordinary named kernel theorems; no new assumptions or
per-instance laws are introduced. Current inventory:
**184 = 159 ordinary + 15 conditional + 10 admitted**. Eight computational
admissions and the two global soundness interfaces remain.

Same cf219 input/options as summary-right-cf219:

| Metric | Before | After | Change |
|---|---:|---:|---:|
| Generated calls | 1,564,712 | 1,588,035 | +23,323 |
| Fixed preparation | 1,410,665 | 1,433,992 | +23,327 |
| Outside preparation | 154,047 | 154,043 | -4 |
| Exported steps | 888,972 | 902,116 | +13,144 |
| Certificate bytes | 8,991,809 | 9,124,359 | +132,550 |
| Theorem slots | 350,896 | 354,096 | +3,200 |

The four-call outside reduction is Boolean preparation; evaluation (110,927)
and encoding (28,850) are unchanged. No runtime unfolds. Generation 1.660 s
and reported child peak RSS 208,196 KiB were measured alongside independent
regression processes, so this is not a controlled timing comparison.
The admission-free foundation now contains 154 equations: 1,425,078 generated /
869,610 exported / 8,750,072 bytes (+23,485 / +13,018 / +131,283).

Reports: `build/four-color/bit-cons-cf219/summary.json` and
`build/four-color/bit-cons-trial/`. All six isolated suites, raw lookup diagnostics
and cf219 passed both checkers. Full catalog replay remains reserved for closure
of the computational admission inventory.

Workflow: the bounded-remainder library avoided another subtraction induction.
Two integration pitfalls were caught by checked construction: recursive
operations require binder-aware object congruence, and generic structural
schema builders must be applied at their advertised X/Y template before
instantiation. The final scan update instead uses its known-natural count
directly, avoiding an unnecessary normalization round trip. No unfolding budget
was increased and no prover/kernel boundary was changed.

The subsequent six-shape direct/indexed structural and encoding suites and
two assembly fixtures also passed both checkers, including malformed witness,
encoding and corrupted-proof rejection. No full633 rerun. Trial dumps and
proofs were pruned; the workspace remains about 2.2 GB.

## Bit-list transitivity and ordinary name-query interfaces

`bit-order-transitive` is now proved. Induction is on the middle list's length,
quantifying the three lists as one paired tuple. The empty-middle case uses the
general empty-right comparison; the nonempty case reconstructs lists through
`list-nonempty-decomposition` and invokes the existing four-branch lexicographic
calculation with the tail induction hypothesis. That helper now accepts a
common guard; old unconditional callers retain their direct path. Equal heads
need not be bits. Zero/non-list inputs are handled by proved normalization.
The induction records exact truth of the raw implication under a rounded guard,
rather than requiring a separate roundedness induction for the bit scan.

The new list challenge is ordinary finitary library infrastructure: a nonempty
normalized list is cons(head,tail), and its length is the successor of the tail
length. Function extensionality, natural predecessors, cons indexing and the
existing graph builder prove it. All 56 list challenges pass fresh construction,
continuation and saved-result reuse. Standalone decomposition: 8,478 own calls,
220,451 exported steps / 2,156,267 bytes including prerequisites; reuse 6 calls /
4 steps / 40 bytes. Report:
`build/proof-dev/list-nonempty-decomposition-verify/report.json`.

The bit transitivity assumption is gone. Its name-order/model/query consumers
are now ordinary as well: **184 = 166 ordinary + 9 conditional + 9 admitted**.
Seven computational admissions remain (two numeric-range queries, two sorted
views, three bulk-tree laws), together with the two global soundness assumptions.
The nine conditional interfaces are eight bulk specializations and right
sorted-view intersection. The isolated 29-equation query suite now has no
experimental assumptions.

Added optional `UM4CT_PROFILE_SCHEMAS=1`, which writes
`PREFIX.schema-profile.log` for fixed preparation. It exposed accidental
unfolding in the empty-right helper: keeping comparison/list operations folded
reduced its own calls from **85,728 to 2,782**. The full transitivity preparation
fell from 120,138 to 37,192 inclusive calls. Final named own costs in the
foundation run (add exclusive costs only):

| Builder | Own generated calls |
|---|---:|
| Transitivity | 16,327 |
| Comparison normalization | 9,629 |
| Empty-right comparison | 2,782 |
| Nonempty list decomposition, with existing preparation | 8,200 |

This optimization also removes 18,371 exported steps / 187,251 bytes from
cf219 compared with the first passing transitivity implementation. Profiling
on/off gives byte-identical dumps and certificates; both checkers accept them.
The logs and compact named breakdown are in `build/four-color/bit-trans-trial/`.

Against the previous checked bit-cons-cf219 baseline, same input and options:

| Metric | Before | After | Change |
|---|---:|---:|---:|
| Generated calls | 1,588,035 | 1,624,944 | +36,909 |
| Fixed preparation | 1,433,992 | 1,470,901 | +36,909 |
| Outside preparation | 154,043 | 154,043 | 0 |
| Exported steps | 902,116 | 926,286 | +24,170 |
| Certificate bytes | 9,124,359 | 9,370,251 | +245,892 |
| Theorem slots | 354,096 | 359,782 | +5,686 |

Graph evaluation (110,927), encoding (28,850) and zero runtime unfolding are
unchanged. Generation 1.609 s; reported child peak RSS 209,052 KiB, collected
alongside tests rather than as a controlled timing comparison. Report:
`build/four-color/bit-trans-fold-cf219/summary.json`.

The admission-free foundation now checks 157 equations: 1,469,175 calls /
897,897 steps / 9,037,920 bytes. The isolated query suite checks 29 equations:
1,061,889 calls / 687,782 steps / 6,906,223 bytes. Both checkers pass all six
isolated suites, raw lookups and cf219. No full633 rerun; that remains a final
computational-closure gate.

Workflow: ordinary list decomposition closed the missing structural-induction
interface; reuse of lexicographic transitivity avoided duplicating the head
case analysis. The cost profile caught the important unfolding detour before
repeating it across graphs. A normalized length application retained in an old
definition is now aligned through its actual kernel definition equation, not
an expanded recursive body. No axioms, kernel or independent implementation
were changed.

Final six-shape direct/indexed structural and encoding suites, plus two
assembly fixtures, passed both checkers after the fold optimization. Malformed
witnesses/encodings and corrupted proofs were rejected. Temporary trial
certificates are pruned; compact reports and logs remain.

## Numeric range queries without sortedness

`numeric-range-count-zero` and `numeric-range-count-full` are now ordinary
finitary proofs in `range-query-proofs.c`. The original native equations and
query representation are unchanged. A single named prefix induction supplies:

- ordered, natural extrema whenever the validity flag is true;
- count zero for an exterior query;
- count equal to prefix length when both extrema equal the query.

This is not a specialization of the strict sorted-summary theorem: duplicates
and arbitrary order must be allowed. The normalized-extrema invariant supplies
natural operands to two cached scalar selector laws. A separate scalar interval
law propagates weak bounds and uses antisymmetry to show that a collapsed join
has all three input endpoints equal. The induction then applies one counter
update. Empty input is excluded only under the observed validity flag; the
unconditional final equations retain their original false-guard branch.

`summary-laws.c` now shares its nonempty seeded-prefix view with numeric ranges,
including predecessor naturalness, successor=length and the raw fold equation.
No concrete list traversal or new experimental assumption was added.

Inventory: **184 = 168 ordinary + 9 conditional + 7 admitted**. Five
computational admissions remain (two sorted-view laws and three bulk-tree laws),
plus the two global soundness assumptions. The conditional interfaces remain
eight bulk specializations and right sorted-view intersection.

The admission-free foundation checks 159 equations: 1,536,047 generated /
937,603 exported / 9,442,075 bytes. Increase over the preceding foundation:
66,872 calls / 39,706 steps / 404,155 bytes. Named exclusive preparation:

| Builder | Own generated calls |
|---|---:|
| Shared query prefix | 29,100 |
| Exterior selector bounds | 6,793 |
| Weak selector bounds | 8,646 |
| Joined interval / equal-extrema reduction | 10,996 |
| Count-zero final assembly | 6,305 |
| Count-full final assembly | 4,899 |

Cf219: 1,694,148 generated / 926,286 exported / 9,370,257 bytes;
fixed preparation 1,538,694, outside 155,454, 367,074 slots, zero runtime unfolds.
Compared with bit-trans-fold-cf219, +69,204 generated includes +67,793 fixed
preparation and +1,411 outside (recipe preparation accounts for +1,380).
The number of concrete recipe applications and compositions is unchanged.
Exported steps are identical: this default graph path does not use the two
range-query laws. The +6 certificate bytes reflect changed IDs/layout.
Generation 1.512 s, reported child peak RSS 203,896 KiB; collected alongside
other tests, not a controlled timing comparison.

Both checkers pass the foundation, all six isolated suites, raw lookup tests,
cf219, six-shape direct/indexed structural and actual encoding suites, and two
assembly fixtures. Malformed witnesses/encodings and corrupted proofs are
rejected. Raw lookup tests require both query laws to be ordinary and cover
unsorted/duplicate data, gaps and endpoint queries. No full633 rerun yet.
Reports: `build/four-color/range-count-cf219/summary.json`,
`build/four-color/range-zero-trial/`. Trial certificates are removed after
checking, retaining compact reports and logs. No kernel/axiom changes.

Workflow: the existing normalized-prefix proof and shared seeded-fold view
avoided re-proving length arithmetic. The only failed proof alignment was an
already simplified selector in weak-order case analysis; explicit endpoint
alignment fixed it without unfolding the recurrence. The current profiling
and regression tools were sufficient; no additional tooling was needed.

## Checked finite reindexing

The two remaining permutation admissions, `sorted-view-count` and
`sorted-view-inter-left`, have ordinary proofs in `reindex-proofs.c`.
Right-intersection transport was already derived from count preservation and
is now admission-free too. Indexed inventory: **184 = 171 ordinary + 8
conditional + 5 admitted**. Only bulk-fold-leaf, bulk-fold-fork and bulk-readback
are computational admissions; structure-soundness and encoding-soundness remain
global mathematical obligations.

The checked witness supplies a left inverse, bounded indices and equal values.
The shared functionGraph model is injective and onto its finite index domain.
Three new general cardinal results live in `prover/sets/finite-count.inc`:
counting a predicate equals cardinality of selected indices; a finite injective
endomorphism is onto; an injection preserves selected-image cardinality. One
prefix induction connects the witness checker to its universal row statement.
No graph-specific induction or concrete permutation traversal is introduced.

Cf219 with indexed orbits and actual encoding: 2,465,890 generated calls,
1,418,658 exported steps, 14,376,738 bytes; fixed preparation 2,310,321,
443,944 theorem slots, 2.0461s generation, reported child peak RSS 254,708 KiB.
Against range-count-cf219: +771,742 calls, +492,372 steps, +5,006,481 bytes.
Only 115 additional calls are outside fixed schema preparation; runtime
unfolds remain zero. This is added mathematical evidence replacing assumptions,
not an optimization of the original admitted certificate.

Admission-free foundation: 162 interfaces, 2,315,846 calls / 1,427,686 steps /
14,422,465 bytes. The isolated three-interface reindexing proof is 1,304,485
calls / 886,234 steps / 8,930,428 bytes. Inclusive preparation for count is
726,157 calls, left intersection 26,605, right intersection 7,483; these include
shared named prerequisites and must not be summed with their descendants.
The checked-row invariant itself is 6,430 inclusive and the permutation model
7,306. Counter-to-cardinality adapters cost 429 / 499 calls.

Verification: all six isolated suites, raw lookups including five false
permutation witnesses, cf219, six-shape direct/indexed structural and actual
encoding suites, and two assembly fixtures pass both checkers. Each new cardinal
challenge also passes fresh, continuation and saved-theorem reuse verification;
reuse costs 6 generated / 4 exported / 40 bytes. Full633 is deferred until bulk
closure. Reports: `build/four-color/reindex-checked-cf219/summary.json`,
`build/four-color/reindex-trial/preparation.json`, and
`build/proof-dev/filter-transport-verify/report.json`.

Workflow: isolated admission-free suites tested consumers unused by cf219;
fresh runs exposed lazy graph-recipe preparation under constructor folds.
The fix prepares those recipes before installing folds and opens only the
named domain/image/application wrappers at the representation boundary.
Explicit rounded-predicate evaluation avoids confusing roundBool with its ite
body. No kernel, ordinary axiom, or mathematical statement was weakened.

## Readback closure (2026-11-22)

Both generic constructor equations and the original native readback equation
are now proved from the ordinary finitary axioms. The bulk-only suite proves
all eleven interfaces with no experimental admissions. The full structural
inventory has 182 ordinary equations and only two fixed global mathematical
assumptions: structure-soundness and encoding-soundness.

The binder/induction proofs are prepared once. Generated certificates retain
the same native application path and do not unfold the tree evaluator. See
Current.md for verification status and History.md for preparation/application
cost separation. `structure-survey.py --jobs 4` runs a bounded parallel catalog
audit; the default remains one worker, with identical statements and cleanup.
