# Direct scalar count certificates (experimental)

## Construct wildcard runs directly

`MM4CT_RUN_BOXES=1` constructs runs of two or more `(0,0)` intervals with
the existing, ordinarily defined `localUniversalPrefix(n,tail)`. This is an
alternative constructor encoding of the same input lists, not an equality
asserted between independently built nodes. It avoids constructing dense runs
and then proving their conversion at each subset query. Source records retain
their original encoding. The option is scoped to semantic-bound families via
`GroundCheckFamily::interval_run`; unrelated structural/coloring stages are not
changed by the environment flag.

Four additional fixed readback equations cover length, list normalization,
raw indexing and padded interval indexing. Prefix skipping uses the existing
offset equation. Host flattening only selects witnesses; native queries prove
their actual endpoints. Total prefix is now 144 admitted / 190 proved schemas.

Matched sparse bound 4 (same decoded data, all cold preparation included):

| Metric | Boolean guards | Direct runs |
|---|---:|---:|
| Generated calls | 2,301,808 | 2,294,745 |
| Exported steps | 1,546,362 | 1,540,146 |
| Bytes | 17,701,776 | 17,356,640 |
| Used slots | 786,524 | 779,698 |
| Generation seconds (loaded machine) | 2.04 | 2.03 |
| Five exclusion subset checks | 4,335 | 2,985 |

Distinct bound 0 -> 4 continuation improves 405,309 -> 398,522 generated
calls and 20,976,227 -> 20,546,972 bytes. Total generation including the prime
improves 2,753,404 -> 2,743,869. These remain bounded samples, not a full-degree
or catalog estimate. The full 10% goal remains open.

`run-boxes-final-check.json` covers the nine positive fixtures and two
rejections. Additional readbacks compare ordinary cons lists with prefix
construction for 0/1/2/5 wildcard cells, three tails, both indexed interfaces,
padding and containment in either direction as applicable. `run-boxes-control.json`
checks that disabling the new constructor preserves the preceding certificate.
Reports and commands use the same managed 20-second, 1-GiB, 32-MiB limits as
the other semantic probes; temporary certificates are deleted.

The optional host-only `MM4CT_PROFILE_COORDINATE_SUPPORT=1` diagnostic counts
the support needed separately for each constrained coordinate of an exclusion.
For bound 4 there are 35 such coordinate obligations: 14 follow from the target
alone, 21 from the target plus **one** positive branch box, none needs two.
This is witness information, not proof evidence. In contrast, the current
consumer constructs 14 positive box contributions across five full-box meets.

### Next direct implication contract (not implemented)

Prove `P = P && fit(E,obs)` with `P = G && fit(T,obs)`, rather than first
proving `G => fit(wholePositiveMeet)` and then whole-box containment. Each
coordinate selects zero, one or two original positive boxes; interval endpoints
need at most two, but every chosen interval implication must be kernel-checked.
A folded offset-fit definition can combine only constrained cells, skipping
prefix constructors directly. Prepared native schemas should consume exactly
the positive absorption facts, the coordinate containment facts and the already
proved suffix absorption. Close against `G => !fit(E)` into the existing guarded
zero-count endpoint. Include all definition/recipe preparation in cold and
distinct-bound comparisons; reject the design if this is merely another costly
conversion. Do not restore the rejected general fixed-predicate compiler.

## Direct Boolean branch guards

`MM4CT_PREDICATE_GUARDS=1` replaces descendant `localStateAllows` guards
by actual Boolean conjunctions. The root and final count/map statement stay
unchanged. A target split is simply `G && fit(T)` / `G && !fit(T)` and a
prepared Boolean partition equation. Ten fixed mathematical schemas connect
the root, checked geometry, and indicator counts; no branch or finite witness
is admitted. Boolean preparation uses explicit algebra (134 calls), not search.
Total prefix: 140 admitted and 190 ordinarily proved schemas.

Exclusion witnesses select a deletion-minimal sufficient subset of the original
positive branch boxes, retaining the first-box width convention. This is only
a host witness heuristic, not a claimed minimum-cardinality core: each selected
positive fact, containment and negative fact is kernel-checked. Bound 4 uses
14 of 19 candidate positive restrictions across five witnesses. Padded
`localSubset` already checks every constraint in the excluded box, including
coordinates beyond the source length, where the source interval is universal.
Thus the new exclusion interface needs no separate width premise. It does not
assert the converse of the positive meet implication (meet truncates left).

Matched sparse bound 4, all cold preparation included:

| Metric | Folded queries | Boolean guards + selected support |
|---|---:|---:|
| Generated calls | 2,306,562 | 2,301,808 |
| Exported steps | 1,547,976 | 1,546,362 |
| Certificate bytes | 17,688,873 | 17,701,776 |
| Used slots | 788,800 | 786,524 |
| Generation seconds (loaded machine) | about 2.01 | about 2.04 |
| Target-split calls (28 splits) | 4,430 | 441 |

The cold byte count **increases** slightly. On distinct-bound continuation
(prepare bound 0, then prove 4), generated calls drop 408,219 -> 405,309 and
bytes drop 20,998,843 -> 20,976,227. Total generation including the prime drops
2,761,590 -> 2,753,404. These are small improvements, not evidence for the 10%
goal or a full-catalog estimate. This backend remains opt-in.

The five exclusion witnesses cost 6,883 calls: 2,233 for positive/negative
properties, 4,335 for containment, and 315 for closing the implication. These
are disjoint subphases. Witness selection counts have zero calls in the profile;
they count candidates/selected restrictions, not kernel work. Whole subset
evaluation and guard-property transport remain avoidable-overhead candidates.

Reports: `predicate-width-bound4.json`, `predicate-support-shared-0-4.json`,
and the final suite `predicate-final-check.json` under `build/four-color/`.
The suite adds an impossible-state terminal (bound 0) and checks padded
containment implications against the original `partFit` definition on empty,
unequal-length, bounded, universal and empty-interval boxes. These diagnostics
do not use the new predicate schemas to establish their conclusions. As with
earlier diagnostics, unused checks are pruned from the final certificate.
Nine positive fixtures pass both checkers; malformed quiz input and a wrong
bound are rejected. The default backend's eight-positive-case control suite
also passes (`predicate-control-check.json`). Temporary dumps/certificates are
deleted by the runner; workspace remains 2.6 GB.

A shared conjunction-path experiment was removed: it saved only 90 generated
calls but added 648 exported steps / 35,278 bytes on bound 4. Do not revive it
solely on generation counts (`predicate-cubes-bound4.json`).

## Latest bounded redesign trial: folded queries

Two further opt-in changes remove repeated interpretation, without changing the
guarded/map conclusion:

- `MM4CT_INTERVAL_FACTS=1` keeps `localRangeWithin(box,(index,range))` folded.
  A symbolic intersection inherits a proved interval consequence from either
  operand; the right rule explicitly checks the left length. If both operands
  are needed, the ordinary, already compiled interval definition is evaluated.
  Two fixed mathematical implications are admitted globally, not per box.
- `MM4CT_QUIZ_KEYS=1` constructs parent and face key lists once per quiz.
  Subsequent queries count occurrences in those lists, using the existing
  list-count machinery. Parent keys omit the second copy of an equal LR child;
  face keys omit tag-zero questions. Two global count equalities and four
  constructor-fold equations replace repeated row scans. Concrete lists and
  their counts are kernel-proved. Key-list facts can be shared by the existing
  bounded source store; there is no new unbounded cache.

The two layers together add eight fixed schemas to the previous 122, leaving
190 schemas proved from the ordinary library. They do **not** eliminate the
remaining mathematical admissions.

Matched cold sparse bound 4 (includes all preparation):

| Metric | Previous guarded scalar | Folded queries |
|---|---:|---:|
| Generated calls | 2,327,667 | 2,306,562 |
| Exported steps | 1,570,462 | 1,547,976 |
| Bytes | 17,941,093 | 17,688,873 |
| Used slots | 808,655 | 788,800 |
| Generation seconds (loaded machine) | about 2.06 | about 2.01 |

The five intersection witnesses drop 8,817 -> 6,335 calls. Quiz/map import
drops 384,927 -> 365,791; not all of that phase is quiz counting. With distinct
bound 0 prepared first, folded intervals alone cost 427,248 continuation calls;
adding the key lists reduces this to 408,219. These are checked **samples**, not
an extrapolated full-catalog total. Same-input continuation is 70,345 calls and
is likewise not representative of distinct bounds.

Reproduction and reports:

```
make -j2 build/four-color/guarded-bound-certificate
MM4CT_INTERVAL_FACTS=1 MM4CT_QUIZ_KEYS=1 \
  python3 tests/test-four-color-guarded-scalar.py
```

`build/four-color/folded-queries-check.json` covers eight positive cases and two
rejections: dense/sparse inputs, root-only and empty counts, same-input evaluator
destruction/reuse, a shared coordinate-split DAG, malformed quiz roots and an
incorrect requested bound. Both checkers accept each positive certificate.
The diagnostic case also compares the new queries with original definitions:
588 interval queries (empty/unequal boxes, combined bounds, beyond-end reads),
and 24 quiz count queries (all tags, duplicate LR child, prefix counts, missing
keys and out-of-range face lookup). These diagnostic equations are checked
during generation; dependency pruning omits them from the final certificate.
Distinct-bound replay is in `quiz-keys-shared-0-4.json`; cold routing in
`quiz-keys-bound4.json`. All large artifacts are deleted by the runners.

Rejected, removed experiments:

- Compiling each excluded box into a fixed conjunction saved runtime work but
  its preparation did not amortize on distinct bounds 0/4. Cold generation and
  bytes increased. Do not restore this merely on a same-input reuse result.
- Keeping the observation universally free until final closure saved 336 calls
  but added 238 exported steps (12,465 cold bytes). A bounded cache of group,
  conflict and independence equations found no reuse between bounds 0/4.
  No alternate observation backend remains in the source.
- Direct per-cons offset assembly also increased bytes; removed.

The full 10% target remains **unmet and unmeasured for this replacement**.
These are useful scan removals, not evidence that the remaining cost is necessary.

### Boolean-guard consumer contracts (now implemented above)

Keep the root guard `G = localStateAllows(root,observation)`, but represent a
target split directly as `G && fit(target)` / `G && !fit(target)`. Propagate
native absorption facts rather than reconstructing a `localStateAllows` term
and exclusion-list queries at every descendant. The unchanged end consumer is
still `G = G && upper(originalCount,limit)`.

Required contracts, before writing another backend:

1. Root positive/negative facts: derive `G = G && fit(rootBox)` and the needed
   `G = G && !fit(excludedBox)` facts once, with actual indexed readbacks.
2. Branch cover and inheritance: fixed Boolean recipes consume those exact
   facts; no semantic box operation is needed for a target split itself.
3. Coordinate zero: select an original positive box along the branch whose
   interval conflicts with the target. Check that pair once, then consume the
   positive absorption fact and native conflict. Host interval summaries only
   choose witnesses; they do not justify an implication.
4. Exclusion zero: consume a proved positive-box conjunction, its checked
   containment in the forbidden pattern, and a negative absorption fact.
   Preserve truncation/length conditions when translating box intersections
   to predicate conjunctions. Do not scan the accumulated exclusion list.
5. Coordinate splits and merged DAG nodes need equally explicit contracts;
   reject unsupported cases rather than silently using the old interpreter.
6. Close the same count inequality by the existing native sum/group recipes.
   Charge root predicate preparation, branch transport and final closure
   separately. Measure cold and distinct-bound cases against folded queries.

This directly targets repeated state representation work. Merely changing the
observation variable or adding a broad theorem cache did not do that.

This replaces the *representation* of a bound proof: Boolean pattern functions
and natural sums, instead of interpreting a list of search states and repeatedly
materializing interval tables. The first two unchanged archived bounds now close
through the existing guarded/map consumer; guarded nonnegative counting is
implemented below, while signed coverage and the full efficiency target remain open.
The unchanged end-to-end 4CT objective and the 10% budget remain open.

## Implemented, kernel-checked core

`cube-facts.cpp` constructs each pattern as a balanced conjunction of tests.
Before defining that conjunction, it orders and deduplicates the tests. This
is a constructor convention, **not** an unchecked equality between existing
symbols. Separate occurrences of the same pattern are never deduplicated from
a count.

A literal witness is an actual native theorem `P = and(P,L)`. To descend a
conjunction, the two child witnesses share one packed pair and one substitution
context. Each subtree view is derived at most once per pattern. A conflict is
`false = and(P,Q)`, proved from complementary literal witnesses. Disjunction
separation consumes already proved conflicts; a missing leaf conflict fails.
All these schemas are proved from the ordinary Boolean axioms. Generic Boolean
search occurs only during fixed preparation, never per pattern/conflict.

`experiment/scalar-count.cpp` counts patterns as `roundBool(P)` and combines
them with the existing totalized natural addition. `patternCountUpper(x,n)`
is the **defined** predicate `not(structureLt(n,x))`. The counter compiles:

1. A mutually exclusive group: its sum equals the rounded disjunction of its
   patterns. A single numerical upper-bound theorem then bounds it by one.
2. The sum of the group bounds: the small numeral additions are proved from
   successor equations and cached, not admitted as a table.
3. An actual kernel monoid equality between the sum in input order and the
   regrouped sum. Every occurrence, including repeated patterns, is preserved.
   The final theorem refers to the original input-order sum.

The nine fixed experimental mathematical equations are: indicator bound;
addition of bounds; sum of disjoint indicators; natural normalization of zero
and successor; addition of zero and successor; addition commutativity and
associativity. They are declared before reading any instance. Their mathematical
proofs remain deferred, as authorized for this experiment. No finite grouping,
conflict, numeral calculation, or permutation is admitted.

The current monoid normalizer uses a shared ordered spine. It is an initial
small-pattern implementation, not a claim of optimal large-array permutation
cost. Its cost is reported separately, so it cannot hide in the counter.

## Measurements and reproducible checks

```
make -j2 check-four-color-scalar-count
python3 tests/test-four-color-count-groups.py \
  --archive build/four-color/degree10-archive/presentation.gz
```

Both kernel checkers accept the generated proofs. Missing conflict evidence and
false conflict witnesses are rejected. Fixtures exercise duplicate literals,
duplicate pattern occurrences, reversed pair orientation, multi-level groups,
and nontrivial regrouping. Temporary dumps and certificates are deleted.

Two actual simplified pattern sets from the first degree-10 hubcap give:

| Counting task | 13 patterns / 4 groups | 12 patterns / 4 groups |
|---|---:|---:|
| Shared library preparation, fresh run | 12,789 | 12,789 |
| Literal projections and conflicts | 812 | 679 |
| Group normalization | 705 | 605 |
| Bound assembly / small arithmetic | 143 | 143 |
| Input-order permutation / final publication | 644 | 567 |
| **Work after preparation** | **2,304** | **1,994** |
| Exported steps, including used preparation | 6,658 | 5,658 |
| Certificate bytes | 62,840 | 53,213 |
| Used theorem slots | 2,267 | 2,178 |

Generation is about 0.003 seconds per sample on this machine; step counts are
the optimization metric. Peak RSS is about 20,000 KiB in the checked runner.
These are **counting-core certificates**, not complete
archived bounds: catalog import, root-dependent removal of other patterns,
interval-to-Boolean transport, and presentation closure are not included.
In particular, the two original tables have 57 targets, not 13/12. Do not
compare this table as if the old and new endpoints were identical.

Report: `build/four-color/count-groups-permuted.json`. The later report
`count-groups-final.json` adds the edge-case fixtures. The earlier
`count-groups-native.json` preceded the input-order equality and has a different
endpoint. `count-cubes-{tests,shared,final}.json` isolate the Boolean component;
top-down shared projections reduced its first sample's conflict phase from
1,444 to 958 calls (including its separate test's truth-closing overhead).

## Checked original-bound integration

`experiment/scalar-bound-proof.cpp`, selected by `MM4CT_SCALAR_BOUNDS=1`, now
proves the unchanged degree-10 bounds 5 and 6. It fails explicitly when its
bounded host grouping proposal finds no supported cover; it never falls back
to the old search proof. A host partition only selects witnesses. All selected
pair conflicts and the exact occurrence-preserving sum equality are checked by
kernel derivations.

The patterns are the actual `partFit(box,observation)` functions. A native
coordinate readback proves `localPatternApart((boxA,boxB),index)`; one fixed
mathematical law converts that to a Boolean conflict. `CubeFacts` validates and
retains the actual `false = and(P,Q)` theorem. It does not expand `partFit`.
This supersedes the proposed literal-by-literal import: a coordinate conflict
is more direct for the current pairwise group consumer.

The ordinary definition `localPatternCount(table,observation)` abbreviates the
existing full fit count. Fixed cons/concat laws connect it to the sum on the
table's **actual constructor tree**. `localPatternWitness(table,n)` chooses a
counterexample to the unconditional pointwise bound. Proving the bound at that
observation suffices to close `localCountUpper(state,(table,n))` for any state.
Binders stay in one fixed mathematical interface; no observation universe is
enumerated. Root pruning is still proved by the previous residual-count rules,
and count-equivalence transport restores the original table.

Besides the nine scalar mathematical equations, the integration adds six
constructor-count equations, coordinate separation, counterexample closure,
and upper-bound transport through count equivalence: **18 fixed equations** in
all. Their mathematical proofs remain deferred. No input-dependent theorem is
admitted. The definitions add no assumptions or opaque symbols.

| Complete bound phase (generated calls) | bound 5 | bound 6 |
|---|---:|---:|
| Target catalog/table import (cold) | 129,308 | 129,308 |
| Root pruning | 9,632 | 9,849 |
| Scalar preparation | 5,686 | 5,684 |
| Coordinate conflicts | 3,352 | 2,848 |
| Group bounds / arithmetic | 956 | 862 |
| Actual table-count equation / permutation | 1,044 | 914 |
| Quantified closure | 42 | 42 |

Bound 5 changes **1,901,414 → 1,899,708 generated calls**, **632,966 → 625,370
exported steps**, **6,432,061 → 6,352,400 bytes**. This is only a modest total
saving: cold structural preparation is still about 1.715M calls, and the old
table import is retained. Bound 6 exports **624,830 steps / 6,346,740 bytes**,
with **1,898,859 generated calls**. These include library preparation, not an
amortized per-bound lower bound.

The continuation after destroying the first evaluator reduces the next table
import to **3,138 calls**, and scalar preparation to **70 calls**, by retrieving
actual shared facts. Its total continuation is **53,978 generated calls**,
including **28,700 old evaluator preparation** and **24,321 evaluation**. Root
pruning then takes 12,498 calls because its local readback cache is cold. The
final export includes prerequisite catalog/library proofs (624,830 steps), not
just continuation work.

Integration exposed temporary gate-expression registrations leaking from
`DirectGround` preparation into unrelated Boolean templates. Their scope now
ends after preparation. The old bound-5 backend retains exactly its previous
generated/exported counts and passes both checkers. The 79-node guarded range
regression also passes. Fixed cube schemas are now named lemma getters, avoiding
rebuilding their applications for each compiler.

Reproduction (three small checks, bounded resources, artifacts removed):

```
make -j2 check-four-color-scalar-bound
python3 prover/four-color/experiment/semantic-archive-probe.py \
  build/four-color/degree10-archive/presentation.gz --bound 5 --scalar
```

Regression inputs in `tests/fixtures/four-color/` are the unchanged two archived
witnesses (25KB together); they need no large archive. Reports in
`build/four-color`: `scalar-bound-check.json`, `scalar-bridge-bound{5,6}.json`,
`scalar-bridge-reuse.json`, `scalar-bridge-baseline.json`, and
`scalar-bridge-legacy-regression.json`.

## Guarded consumer: implemented, still too expensive

`experiment/guarded-scalar.{h,cpp}` now closes original archived bound 4,
including its five configuration matches. It keeps one count expression through
all branches, in the native shape `G = G && upper(S,n)`. Ten additional fixed
mathematical equations supply guarded sum/weakening, geometry, covers and choice
closure. Pure Boolean interfaces are proved through named getters. No input,
group, branch, numeral or concrete match is admitted. The experimental prefix
has 122 fixed assumptions including the existing interfaces (old backend: 90).
Four of these are direct totalized interval lookup equations for aligned boxes,
intersections, coordinate masks, and an unrestricted right operand. These are
input-independent mathematical interfaces, still admitted in the experiment;
the ordinary definitions and axioms are unchanged.

The compiler:

- Prunes the root once, using the existing checked count equivalence. It never
  constructs a residual table inside a branch.
- Partitions remaining targets into mutually incompatible groups, checking
  every proposed pair witness. Each group contributes at most one. Multiplicity
  is preserved by an actual monoid equality to the original table count.
- Constructs a guarded bound only when it closes a branch. A needed subtree
  bound is proved at the earliest ancestor where it holds, then transported
  through actual guard-refinement theorems. This is not an unchecked cache hit.
- Returns zero witnesses directly in the count consumer's native shape, without
  an intermediate Boolean contradiction followed by count conversion.
- Merges the two covered branches by Boolean distributivity, and closes the
  quantified conclusion once. The old search DAG supplies choices, not axioms.
- When there are `k+1` exclusive groups and the required bound is `k`, prepares
  `upper(group,0) = upper(group,0) && upper(total,k)` once for each needed group.
  Its proof uses the other groups' global bounds and actual count arithmetic.
  Each closed branch proves just one group empty and applies that implication.
  Witness selection prefers listed exclusions and coordinate separation over
  intersection-containment checks; these host ranks are proposals, not evidence.
- Transports native absorption facts through a prepared raw associativity
  application, without converting them to equations and back. Count additions
  separately measure their specialized recipe preparation and applications.

Coordinate splits, shared child DAGs under different guards, empty residuals,
and explicit failure when a nonnegative upper-only proof cannot close are
handled. Negative allowances still need the signed backend; this is not full
catalog coverage. `MM4CT_GUARDED_SCALAR=1` remains opt-in. Root-only `--scalar`
is still cheaper where its single cover suffices.

Matched bound-4 measurements (cold, including preparation and source checks):

| Witnesses / backend | Generated | Exported | Certificate bytes |
|---|---:|---:|---:|
| Original / old semantic | 2,348,550 | 1,606,076 | 18,118,199 |
| Original / guarded scalar | 2,337,698 | 1,581,057 | 17,964,607 |
| Sparse / old semantic | 2,334,793 | 1,591,856 | 17,996,317 |
| Sparse / guarded scalar | 2,327,667 | 1,570,462 | 17,941,093 |

The sparse input changes only the quiz witness boxes using `compact_match`;
the charge problem, original search DAG and source configurations stay the same.
Both checkers verify the regenerated matches. The old archive otherwise retains
degrees never read by its quizzes: setting the runtime environment flag alone
does not rewrite those old witnesses.

These are modest step savings, **not** achievement of the efficiency goal.
Generated calls, exported steps and bytes now all improve on these two matched
inputs. Keep the compiler opt-in until broader coverage/cost is established.
The first naive guarded version
was worse still: 2,392,944 generated / 1,620,625 exported / 18,441,681 bytes.

For the sparse case, separately attributable generated phases are: target-table
import 128,940; root pruning 8,367; scalar preparation 8,912; group witnesses
8,857; table/sum equation 2,024; closed-leaf counts 19,622; splits 4,430; merges
644; quantified closure 49. Configuration/map import costs 384,927. Its cold
source cost is not paid afresh for every bound.

The 19,622 leaf-count calls decompose without double counting:

| Work | Calls |
|---|---:|
| 53 needed zero witnesses, including their native adapters | 13,571 |
| Transport already-proved bounds to stronger guards | 1,770 |
| Prepare four reusable group-deficit implications | 3,008 |
| Add the remaining contributions inside zero groups | 896 |
| Apply the group-deficit implications on 29 closed branches | 377 |

The zero witnesses include 2,154 adapter calls, 1,880 coordinate-separation
calls, 720 indexed exclusions, and **8,817 calls for five intersection
containments**. That last cost remains unjustified overhead to redesign.
Specialized sum recipes total 1,019 preparation calls and 506 application calls
for 56 uses; these are already included in the table above. The earlier generic
sum path used 6,258 calls on the original 170 applications. Do not compare the
new 56 uses as if they were the same workload.

For the same root, the isolated group-deficit change reduces leaf work
25,766 -> 19,622 and exported steps 1,574,308 -> 1,570,462. On a second archived
root (bound 0), it reduces leaf work 33,788 -> 26,553; complete cold certificates
change 2,382,044 -> 2,374,818 generated, 1,619,389 -> 1,615,046 exported, and
18,847,222 -> 18,784,439 bytes. These comparisons use the same new interval and
native transport interfaces, changing only the counting strategy. Set
`MM4CT_FULL_GROUP_SUMS=1` to reproduce the full-count-tree comparison.

Checked fixed geometry readbacks now survive evaluator destruction in the
existing bounded source store. Same-input continuation falls from 91,994 to
72,801 calls with the current compiler. It still
includes the old evaluator preparation. This is a cache-lifetime diagnostic,
not a distinct-bound or whole-degree estimate. The exported proof still includes
the prerequisite work. Root-only bound 5 and both older scalar-bound fixtures
also pass. The cold sparse run reports 808,655 theorem slots and about 2.06s
generation; the reused run reports 808,967 slots and 0.15s. Timings are descriptive
on this loaded machine, not the optimization criterion. Each subprocess is
limited to 1GiB; per-run peak RSS was not separately measured.

Reproduction, without the large archive:

```
make -j2 check-four-color-guarded-scalar
make -j2 check-four-color-scalar-bound check-four-color-scalar-count
```

The new test checks dense and sparse bound 4, root-only bound 5, empty tables,
evaluator reuse, a coordinate-cover wrapper with a shared child DAG, interval
readback edge cases, and rejection of an invalid zero allowance. The interval
diagnostic is not part of the measured production cost. Each process is bounded
to 20s / 1GiB / 32MiB per artifact;
all proof/dump files are deleted. Reports: `guarded-scalar-check.json`,
`guarded-scalar-bound4-{control,compact-control}.json`, and
`scalar-bound-regression.json`. The two counting-strategy comparisons are
`guarded-scalar-{unrestricted-range,weighted-deficit}.json` and
`guarded-scalar-bound0-{full-sums,deficit}.json`. Workspace remains 2.6GB.

One rejected native-transport variant specialized a separate absorption theorem
per closed consequent. It reduced generation but increased exported steps
1,575,097 -> 1,575,309; it was removed. The kept implementation uses the same
raw associativity schema for all consequents and needs no such extra theorems.
Reports `guarded-scalar-direct-{ranges,ancestry}.json` retain that comparison.

## Remaining consumer obligations

The 10% target is unestablished, with no necessary lower bound demonstrated.
Do not run the degree or catalog yet. The next redesign must reduce repeated
guard-dependent geometry/count work, rather than adding more caches to it.
Consider proving target predicates' finite Boolean/interval interfaces once,
then consuming those facts directly during branches; the current loop still
checks geometric conditions on intersected boxes. Inspect the new zero-coordinate,
zero-intersection, zero-adapter, default, sum and weakening counters first.
They partition the corresponding leaf-count costs; do not add them again to
`guard-scalar-tally`. Root pruning also remains unnecessarily expensive.
Keep original endpoint validation, sparse-witness verification and source sharing
explicit in further comparisons.

The next proposed consumer contract is a sparse predicate interface, not another
interpreter for intersected boxes:

1. Compile the needed coordinate consequences of a fixed `partFit(B,obs)` once,
   as native absorptions `P_B = P_B && literal`. Preserve the exact observation
   and the totalization of list access. Charge this import explicitly.
2. Keep native facts that a branch guard implies its positive patterns and
   excludes its forbidden patterns. Reuse those facts through branch refinement;
   do not read an ever-growing exclusion list for each leaf.
3. For `state ∩ target ⊆ forbidden`, choose the already available coordinate
   consequences that imply the forbidden pattern. Compose them under
   `guard && P_target`, contradict the forbidden-pattern fact, and consume that
   contradiction in the count-zero interface. Every selected consequence needs
   a kernel proof; host interval inspection only chooses it.

This interface was subsequently implemented and **removed**; see the measured
coordinate-implication trial below. Its import cost may erase the savings
if it expands every universal coordinate or every unused pattern. Start with
the five measured intersection witnesses, import only their sparse constraints,
and compare full generated/exported costs, including new fixed preparation.
The proposed advantage is sharing literal implications instead of reconstructing
interval intersections, not assuming any unchecked identification of predicates.

## Rejected or diagnostic alternatives

### Coordinate implications, root sharing, and geometric blocks

The coordinate implication experiment compiled each excluded pattern directly
under `guard && fit(target)` rather than intersecting whole boxes. Fusing the
coordinate checks and Boolean assembly was still worse on distinct roots 0/4:
398,431 continuation calls / 1,539,981 exported / 20,581,890 bytes, against
397,881 / 1,539,624 / 20,540,726 for the whole-box path. It was removed, including
its extra definition and schemas. Reports: `coordinate-root-shared-0-4.json`
and `root-facts-shared-0-4.json`. Do not repeat this experiment as an untried idea.

Root facts can instead be transported along the shared root-refinement theorem,
not independently through every branch edge. `MM4CT_ROOT_FACTS=1` retains this
change: bound 4 saves 641 generated / 452 exported calls and 9,023 bytes.
The nine-case suite and corrupt-input checks pass (`root-facts-check.json`).

The host-only `bound-reuse-census.py` streams the saved degree-10 archive under
20 CPU seconds / 1 GiB / 80 MiB input limits. It finds 2,293 bounds, 46,557 search
nodes, 5,506 match uses, **64 source graphs, 78 quizzes, 43 target models**.
There are 5,177 exact matches and 2,280 distinct charge problems even after a
simultaneous rotation of sites, root box and exclusions. These are syntax census
counts, not proof or cost bounds. Whole-bound reuse has little potential here;
model geometry and source facts are the important reuse boundaries.

`semantic-archive-probe.py` now preserves source attribution, supports a prime
from another hubcap (`--prime-cap`), and can require several conclusions together
(`--also-bound`). A primed result is not itself required by the final challenge;
use `--also-bound` when measuring the certificate for both results.

New opt-in algorithms:

* `MM4CT_SEPARATION_TREES=1`: propose coordinate cuts separating entire groups
  of target boxes. Kernel-checked leaf band implications are combined through
  disjunction; a fixed range-separation interface proves subgroup conflicts.
  Small blocks (at most three members), or groups with no usable cut, retain
  direct pairwise witnesses. This avoids constructing two band implications
  to replace an already cheap pair witness. Two fixed mathematical schemas and
  two ordinary Boolean lemmas suffice. No group/coordinate instance is admitted.
  The joint challenge for original roots 0 and 4 improves 2,584,634 -> 2,584,010
  generated, 1,816,888 -> 1,815,302 exported, 24,209,525 -> 24,207,518 bytes
  (`separation-batch-{control,trees}.json`). This is modest, not the full redesign.
* `MM4CT_BLOCK_PRUNING=1`: `localTableWithin(table,(index,range))` is an ordinary
  definition asserting the same coordinate band for every table entry. Three
  fixed constructor equations check it, and one fixed semantic theorem drops
  a whole table subtree when the root interval excludes that band. No count or
  list conversion is needed for each discarded target. Padded reads, empty
  tables/boxes, empty/unbounded intervals, duplicates and unequal widths are
  included in `table-band-regression`.
* `MM4CT_MODEL_GEOMETRY=1`: retain actual coordinate/band facts only for explicitly
  registered original model boxes and table subtrees. Branch intersections and
  residual tables are not registered. The model input set and readback store
  are bounded at 16,384 entries. This is proof reuse, not an identity assumption.
* `MM4CT_REFLEXIVE_BOXES=1`: when both `localBoxSame` arguments are the same kernel
  node, apply its fixed reflexivity theorem instead of scanning every coordinate.
  Nonidentical operands still take the ordinary checked path.

Distinct hubcaps 0->1, bound 0 (both with site 0), isolate model reuse from graph
import: no new source graph is checked in the continuation. Block pruning changes
50,217 -> 47,635 generated, 857,675 -> 854,858 exported, 9,119,423 -> 9,095,921 bytes.
Model readback reuse reduces generation further to 46,604, with the same exported
proof. In this case 49 separate target eliminations become one block certificate;
its first band preparation still costs 8,201 calls. Reports:
`model-reuse-baseline.json`, `block-pruning-{shared,model-shared}.json`.

On the next distinct hubcap (1->2, bound 0), block pruning costs 1,182 calls and
whole root pruning 4,553. Box reflexivity then reduces root assembly to **63 calls**
and the full continuation 39,500 -> 36,539 generated, 618,669 -> 615,955 exported,
6,284,001 -> 6,255,333 bytes (`block-{pruning,reflexive}-second-model.json`).
These continuation totals include a new evaluator's approximately 30k fixed
recipe preparation, which must NOT be multiplied by every bound in one evaluator.

Final combined options on the joint 0/4 challenge (`block-final-batch.json`):
**2,581,511 generated / 1,812,081 exported / 24,169,977 bytes / 1,039,433 slots**,
2.70 seconds on this machine. The control is 2,584,634 / 1,816,888 / 24,209,525.
Both checkers pass; no proof files retained. The nine-fixture suite
`block-final-check.json` also passes, including all band/reflexivity diagnostics
and corrupted-quiz / wrong-bound rejection. Total workspace remains 2.6 GB.
With the new options disabled, `block-final-control.json` is byte-identical to
`root-facts-bound4.json` (SHA256
`562dcb3c2d8a2b5e1dfec3647bc748bbeb5648e56d782e212fdb32b595a1f8b7`).

The all-catalog 10% target remains open. None of these measurements supplies a
necessary lower bound. Next: measure shared model/band preparation separately
from repeated count applications and eliminate remaining per-bound scans.

The next substantial consumer redesign should separate a **model count program**
from its applications to roots:

1. Partition the original, unpruned target table, independently of the root and
   requested bound. Keep multiplicities. Its 43-model reuse scope is evidenced
   by the census; grouping a different residual table at every root defeats it.
2. Prepare exact group sum equations `sum(group,obs) = roundBool(any(group,obs))`
   with free observation, plus coordinate-band support for group subtrees.
   Store actual kernel theorems and constructor layout, not truth flags. Include
   their once-per-model preparation and lifetime costs in measurements.
3. Apply those summaries to the root observation. A root/branch band excludes a
   whole group subtree; its zero-count fact should not recheck all member boxes.
   Compose the remaining counts with native guarded sum/partition recipes.
4. Compare joint challenges with several distinct roots of the SAME model,
   including both preparation and applications. The earlier free-observation
   trial failed because it still rebuilt root-specific groups; merely reviving
   that trial or adding a generic result cache is not this redesign.

This model program was subsequently implemented and rejected in the bounded
comparison below. Its expected savings were not obtained. Do not restore the
full-model compiler merely because it has a large theoretical sharing scope.
The existing band and separation interfaces remain checked groundwork.

## Free-observation count proofs

`MM4CT_PARAMETRIC_COUNTS=1` keeps observation `Y` free throughout a root proof.
Only final closure instantiates the counterexample witness. Count-expression
nodes therefore remain identical across roots with the same subexpressions;
there is no per-root expansion of a previously shared group theorem.

The consumer still prunes irrelevant root targets. It stores actual native
kernel theorems for table sums, group bounds, group-deficit implications and
observation-only substitution. Lookup validates all four theorem fields.
The per-evaluator store is capped at 16,384 entries; the existing bounded source
store can retain these facts across evaluators. Group partitions/cuts are host
plans only: their coordinate witnesses are proved lazily when a needed bound
is not already available. A host partition is never proof evidence. All missing
facts still require the existing geometry and count laws. No additional fixed
mathematical schemas are introduced by this retained implementation.

For native sum recipes, predicates depending only on `Y` have a checked
`P = P(Y,Y)` law. Its application supplies `P = P(G,Y)` in one substitution,
sharing the `Y` projection for a guard. Preparation is reported separately as
`parametric-count-invariance-preparation`; the three native sum-composition
calls remain unchanged. The count application counter excludes this newly
explicit preparation. Tally still includes lazy group preparation, so the
regression compares tally minus `parametric-group-geometry` with the former
eager-preparation tally. The overall exported-step ceiling remains unchanged.
The geometry counter excludes nested geometry events to avoid double counting.

All six distinct archived roots `(cap,bound) = (0,0), ... , (5,0)` are required
by a **single joint challenge**, not just used to prime a final proof:

| Metric | Root-pruned control | Free observation + lazy geometry |
|---|---:|---:|
| Generated calls | 2,355,566 | 2,352,823 |
| Exported steps | 1,595,439 | 1,594,269 |
| Certificate bytes | 18,694,584 | 18,684,292 |
| Used slots | 828,259 | 827,627 |
| Generation seconds (loaded machine) | 2.22 | 2.20 |

Reports: `model-band-six-control.json`, `parametric-lazy-six.json`. Both checkers
accept every requested conclusion. These small total savings do not meet the
goal. Nine ordinary fixtures and two rejection cases pass in
`parametric-final-check.json`; cold compact bound 4 changes
1,536,759 -> 1,536,973 exported steps, while generation after destroying/reusing
its evaluator changes 57,166 -> 50,949 calls. Same-input reuse must not be
extrapolated to distinct roots. The option stays experimental rather than
becoming the default on the basis of this small comparison.

### Rejected full-model compiler

Partitioning the original unpruned target table once created irrelevant group
work in each root. A uniform generic table theorem cost 22,808 calls and group
bounds cost 41,688 on the six-root batch. Band-zero summaries reused across
roots, but did not compensate: 2,425,057 generated / 1,648,548 exported /
19,385,187 bytes (`model-band-six.json`). Retaining pruning but separately
compiling/instantiating generic groups also regressed: 2,358,485 / 1,598,551 /
18,753,634 (`model-residual-six.json`). Both prototypes were removed, including
their two fixed band-zero schemas and temporary API. Keeping observation free
inside the original consumer avoids those expansions.

The eleven-case mixed probe exceeded the unchanged 32 MiB artifact limit; it
was not a successful check, and no certificate was retained. All probes retain
the 20-second process timeout, 1-GiB memory limit and 6M-call generation budget.
The archived plan census reports 34,060 bounds / 541,270 search nodes, including
23,636 source-bearing bounds. This is input information, not measured proof cost
or a claim of coverage by the source-free scalar compiler. The remaining full
budget must account for source/catalog sharing and signed bounds explicitly.

### Root source credit and the next direct consumer

`MM4CT_ROOT_CREDIT=1` proves a lower bound `m` on source contributions at the
root, then proves the target upper bound `positive + m - negative`. The final
consumer is the existing `semantic-charge-arithmetic` theorem. It admits no
new schema and never treats the host's containment checks as evidence. Inputs
requiring more source credit below a branch remain unsupported by this path.

Degree-7 cap 0 / bound 1 has allowance -2 and two forced source contributions.
Both independent checkers accept it. It also exposed an empty-constructor case:
a concatenation of empty tables is not necessarily the `False` node. The empty
consumer now checks actual length/count equivalence rather than requiring that
host node identity. The 887-byte fixture is
`tests/fixtures/four-color/scalar-degree7-bound1.txt`. The suite with both new
options passes ten positive fixtures and three rejection cases, including an
increased negative allowance (`root-credit-final-check.json`).

Cold totals: 1,899,878 generated / 631,052 exported / 6,411,990 bytes / 419,917
slots / 1.39 seconds. Source and target table import cost 108,110 and 25,560;
root filtering costs 12,285. Source credit costs 5,961, of which 5,598 are the
two positive subset proofs and 90 are their lower-count closures. Final signed
arithmetic costs 49. `MM4CT_PROFILE_SOURCE_CREDIT=1` exposes the subset/closure
split without changing total steps or certificate bytes. Reports:
`root-credit-negative.json`, `root-credit-containment.json`, `root-credit-routes.json`.

The proposed sources each have only 14 non-universal coordinate ranges, mostly
the shared `(5,0)` baseline (`signed-degree7-first.json`). The 5,598 calls are not
a necessary mathematical cost; the compiled interface below removes repeated
source traversal. Neither trial establishes the full-budget target.

### Compiled source containment

`MM4CT_SPARSE_SUBSETS=1` prepares a native theorem
`C(X) = localSubset(X, alignedSource)`, where C is the conjunction of the
source's non-universal `localRangeWithin(X,(index,range))` conditions. The
source's alignment is materialized once with the existing checked slice law.
Compilation traverses its actual constructors, using the existing offset
equations. A universal run has a derived, reusable template by length, with
both the queried source/index and the remaining constraint tail free.

At a new root, prove only the coordinate premises and instantiate the cached
native theorem. The `(5,0)` baseline is **not assumed**: it remains among the
coordinate premises and benefits from the ordinary exact application cache.
Only `(0,0)` universal ranges disappear through checked equations. The original
aligned source node and width/padding semantics are preserved. The ordinary
lower-count consumer still checks the source/root lengths.

No fixed schema was added. The experiment initially compiled indexed reads:
70 source reads cost 6,248 calls, and two full templates cost 8,909. That design
was removed, together with its three additional schemas. The retained compiler
also prepares native application forms once rather than converting an equation
back to an application at every cell. Temporary applications use scratch scopes;
the existing bounded model-fact store retains the reusable templates.

The six-root fixture contains archived degree-7 cases `(0,1), (3,1), (4,1),
(5,1), (6,1), (7,1)`, with six distinct root parts. All six conclusions enter
the final challenge; none is merely unused priming. Complete cold comparison:

| Metric | Control | Compiled sources |
|---|---:|---:|
| Generated calls | 1,920,955 | 1,919,566 |
| Exported steps | 651,702 | 649,039 |
| Certificate bytes | 6,626,810 | 6,599,837 |
| Theorem slots | 440,267 | 435,955 |
| Process peak RSS (KiB) | 230,212 | 224,104 |
| Generation seconds (loaded machine) | 1.420 | 1.415 |

The challenge dump hashes match. Source containment itself drops from 15,423
to 14,016 generated calls, including cold compilation. Four templates cost
8,784 (6,734 materialization); fourteen queries use 4,082 coordinate-premise
calls and 1,150 application calls, with ten template reuses. These components
partition containment; the materialization figure is inside compilation.
Cold compilation on only one root is more expensive, so this remains opt-in.
This is useful sharing, not a claim of a profound total reduction.

`make check-four-color-source-containment` runs control, candidate, and a
destroy/recreate-evaluator reuse test, all through both checkers, with 20-second,
1-GiB, 32-MiB and 6M-call bounds. It uses a 5.2-KB fixture, not an archive.
`sparse-subset-regression.json` includes whole-process peak RSS (including
preparation/export/any priming); it must not be subtracted as continuation RSS.
The broader ten-positive/three-rejection suite also passes with the option:
`sparse-subset-final-check.json`. All temporary certificates/dumps are deleted.

The distinct-root test caught a symbolic/ground API mistake during development:
`ground_check_make_pair(X,0)` registers a nonclosed term as ground data. Symbolic
template construction now uses `term(Pair,X,0)`, and the API contract documents
this distinction. No weakening of the ground constancy check was needed.

The signed-count consumer below now preserves one complete count expression
through branches, including sources that only become forced below a split.

The host probes are bounded and explicitly untrusted proposals:

- `count-decision-probe.py`: cofactor count search; optional group leaves.
  Grouping reduces search obligations but still leaves many cube cofactors.
- `count-cover-probe.py`: SAT selects a pairwise-exclusion cover. The supplied
  incompatibility witnesses permit the requested cover for only two of the
  first nine roots. Adding unit closure (`--closure`) removes 20 more graph
  edges in each 53-pattern case but still closes only those two roots. This
  does not rule out stronger incompatibility proofs or general count proofs.
- `count-add-probe.py`: full numeric decision diagrams create 1,088–12,713
  operation instances on these small roots. Do not implement this expansion
  assuming it is cheap.
- `count-clique-probe.py`: target-clique search with unit closure. It needs up
  to 1,241 distinct pair witnesses here, despite small target counts. It does
  not establish necessity of that many witnesses.

A source-conflict cache was also implemented in the old interval evaluator and
then **removed**: on the unchanged 23-node bound it increased exported steps
632,966 -> 633,935. Report `source-conflicts-degree10-bound5.json` records that
rejected experiment. It is not an available runtime option.

## Signed counts and direct use of search hints

`MM4CT_SIGNED_COUNTS=1`, with predicate guards, enables a mixed count of
target-fit indicators and complemented source-fit indicators. If `t` targets
and `s` sources fit, among `m` selected sources, the same expression throughout
the proof is `t + (m-s)`. Its bound is `m + positive - negative`. Final closure
checks that arithmetic equality; the host computation is not evidence. The
observation remains free until the final counterexample-witness instantiation.
Each positive source-fit fact zeroes its complemented indicator through a native
guarded upper-bound lemma. This does not re-encode different source/target
inequalities at every leaf.

Source selection precedes count construction. A host scan proposes occurrences
which can supply credit at the root or one of the archived branches. Five fixed
constructor interfaces prove the selected table's pointwise count is at most
the original table's count. Entire unchanged or irrelevant subtrees need just
identity or zero; multiplicities are preserved. This selection is sound even if
the host proposal is incomplete (the subsequent bound may then fail). It never
certifies a property from the archive's purported search correctness.

The new ordinary definitions are `localPatternMissCount`,
`localPatternCountBelow`, `localMixedPatternCount`, `localMixedCountUpper`, and
`localMixedPatternWitness`. The isolated experiment adds **15 fixed generic
schemas**, bringing this option's inventory to 164 admitted / 190 proved.
These are temporary mathematical interfaces, not instance admissions; their
eventual mathematical proofs remain outstanding. Ordinary axioms are unchanged.

### Do not prove redundant search transitions

An archived split on a target already excluded by the current state does not
need a new proof state. Follow the negative child's hints under the **identical
state and guard**. Similarly, a contained target permits trying the positive
child's hints without changing the state. These are proof-search choices:
the eventual tally still must prove the original bound from its actual premises.
No host classification is imported as a theorem. Cycles remain rejected.
This removes the branch, both transports, and its merge entirely. The control
option `MM4CT_REPLAY_REDUNDANT_SPLITS=1` restores explicit branches, including
for tests of the impossible-guard conversion.

### Matched checks

Degree-7 cap 0 / bound 4 is a real source-dependent branching case: the
root-credit-only scalar path rejects it. The mixed path passes both checkers.
All comparisons below include cold preparation and the original semantic goal:

| Implementation | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Mixed, all 80 sources and all splits | 3,015,265 | 2,229,599 | 30,706,514 |
| Mixed, 3 selected sources, all splits | 2,995,365 | 2,217,467 | 30,539,282 |
| Mixed, selected sources, direct hints | 2,951,455 | 2,180,406 | 30,028,458 |
| Existing semantic upper/lower consumer | 2,946,934 | 2,185,243 | 30,091,947 |

The last comparison is important: the mixed representation alone is **not**
a profound total saving. It has 4,521 extra generated calls and 4,837 fewer
exported steps than the existing semantic consumer on this input. Relative to
the initial mixed implementation, branch tally falls from 74,541 to 19,071;
merges fall from 38 (912 calls) to 13 (312 calls). Source selection 80→3 costs
153 calls. Only two additional source-fit proofs occur below splits, versus
fifteen with redundant branches. A minimal-positive-support experiment saved
288 calls inside tally but increased total work; it was removed.

The direct-hint run spends 1,714,596 on fixed schema preparation and 32,698 on
Boolean preparation. Evaluation is 1,178,764, including 965,276 for source-map
validation (871,899 structural, 63,850 quiz, 5,140 source consumer, with other
map work). Source/target table construction totals 136,456 and root pruning
36,148. These costs include shared work and must not be multiplied by all roots.
Reports: `signed-count-{selection-control,selected,direct-hints,semantic-control}.json`.

Two **distinct roots in the final challenge**, cap 0/bound 4 and cap 6/bound 4,
pass both checkers together: 3,105,510 generated, 2,329,751 exported,
32,167,571 bytes, 1,567,733 slots, 3.95 seconds on the loaded machine. This
includes 17 source graphs checked once and both source-dependent proofs; it is
not a prime-only measurement. Report: `signed-count-two-roots.json`.

`make check-four-color-signed-counts` uses an 89-KB checked-in cap-6 fixture.
All-sources/all-splits → selected/direct: 2,375,021 → 2,346,838 generated,
1,615,692 → 1,595,430 exported, 18,224,410 → 17,973,964 bytes,
847,113 → 838,082 slots, 323,044 → 320,764 KiB whole-process RSS. Dump hashes
match. Fresh construction, recreation of the evaluator, an empty-target signed
case, and rejection of an excessive negative charge are covered. Continuation
alone generates 64,313 calls, but total generation including priming is
2,411,157; its certificate still includes the required preparation.

The unsigned ten-positive/three-rejection suite and distinct-source-root suite
also pass after this change. Reports: `signed-count-{regression,unsigned-regression,
source-regression}.json`. The old impossible-state test explicitly requests the
redundant branch so optimization does not silently remove its coverage.
All positive certificates passed both checkers and were deleted afterwards.
No degree/catalog proof replay was run; each subprocess stayed within the
20s / 1GiB / 32MiB / 6M-call limits. Workspace remains 2.6GB.

Full-scope <=10% cost remains **unestablished**, and these costs do not establish
an unavoidable obstruction. Next account for source/table preparation across
distinct roots and address repeated root witness work, not the now-small merge
operations. The bounded branch census is only a witness-selection aid; it is
not a proof, coverage claim, or full-catalog cost estimate.

## Distinct-root audit and rejected specialization trials

The next audit used cap 0/bound 4 to prime a **different** cap 6/bound 4.
The baseline continuation took 291,260 calls: 212,791 map preparation (including
two new source graphs), 27,254 root pruning, and 12,581 tally. Source and target
tables mostly reused their checked readbacks. Report:
`distinct-signed-root-costs.json`. This is a continuation diagnostic, not a
joint certificate for both conclusions.

Three attempted specializations were removed, including their unused
definitions and extra schemas:

* Spatially reordered target tables: on the joint two-root challenge,
  3,105,510 → 3,130,534 generated, 2,329,751 → 2,350,317 exported,
  32,167,571 → 32,443,495 bytes. The permutation preparation cost 31,873
  calls. One continuation saved 6,771 calls, but neither checked total saved.
* Compiled target/coordinate separation: 3,115,299 generated / 2,333,121
  exported / 32,212,059 bytes for the same joint challenge. Runtime
  instantiation cost about 42 calls, while 163 preparations cost 17,828.
* Leaving exclusions free in each root-box separation theorem reduced its
  native application to about eight calls, but preparation still outweighed
  sharing: the single cap-6 fixture grew 2,346,838 → 2,349,894 generated.
  A three-bound same-cap probe had no recipe reuse. Not retained.

These are failed designs, not cost lower bounds. Both checkers accepted the
positive probes; no generated assumption was used.

### Padded separation interface

The retained simplification changes the fixed experimental
`semantic-upper-disjoint` interface to require only disjoint **padded** interval
readbacks. Missing coordinates are universal intervals, so two redundant
in-range hypotheses are unnecessary. An empty interval on the other side
still correctly proves disjointness. The ordinary axioms are unchanged; this
is a revised input-independent mathematical interface whose proof remains
deferred. `MM4CT_BOUNDED_DISJOINT=1` selects the preceding interface for control.

Cap 6/bound 4, all cold preparation included:
2,346,838 → **2,345,652 generated**, 1,595,430 → **1,594,303 exported**,
17,973,964 → **17,943,030 bytes**. Fresh evaluator continuation on that same
input falls 64,313 → **54,095 calls**; it is not a distinct-root estimate.
The signed and unsigned regressions pass both checkers, including malformed
witness rejection and new empty/padded coordinate checks. Reports:
`padded-disjoint-{signed,unsigned}-regression.json`. The probe now retains
the top native routing costs as well as the selected witness routes.

The joint cap-0/6 bound-4 challenge passes both checkers with 3,103,638 generated,
2,327,938 exported, 32,140,192 bytes, 1,565,894 slots, 534,584 KiB process peak
RSS and 3.95s generation. Report: `padded-disjoint-two-roots.json`.
All measurements used bounded probes; the workspace remains 2.6GB and no
degree/catalog replay or retained large certificate was created.

### Next redesign: shared Boolean coordinate representation

Root pruning still reconstructs geometric witnesses for many target entries.
The next experiment should eliminate this representation overhead rather than
specialize the same expensive application. Exact consumer contracts:

1. Compile a requested model box `B` once to a balanced Boolean cube `C_B`,
   proving the kernel equation `C_B = partFit(B,Y)`, with **Y free**. Its
   coordinate/threshold tests must be common kernel nodes. Do not compile
   every model eagerly or build a full numeric decision diagram.
2. Prove root `G = G && C_root` once. Retrieve only the needed literal
   projections through the existing `CubeFacts` shared subtree machinery.
   Interval-threshold incompatibilities are reusable actual native facts
   `false = and(testA,testB)`, with the necessary numeric evidence.
3. Use those facts directly for target exclusion, positive-source credit and
   branch guards. Extend CubeFacts to combine arbitrary proved leaf conflicts,
   rather than requiring syntactically complementary leaves. Do not convert
   every result back to a closed `localCountUpper` proposition.
4. Build the model count view once as the sum of these very same cube indicators.
   Retain the actual equation to `localPatternCount(table,Y)`. Multiplicity
   belongs to the count and must survive Boolean cube deduplication. Supply
   zero subtree facts directly to native sum recipes; close the observational
   quantifier only at the unchanged final charge consumer.

This differs from the rejected per-excluded-pattern compiler: the representation
must be shared by **both** root assumptions and count summands, with no per-use
`fit`/cube translation or whole-box intersection. Existing abstract CubeFacts
and ScalarCounts tests are groundwork, not an implemented model bridge.
First measure bridge preparation and one complete pruning/count consumer;
then use a bounded joint challenge with distinct roots of the same model.
Do not claim an improvement from cheaper detached conflict applications alone.
The full 10% goal and coverage remain open.

### Boolean-coordinate redesign: checked and rejected (2026-11-24)

The preceding proposed experiment is now tested. Root assumptions and count
summands used the same native `partFit(box,Y)` nodes, with Y left free. The
full target table replaced the per-root residual table. No instance was
admitted. Three designs passed both checkers on the same complete cap-6/b0
consumer, including final charge/map closure:

| Design | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Existing geometric residual | 1,944,664 | 854,056 | 8,684,421 |
| Full proved Boolean box views | 2,123,098 | 986,681 | 10,083,291 |
| Lazy coordinate projections / leaf conflicts | 1,960,699 | 866,920 | 8,815,645 |
| Lazy range-to-count-zero consequences | 1,956,014 | 862,468 | 8,771,407 |

The full views spent 159,004 calls scanning 62 boxes. The last design removed
that scan: two root projections cost 40, seven reusable range consequences
313, and 61 target consequences 1,525. But it still needed the complete
table-count view, individual zero consequences, and their scalar assembly;
tally cost 16,492, versus 1,737 after the old 8,496-call root filtering.
The regression is real at the unchanged final consumer, not an artifact of
counting preparation separately. All three implementations and their extra
experimental schemas were removed. Reports: `boolean-model-{control,first,lazy,direct}.json`.

A separate host-only dependency diagnostic follows archive split hints with
signed counting and records the matched configurations used to discard targets.
It needed all supplied matches on cap 6/b0 (1), cap 6/b4 (8), and cap 0/b4 (26).
This is neither a checked proof nor a minimum-support theorem. It disproves
the particular proposed easy saving on these examples, not other possible
proof searches. Report: `match-support-diagnostic.json`.

### Reusable rotation readers (opt-in)

`MM4CT_ALIGNMENT_READERS=1` specializes the existing alignment read equation
once for `(hub,site,index)`, leaving the source box free. Its actual theorem is
`read(X,j') = read(align(X,env),j)` (or the proper padded output). Numeric
index selection is proved from the existing equations, never trusted from the
host proposal. Each later application uses the underlying source readback and
three kernel substitutions; constants and projections use the existing cache.
The template cache is bounded, and a full cache keeps a local checked template
instead of becoming a correctness failure. No new mathematical schema is added.

Same binary, joint cap-0/b4 and cap-6/b4, all preparation included:

| Metric | Control | Readers |
|---|---:|---:|
| Generated calls | 3,103,638 | 3,103,309 |
| Exported steps | 2,327,938 | 2,325,644 |
| Bytes | 32,140,192 | 32,106,574 |
| Slots | 1,565,894 | 1,562,372 |
| Process peak RSS, KiB | 534,012 | 533,732 |
| Generation seconds | 4.144 | 3.956 |

The 30 templates cost 4,438 calls. Their 316 applications cost 1,699;
the underlying source lookups cost a further 12,460. These last two fields
are separate, not nested costs. The new shared reader is a small, reusable
interface improvement; it does not establish the 10% goal. Cold single-bound
generation can still increase: cap-6/b4 adds 439 generated calls, while
removing 949 exported steps. It stays opt-in.

Both checkers accept the joint proof and all positive signed/unsigned
regressions. The latter include padded/empty intervals, impossible terminals,
coordinate splits, source credit, fresh-evaluator reuse and invalid witness
rejection. Query diagnostics themselves run in the generating kernel; unused
diagnostic facts are not claimed as dependencies of the exported challenge.
Reports: `alignment-reader-{native-control,native-two-roots,regression,signed-regression}.json`.
All probes retain their 20s / 1GiB / 32MiB / 6M-call limits and delete proof/dump
artifacts. Workspace remains 2.6GB.

### Next integration candidate: masked counts

This is an unimplemented contract, not a cost claim or an additional admission.
Let `M(g,s) = ite(g, pair(s,0))`. Keep the model sum S(Y) fixed and use the
unconditional native bound `true = upper(M(g,S(Y)),k)` internally. The intended
benefit is consuming zero literals directly instead of converting each one
through several conditional predicates:

* `M(g,roundBool(p)) = roundBool(g && p)`. Thus a native fact
  `false = and(g,p)` immediately gives a zero masked summand. No assumption
  that arbitrary g or p is rounded is needed for this equation.
* `M(g,add(a,b)) = add(M(g,a),M(g,b))` for the totalized natural addition
  used here. Prepare model subtree views once, with guard and observation free.
  Do not rebuild a whole masked expression at every branch.
* Unconditional child bounds combine by ordinary count addition. A global
  bound on s gives the same bound on M(g,s). Guard refinement and disjunction
  closure need fixed native lemmas, with their exact premises retained.
* For disjunction closure, two bounds on M(a,s) and M(b,s) with the same k
  give the bound on M(a || b,s), **not** the weaker bound 2k. No assertion
  about disjoint branch worlds may be supplied only by the host.
* Close the observation witness at the unchanged local charge consumer once.
  Root `localStateAllows` is rounded; do not silently extend implication/mask
  equivalence to arbitrary unrounded Boolean elements.

First build a complete consumer on the bounded fixtures, including positive
source credit, complemented source bits and exclusive-group bounds. It must
not regress by discarding the existing grouping, residual-table sharing or
native sum recipes. The generic sum already has a three-rule runtime path;
replacing it with general algebra automation would lose the purpose of the
experiment. Compare full generated/exported counts and bytes before retaining
the design. Do not infer catalog cost or impossibility from this contract.
