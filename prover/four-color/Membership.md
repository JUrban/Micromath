# Witness-based list containment

Positive containment no longer evaluates an occurrence count. This extends the
[sorted-query backend](SortedCounts.md); it works for arbitrary list elements,
including unsorted, duplicate and pair-valued entries.

## Native interface

`listAbsent(L,x)` is defined as `eq(count(L,x),0)`, using the same prefix-count
expression as the existing structural checks. A compiler rule recognizes that
exact expression and proves its folding to `listAbsent` once per expression.
The ordinary `not` surrounding a positive-containment test remains Boolean
processing. The shortcut produces the native theorem

```
false = listAbsent L x
```

It does not claim that x occurs exactly once. Exact counts, negative containment,
and disjointness keep their existing checked paths.

Four fixed experimental mathematical schemas supply bounded-index containment,
head containment, and the two short-circuit orientations of absence in a
concatenation. Their proofs are deferred, just like the existing experiment's
global interfaces; no concrete membership, index or graph fact is admitted.
The structure / structure-with-encoding inventories are now **89 / 121**.
The kernel, ordinary axioms and independent implementation are unchanged.

## Lazy preparation and reuse

The host remembers value-to-index witnesses from checked lookups. If there is
no remembered index, a host index is built once for that list. This is a witness
proposal, not evidence: the final native theorem must have the exact requested
list and value as its arguments.

If a checked full table view already exists, the prover reuses its accessor and
prepares the corresponding membership recipe on demand. It never constructs a
full table view just for containment.

Otherwise, it descends only to the proposed leaf. A sparse view retains each
off-path sibling as an arbitrary list parameter. Head containment establishes
the leaf fact; the chosen concat orientation transports it to the root without
evaluating any sibling. These recipes are cached by projection path and use no
numeric length or bound calculations. The concrete view proof likewise follows
only that path. A wrong witness cannot identify an unchecked value with the
requested one: the native result endpoint is checked by the evaluator and all
the component equalities are kernel derivations.

With the recipe and its argument facts prepared, the application takes **one
kernel call** (`rule_substitute1`). Exact repeats reuse the theorem with zero
calls. First-use cost is proportional to the selected path depth, not total
list size. Host index construction and initial list construction are separate
linear work; an unsorted list without a supplied witness cannot be searched in
constant time merely by choosing a different proof representation.

## Benchmarks and regressions

`test-four-color-lookups.py` records `.membership.tsv` alongside the existing
lookup and count benchmarks. It tests unsorted pair-valued lists of sizes
8, 16, 32, 64 and 128. Every fully prepared containment application is one call;
every exact repeat is zero calls. Cold queries record preparation separately and
assert that they introduce no full-table view or indexed lookup.

The cold depth-3 through depth-7 trials take 85, 110, 135, 160 and 188 calls,
including 56, 73, 90, 107 and 127 calls of reusable recipe preparation.
The remaining application/data-view cost is 29, 37, 45, 53 and 61 calls: in these
trials, eight calls per level plus five. These figures include first-use facts,
unlike the one-call final application. They are not a claim of one call per
cold path level.

Additional diagnostics cover empty lists, duplicates, and out-of-range lookup
returning the default value: the default is not accepted as a containment
witness. The raw benchmark proof is independently checked, including the
diagnostic derivations that an ordinary dependency-pruned export could discard.

`UM4CT_COUNT_MEMBERSHIP=1` selects the old exact-count implementation.
`UM4CT_GENERIC_MEMBERSHIP=1` uses the bounded-index lemma without the shared
membership recipes. Both switches preserve the fixed schema inventory and helper vocabulary.
The count baseline executes the original count expression; it does not add a
new runtime folding adapter to inflate the comparison cost.

## Interpreting the query profile

With `UM4CT_PROFILE_DIRECT=1`, `.queries.tsv` attributes all generated work inside
an **outermost** list query, including its subordinate comparisons, lookups and
lazy preparation. Nested list queries belong to that outer query, so these rows
do not overlap. Exact cached repeats contribute zero calls. This is complementary
to `.native-costs.tsv`, whose exclusive operation buckets omit child work.

The categories are ordinary exact counts, tagged-group counts, unordered-edge
counts, intersections, and membership. Numeric outcomes 0, 1, 2 mean zero, one,
and at least two. Membership outcomes describe present/absent. A count returning
one is not automatically a syntactic uniqueness check, although the structural
consumers often use it for that purpose. Likewise, an intersection returning
zero includes the work currently used to establish disjointness.

Do not add these query totals to the exclusive operation profile. Do not report
them as exported dependency costs. A global sortedness/distinctness theorem or
an intersection witness might replace much of a query's current work, but its
entire measured cost is not automatically achievable savings.

## Complete catalog result

All 633 structure/encoding certificates passed both checkers, with identical
inputs, challenge dumps, fixed schema inventories and executable between modes.
These sums include repeated preparation in separate graph runs; they exclude
coloring and presentation unavoidability.

| | Exact-count baseline | Witness containment |
|---|---:|---:|
| Generated calls | 111,386,130 | 109,653,485 |
| Exported steps | 103,757,114 | 102,091,866 |
| Certificate bytes | 1,057,298,353 | 1,039,469,360 |
| Maximum theorem slots per run | 223,019 | 220,005 |
| Peak child RSS, KiB | 71,056 | 71,408 |
| Generation CPU seconds | 173.58 | 171.54 |

Savings: **1,665,248 exported steps and 17,828,993 bytes**. No individual
configuration's exported proof grew. CPU measurements were not isolated.
Preparation is included; the new baseline has extra unused recipe preparation
compared with the preceding sorted-query binary, but identical exported totals.

Across all contexts, 52,958 positive witness derivations cost 371,985 calls:
318,687 for reusable recipe preparation and **53,298** for application and
first-use argument facts. The fully prepared final application is one call;
the small excess accounts for uncached path materialization or the generic
fallback. This counter includes witnesses inside intersection checks as well.
Do not add it to the outer-query totals below.

The generic bounded-index variant remains available. In the preceding matched
118-schema trial it used 79,052 fewer exported steps over the catalog than
prepared size/index recipes (about 0.08% of the total). We retain the shared
one-call interface for repeated use; its preparation cost is visible above,
and it now also has a lazy path-only option instead of eager table construction.

Reports: `build/four-color/full-membership-final{,-baseline}/summary.json`,
`build/four-color/membership-comparison.json`, and
`build/four-color/membership-benchmark-summary.json`. The raw benchmark and the
direct/indexed malformed-input tests passed both checkers. Both native and
legacy consumer suites passed. A regression explicitly requires the comparison
switch to preserve the challenge dump byte-for-byte. Large artifacts were
removed after checking; compact reports remain.

## Remaining list obligations

The outermost-query profile covers **47,079,103 generated calls** (42.9% of the
total), including subordinate work and lazy preparation, without overlap:

| Query family | Generated calls |
|---|---:|
| Ordinary exact counts returning one | 15,696,766 |
| Unordered-edge counts returning one | 3,254,962 |
| Group-key counts returning one | 1,820,377 |
| Zero counts and absent-element queries | 3,035,008 |
| Intersections returning zero | 8,889,915 |
| Intersections returning a positive count | 14,189,330 |
| Other positive-containment queries | 192,745 |

The counts returning one total **20,772,105** calls. These are used extensively
for uniqueness, but the profiler records operations/results rather than claiming
that every call is syntactically an `exactly once` condition. The 192,745 row
excludes positive witnesses nested inside another listed query; the all-context
witness counter above includes them.

Next consumer targets, before more generic routing optimization:

1. Reuse one distinctness theorem per list, then establish count-one from a
   containment witness. Strict sortedness supplies distinctness. Extend indexing
   to tagged names, projected group keys and canonical unordered-edge pairs;
   the present numeric-only sorted view does not cover all of these.
2. Prove absent-element and disjointness queries through sorted keys and cached
   subtree extrema, skipping separated ranges. Preserve original cycle order;
   use checked auxiliary views rather than reorder a graph's actual cycles.
3. Replace nonempty-intersection counts with a shared-element witness and two
   containment facts. Sorting is unnecessary for that positive conclusion.

These rows include first-use facts reused elsewhere, so their full cost is not
an estimate of removable work. The changes above remain future work; this
milestone implements positive list containment only.

## Sizes of the actual lists

A host analysis of all 633 saved inputs reconstructed the distinct intersection
operand pairs from their consumers. Its counts match the recorded outer-query
counts separately for every graph: **23,186** pairs. Every operand in those
pairs has distinct entries. This is analysis of the witnesses, not a substitute
for the distinctness theorems needed by a reordered proof.

| Lists | Minimum | Median | Maximum |
|---|---:|---:|---:|
| Vertex names | 10 | 21 | 26 |
| Boundary/group keys | 6 | 13 | 14 |
| Interior vertices | 4 | 8 | 12 |
| Internal edges | 5 | 14 | 23 |
| Neighbor lists / distinct face orbits | 3 | 4 | 11 |
| Contract endpoints | 2 | 2 | 8 |
| Dart-indexed tables | 42 | 94 | 122 |

The median smaller/larger intersection operand lengths are **4 / 13**. The
smaller operand has at most four entries in 70.7% of queries, and at most six in
95.0%. No intersection operand exceeds 14 entries. The current left-to-right
scan iterates the larger operand in 37.3% of these queries. cf219 has 38 distinct
intersection pairs: face-orbit/ring pairs of sizes 3..7 versus 14 (both
orientations), and two endpoint/node-orbit pairs of sizes 2 versus 3.

The current `structureIntersection(A,B)` counts positions of A whose value
occurs in B. It scans A through its prefix recurrence, using the new positive
containment shortcut and the existing negative-count/range path for each row.
It is not yet a joint sorted-tree intersection algorithm. For lists with
repetitions this operation counts multiplicity from A, so swapping operands or
summing intersections over both children of B requires the appropriate
no-duplicate/disjointness facts.

For distinct sorted balanced trees, recursively split the larger subtree and
prune disjoint min/max ranges; at a leaf, use the prepared membership/absence
interface. This accommodates small-versus-large inputs without a separate
small-list algorithm and admits an O(k log(n+1)) structural bound, with k the
smaller size, after summaries/distinctness have been prepared. As usual, scalar
comparison proof preparation is a separate cost. These changes remain pending.

Data and full histograms: `build/four-color/list-size-analysis.json`.
