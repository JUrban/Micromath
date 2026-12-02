# Sorted occurrence queries

For the subsequent positive-containment shortcut see [Membership.md](Membership.md);
for the current multi-key sorted trees and intersection costs see [OrderedTrees.md](OrderedTrees.md). The measurements here are the sorted
query milestone before that shortcut.

This extends [checked ranges](CountIndex.md) and [bulk readback](BulkTables.md).
It is enabled by default for structural/encoding certificates. The original
graph lists, cyclic orders and table indices are preserved: only occurrence
queries use a proved reordered view. This remains an experiment relative to
fixed global mathematical schemas, not a completed proof of those schemas.

## Facts and algorithms

`listSortedSummary(L)` records `(strictlySortedNonempty,(first,last))`.
Singletons check that their value is natural. A nonempty join needs both child
flags and **one** comparison, `left.last < right.first`; its endpoints are
`left.first` and `right.last`. Thus sortedness and extrema share one construction
with a linear number of subtree facts. When the flag is false, the endpoints
are not certified extrema. The empty summary is invalid, although the separate
`numericStrictSorted` predicate accepts the empty list.

For a strict list, the checked count-at-index lemma gives
`count(L, at(L,i)) = 1` under the cached sortedness and index-bound facts.
The actual lookup theorem supplies the requested element. Existing checked
lookups also populate the host's value-to-index cache. Searches, including
unsuccessful searches through gaps, are memoized per subtree. Outside-range
queries reuse the zero-count rule. Small lists use their constructor equations.

For a numeric list of at least eight entries which is not already nondecreasing,
the first suitable count query builds a stable sorted view. Its witness is
`(original,(view,(permutation,inverse)))`. The kernel derivation checks equal
lengths and, for every index i:

```
permutation[i] < length(original)
inverse[permutation[i]] = i
view[i] = original[permutation[i]]
```

This establishes reindexing, not sortedness; the summary separately establishes
order. The resulting count-transport theorem is specialized once to the lists,
leaving the query universal. Subsequent queries instantiate that same theorem.
No host-side sorting result or metadata identity discharges an obligation.

Duplicate values do not satisfy strict order. Nondecreasing lists with duplicates
are not sorted again (which would create a recursive identity transport).
A uniform block containing the query has count equal to its cached length;
other duplicate blocks retain constructor counting and range pruning.

Host sorting is O(n log n); summary construction and permutation verification
use O(n) subtree/row facts, with shared indexed lookup facts. Scalar comparison
and template preparation are real costs, included in the measurements below.
This is not a claim that a cold scalar calculation or a duplicate-heavy query
is constant-time. Exact repeated queries reuse the cached theorem with no calls.

## Fixed interfaces and boundaries

Definitions live in `definitions/four-color/bulk-tables.c`; the evaluator and
caches in `experiment/direct-ground.cpp`. Ten additional fixed schemas cover
uniform counts, combined-summary constructors/characterizations, count-at-index,
and reindexing. Indexed structure / structure-with-encoding now use **85 / 117**
fixed schemas. Their mathematical proofs remain outstanding; there are no
per-list, per-permutation or per-graph admissions. Definitions are finitary.
The ordinary axioms, kernel and independent implementation were not changed.

`UM4CT_SCAN_SORTED=1` disables the sorted shortcut and summary-to-range path;
`UM4CT_NO_SORTED_VIEWS=1` disables reordered views. Use both for the range-only
baseline. The schema inventory is unchanged by these switches. The existing
`UM4CT_SCAN_COUNTS=1` also disables range shortcuts and is a different baseline.

## Complete catalog comparison

All **633** structure-and-encoding cases, same executable, inputs, challenge
hashes and fixed schema inventory; both checkers passed every case:

| | Range-only baseline | Sorted queries |
|---|---:|---:|
| Generated calls | 114,438,147 | 111,212,699 |
| Exported steps | 106,970,837 | 103,757,114 |
| Certificate bytes | 1,088,304,224 | 1,057,298,353 |
| Maximum theorem slots per run | 228,324 | 222,830 |
| Peak child RSS, KiB | 72,488 | 71,444 |
| Generation CPU seconds | 169.00 | 164.28 |

Savings: **3,213,723 exported steps (3.00%)**, 31,005,871 bytes.
No graph's exported proof grew. Timings were not isolated. These are sums of
separate graph recordings, including repeated preparation; they exclude coloring
and presentation unavoidability. The new baseline has slightly more generated
preparation than the earlier 107-schema baseline, but identical exported totals.

Reports: `build/four-color/full-sorted-summary-{baseline,final}/summary.json`;
compact comparison and cost attribution: `build/four-color/sorted-comparison.json`.
Large certificates/dumps were deleted after checking.

For cf219: **185,891 generated / 173,880 exported / 1,771,517 bytes**.
The later host index-cache optimization preserves its challenge and proof hashes.

The raw benchmark includes increasing and shuffled lists through size 64,
using disjoint alphabets, present/absent queries and exact repeats. For the
64-entry shuffled list and 390 distinct queries:

| Generated calls | Baseline | Sorted |
|---|---:|---:|
| Data construction | 291 | 291 |
| Preparation | 6,051 | 12,564 |
| Queries | 418,995 | 54,628 |
| Exact repeats | 0 | 0 |
| Total | 425,337 | 67,483 |

This is an **84.1%** reduction including preparation. Earlier benchmark sizes
warm shared scalar machinery, so this is not an isolated cold run. The entire
raw benchmark certificate (including lookup tests and cf219) passed both checkers;
see `build/four-color/sorted-count-benchmark-final/summary.json`.

## Where the remaining calls go

These are **exclusive generated calls** across all 633 graphs, not per-operation
exported costs. Child operations have their own buckets:

| Operation | Calls | Share of generated total |
|---|---:|---:|
| X/Y argument selection | 15,702,027 | 14.1% |
| Indexed lookup | 12,720,105 | 11.4% |
| Equality tests | 11,295,130 | 10.2% |
| Occurrence counting | 10,272,571 | 9.2% |
| p0/p1 projections | 6,734,125 | 6.1% |
| Natural comparison | 5,998,213 | 5.4% |
| Indexed orbit row | 5,543,791 | 5.0% |
| List length | 5,056,465 | 4.5% |

Summary/order operations add 3,335,151 exclusive calls; reindexing operators add
183,763. The count bucket fell from 12.83M to 10.27M; equality from 12.63M to
11.30M. Comparison rose from 5.35M to 6.00M because order facts now do more work.

Separate phase instrumentation (overlapping the table above) records:

- 8,803,234 calls preparing lookup shapes/accessors;
- 8,449,064 calls constructing checked pair views of concrete tables;
- 2,053,788 calls applying the indexed lookup interface on 1,068,336 accesses
  (about 1.92 calls per access, after view/preparation work);
- 1,195,232 calls building 678 sorted-view transports, used by 37,323 queries.

Thus reading an already prepared table is cheap; concrete view construction and
repeated shape preparation are substantial. These phase counters must not be
added to the exclusive buckets. Nor may recursive inclusive profile rows be
summed: they count the same descendants repeatedly.

The mechanism profile records 61,366,899 composition applications. X/Y and
p0/p1 alone cost 22.44M calls: much of the remaining expense is argument routing
through small compiled expressions. Next candidates are prepared row/block
recipes that consume already available facts directly, and sharing shape/scalar
preparation across graph recordings. Neither saving has been measured here.
Equality details show 6.55M calls for distinct numerals, 2.78M for distinct pairs,
1.54M for distinct lists, and 0.42M for reflexivity. The distinct-list results are
all false; duplicate representations of equal lists are not this bottleneck.

## Verification

`test-four-color-lookups.py` checks raw certificates with both checkers, increasing,
permuted, duplicate and gapped inputs, endpoint queries, repeated-query cache
reuse, and five false reindexing witnesses. Structural and encoding tests passed
in indexed and direct modes, including malformed witnesses and corrupted proofs.
Both `check-four-color-native-consumers` and `check-four-color-legacy-consumers`
passed. The existing native profile and bounded full-catalog survey made this
comparison possible without retaining large artifacts. The main profiling limit
is that operation attribution is for generated calls, not exported dependencies.
