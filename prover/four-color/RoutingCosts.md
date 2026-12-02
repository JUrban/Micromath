# Lookup and argument-routing attribution

Follow-up to [OrderedTrees.md](OrderedTrees.md). Measured all 633 structural and
encoding certificates with `UM4CT_PROFILE_DIRECT=1 UM4CT_PROFILE_ROUTING=1`.
Both checkers passed; every challenge hash, proof hash, generated count and
exported count matched the preceding full-ordered survey. This adds profiling,
not mathematical definitions, assumptions or proof operations.

Total remains 95,112,570 generated calls / 86,441,675 exported steps. All costs
below are **generated**; there is no corresponding per-operation exported
attribution. `routing-comparison.json` contains the complete caller/consumer
matrix and cost histograms; source reports are in
`build/four-color/full-routing-final/`. Profiling adds host overhead, so its
runtime is not a performance comparison with the preceding survey.

## Exactly what the two buckets count

| Operation | Uncached evaluations | Cache hits | Exclusive calls |
|---|---:|---:|---:|
| X | 6,319,839 | (combined below) | 6,319,839 |
| Y | 6,663,621 | (combined below) | 6,663,621 |
| X/Y together | 12,983,460 | 20,055,136 | 12,983,460 |
| Indexed lookup | 1,477,717 | 2,484,278 | 13,616,938 |

X/Y evaluates to the native facts `a = X a b` and `b = Y a b`. Each uncached
triple takes exactly one kernel call; exact repeats take zero. Compiled
substitutions need these facts to pass inputs to subexpressions and recurrence
rules, including adapting a unary function to the current binary argument
context. They are not list searches or object-language equality proofs.

The indexed-lookup average is 9.21 **exclusive** calls per uncached evaluation,
but this includes cold support work and recursive generic evaluation. It is
not the cost of reading an already prepared table. Of its 1,477,717 evaluations,
1,218,220 use the prepared concrete-table interface, 173,629 occur while
recursively preparing numeric accessors, and 85,868 are other constructor/empty
reads. Named child operations (including X/Y and scalar comparisons) have their
own exclusive buckets. Anonymous child expressions belong to their nearest
named operation, consistently with the existing native profile.

## Lookup phases

These phases include their child operations and therefore **overlap** the
exclusive operation buckets above; do not add the two views.

| Phase | Events | Calls | Average | Maximum |
|---|---:|---:|---:|---:|
| Small-table shape construction | 6,122 | 59,130 | 9.66 | 232 |
| Individual numeric accessor preparation | 50,763 | 1,991,668 | 39.23 | 548 |
| Bulk large-table interface preparation | 625 | 6,741,698 | 10,786.72 | 13,895 |
| First concrete table view | 105,486 | 9,401,781 | 89.13 | 1,093 |
| Reused concrete view | 1,112,734 | 0 | 0 | 0 |
| Apply prepared lookup | 1,218,220 | 2,327,491 | 1.91 | 2 |

Prepared applications: 108,949 cost one call and 1,109,271 cost two.
The large-table interfaces cover only **26 distinct sizes**, small-table shapes
31. Preparation is shared within each run but repeated across independent graph
recordings. This is not 625 different graph-theoretic arguments. A cross-graph
state can potentially reuse the generic interfaces; the standalone-recording
sum does not measure that saving.

A concrete view proves `table = view_n(pairData)` once, using the actual table's
constructor definitions. It constructs/shares the nested pair data, establishes
projection-path values, and applies singleton/concatenation constructors. It
reuses the original list node rather than creating an extensionally equal copy.
The 105,486 views include accessed sublists and sorted/permutation views, not
only top-level input fields. Together they contain 1,247,769 entries (mean 11.83),
with mean cost 7.53 calls per entry. These are real first-use costs; repeated
view retrieval is zero-cost. This phase is separate from the fixed generic
shape/readback proof and from the final one/two-call lookup application.

## Who requests the work?

Exclusive costs, charged to the nearest mathematical row/check. Lazy support
work belongs to the first consumer that requests it, so this is execution-order
attribution, not an intrinsic lower bound for that mathematical statement.

| Consumer | Lookup calls | X/Y calls |
|---|---:|---:|
| Initial whole-graph structural checks | 5,080,612 | 4,002,315 |
| Indexed dart rows | 3,641,410 | 3,345,393 |
| Vertex/face/edge representative counts | 1,502,590 | 697,545 |
| Orbit partition rows | 854,911 | 137,532 |
| Encoding vertex/name checks | 496,019 | 1,255,076 |
| All other checks | 2,041,396 | 3,545,599 |

- The initial check validates table sizes, boundary/contract constraints and the
  center/ring condition, before the row loops. Its first center-orbit read
  triggers large-table preparation. In fact, just 633 direct lookups requested
  by `orbit-5` own 4,452,452 calls (7,033.89 each on average), largely that cold
  machinery. The broader consumer row above also includes nested work.
- The **59,664 dart rows** check edge/node/face permutations, opposite endpoints,
  face labels, parent/rank connectivity witnesses, and radius/center witnesses.
  They trigger 569,422 uncached lookups and 868,736 cached ones including helper
  work: about 9.54 new and 14.56 cached lookups per dart. Their exclusive lookup
  cost averages 61.03 calls per dart, plus 56.07 X/Y calls per dart.
- The **119,328 orbit rows** check node and face orbit positions: a permutation's
  successor must stay in the same orbit and advance the position cyclically.
  They use 160,188 uncached lookups, with 555,780 cached lookups; lookup cost
  averages 5.34 calls per uncached read.
- Representative counts inspect orbit heads and edge mates to obtain the
  vertex/face/edge counts for the Euler check: 59,664 rows of each kind.
- The **13,199 encoding vertex rows** check unique names and the split between
  interior vertices and boundary-group keys. Sorted-view permutation validation
  is charged here when first requested. Neighbor uniqueness has its own child
  consumer; its 59,664 rows reuse earlier lookups.

By immediate caller, 266,663 uncached lookup evaluations (1,442,838 exclusive
calls) serve the sorted-view permutation verifier. It reads forward/inverse
indices and corresponding original/view values to justify reindexing. This is
included in whichever consumer first needed the view, not extra cost to add.

## Why so many X/Y facts?

Immediate callers of the 12,983,460 one-call facts:

| Caller | Facts/calls |
|---|---:|
| List-length handling | 3,307,558 |
| p0/p1 projection handling | 3,252,639 |
| Occurrence counting | 924,353 |
| Indexed lookup | 867,998 |
| Scalar comparison | 639,937 |
| Equality handling | 543,502 |
| Intersection handling | 455,683 |
| Other recipes | 2,991,790 |

For a composed definition `f = g(h,k)`, evaluation establishes
`p = h(a,b)`, `q = k(a,b)`, `r = g(p,q)`, and combines the facts. If `h` is X,
the first fact is a kernel projection, even though the host already knows its
value is a. Unary/invariance adjustments likewise need projection evidence.
Caching removes repeats of the same triple, but fresh argument contexts produce
fresh triples. The per-fact cost is already one; savings require fewer such
contexts or larger prepared consumer rules, not a faster implementation of X.

## Instrumentation checks

`tests/test-four-color-lookups.py` verifies that caller attribution partitions
the original operation totals and miss counts, X/Y costs equal their miss
counts, phase totals match existing counters, and absent optional roots do not
mislabel X/Y as mathematical consumers. It exports raw diagnostics and checks
them with both checkers. All 633 survey proof hashes were compared against
`full-ordered`, not just the final theorem results.

`.routing.tsv` records operation, immediate named caller, nearest mathematical
consumer, numeric-accessor-preparation flag, misses, hits, own calls, inclusive
calls and largest inclusive evaluation. Inclusive lookup totals are recursive
and must not be summed as disjoint costs. `.lookup-phases.tsv` records phase,
table length, calls per event and event count. The flag is optional and requires
`UM4CT_PROFILE_DIRECT`; ordinary runs do not collect these detailed maps.

## Where the 105,486 concrete lists come from

The provenance follow-up records each first view's list symbol, length, calls and
origin in `.table-views.tsv`. All 633 challenges/proofs again matched the earlier
hashes and passed both checkers. Every graph had **at most one view-construction
event for each concrete list symbol**. Total views range from 98 to 202 per
graph, averaging 166.64.

| Origin | Views | Average per graph | Calls |
|---|---:|---:|---:|
| Node/face orbit tables and their lists | 32,351 | 51.11 | 1,925,827 |
| Adjacency / neighbor-dart witness tables and their lists | 29,184 | 46.10 | 1,011,476 |
| Other structural input tables and accessed fragments | 12,143 | 19.18 | 4,866,711 |
| Encoding input tables and their lists | 8,663 | 13.69 | 424,040 |
| Sorted-value auxiliaries | 10,118 | 15.98 | 452,379 |
| Forward permutation auxiliaries | 7,299 | 11.53 | 390,818 |
| Inverse permutation auxiliaries | 5,728 | 9.05 | 330,530 |
| **Total** | **105,486** | **166.64** | **9,401,781** |

The graph input is not one flat list. Orbit tables contain lists of darts;
adjacency tables contain one neighbor list per vertex, with corresponding
neighbor-to-dart witness rows. Other fields include edge/node/face permutations,
parent/rank/radius witnesses, labels, representative lists and position tables.
Identical repeated orbit rows use the same symbol and share the view. Sorting
adds checked forward/inverse permutation lists as well as sorted values.
Projected group/edge keys reuse existing nodes in this campaign; there were no
additional unclassified or symbolic-template view events.

These origins are disjoint accounting categories assigned to the **first** input
field or auxiliary constructor that registers a shared node. A node can also be
used in other roles. Balanced fragments inherit their originating field's label.
The counter does not blindly count every internal node: it increments only when
`table_lookup` first requests a missing full view. Recursive facts created inside
that view do not themselves increment it.

For cf219's 164 views: 30 node-orbit, 23 face-orbit, 24 adjacency, 23 neighbor-dart,
13 encoding, 19 other structural, and 32 sorting auxiliaries (17 values, 9 forward
and 6 inverse permutations). This matches its 15,227 view-construction calls.

Across the catalog, 31,846 views have length 3, 16,988 length 4, and 15,079 length
5; 85,573 (81.1%) have length at most 8. Most of the *count* is small row lists.
The other structural arrays account for only 11.5% of views but 51.8% of view
construction calls; they contain the long per-dart tables. Therefore reducing
the number of tiny lists alone would not address most of this phase's cost.

Reports: `build/four-color/full-views/summary.json` and
`build/four-color/table-view-origins.json`. The raw lookup regression also checks
that provenance counts/costs match the existing phase counters and that no table
symbol has multiple first-view events. Provenance is optional host-only
instrumentation and never supplies proof evidence or changes proof selection.
