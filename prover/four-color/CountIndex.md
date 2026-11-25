# Checked numeric ranges for occurrence counting

For the current sorted-query implementation, inventory and full-catalog costs,
see [SortedCounts.md](SortedCounts.md). Measurements below describe the earlier
range/bulk milestone.

## Problem and interface

`structureListCount(L,q)` counts exact occurrences. The old evaluator recursed
through every child of L for each new q. Caching `(L,q)` avoided exact repeats,
but did not avoid the first whole-list traversal for many different queries.
Input trees were already balanced. Rebalancing the same lists could not fix
this algorithmic cost.

`listNumericRange(L)` now summarizes a nonempty list as
`(valid,(minimum,maximum))`, with inclusive bounds. Validity means every element
is a natural. `numericRangeLeaf` checks an element against `toNat`;
`numericRangeJoin` combines validity and extrema. Empty lists have invalid
summary. The definition folds over the existing list by natural recursion;
it is finitary and does not assume a universe.

Four fixed experimental equations are declared before reading any input:

1. The empty summary.
2. The singleton summary.
3. The concat summary, explicitly handling empty operands.
4. The count-zero rule, guarded by a valid summary and a query outside its bounds.

The last equation leaves the original count on its false branch. Neither an
invalid summary nor a host assertion about an interval proves absence. These
are deferred global mathematical facts; concrete summaries and applications
are kernel derivations. The indexed structure/encoding inventory is now 107
schemas: the preceding 94, nine bulk-tree schemas, and these four.

## Algorithm and complexity

A memoized host summary proposes the shortcut. The prover constructs the actual
summary theorem once for each needed subtree. On an outside query it evaluates
the checked interval guard and applies the fixed count-zero rule. Otherwise it
uses the original constructor equations. Duplicates are counted normally;
there is no implicit uniqueness or sorting assumption. Lists with nonnumeric
entries retain their previous path.

Canonical input trees have singleton leaves and balanced concat nodes. Their
host summaries take O(n) total work. Proof summaries likewise visit each needed
node once, with cached numeric comparisons and native application facts. A
query outside a certified subtree does constant structural work, plus the
numeric comparison cost, rather than visiting that subtree's entries.
For sorted balanced inputs, only the search path survives, giving O(log n)
structural query work. **Arbitrary unsorted inputs still have an O(n) worst
case:** many intervals can straddle q. This is a range index, not a general
histogram dictionary. A separately certified sorted/counting index would be
needed to guarantee logarithmic queries on arbitrary lists; its construction
and transport must be included in any comparison.

Use the shortcut from subtree size four. Below that, the existing small scan
avoids summary overhead. `MM4CT_SCAN_COUNTS=1` restores scanning while retaining
the same fixed schema inventory for comparison. Exact repeated queries take
zero kernel calls while their fact remains retained.

## Measured results

The full survey covers **all 633 structural and encoding witnesses**, separately
recorded and checked by both checkers. It excludes coloring and unavoidability.
No estimate for those phases is inferred from these numbers.

| Backend | Generated calls | Exported steps | Bytes |
|---|---:|---:|---:|
| Pair adapters, before bulk readback | 127,070,552 | 120,343,881 | 1,225,085,088 |
| Hybrid bulk readback | 126,193,903 | 119,466,608 | 1,212,917,853 |
| Controlled scan baseline (same schema/vocabulary) | 126,554,722 | 119,466,608 | 1,212,917,853 |
| Hybrid bulk + checked ranges | 113,865,252 | 106,970,837 | 1,088,304,224 |

The range change saves 10.46% of exported steps and 10.27% of bytes relative to
hybrid bulk. Every row includes preparation, with separate fresh processes for
the graphs; cross-graph preparation is not assumed free. The controlled baseline and range
run have identical input, challenge, schema and binary hashes across all graphs. The controlled range
baseline adds the new (unused) fixed rules and gate preparation, but exports the
same step/byte counts as hybrid bulk.

On cf219 the controlled comparison is 215,237 -> 187,317 generated calls,
203,862 -> 176,248 exported steps, and 2,069,248 -> 1,793,343 bytes. Numeric
inequality cache misses fall from 4,275 to 2,305; their exclusive work falls
from 24,645 to 12,012 calls. There were no true equality results on different
list nodes: the equality cost was not normalization of differently built equal
lists. Of 304 distinct-list comparisons, all returned false.

A singleton-count specialization was tested and removed: it increased cf219
to 181,538 exported steps / 1,845,307 bytes. Its alternative parameter packing
lost sharing despite a superficially shorter equation.

Generation CPU was 173.75 -> 138.72 seconds (not isolated), maximum theorem
slots 265,561 -> 227,541, and peak RSS 88,584 -> 72,436 KiB. The kernel and
independent checks took 5.50 and 5.48 CPU seconds for the range run.

## Verification and compiler detail

`tests/test-four-color-lookups.py` includes raw range-count tests with increasing
values, permuted values, duplicates, gaps, both interval endpoints, outside
queries, and zero-call repeats. Structural and encoding regressions also reject
altered witnesses and corrupt certificates.

The new expressions exposed a gate-preparation dependency on the global recipe
vocabulary: registering a composite projection could stop its reduction inside
an unrelated gate's packed arguments. `gate_substitute` now reduces argument
projections explicitly, preserving only that gate's branch operators. The
compiler distinguishes a symbol in operator position from an occurrence inside
an argument expression. Native endpoints remain checked, and no runtime
mathematical unfolding was added.

Reports are under `build/four-color/`: `full-structure-bulk-{baseline,final}`,
`full-structure-range-{baseline,trial}`, and `count-range-final`. Full surveys
delete dumps/proofs immediately after both checks. The final instrumentation
build reproduces cf219's challenge and proof hashes from the survey binary.
