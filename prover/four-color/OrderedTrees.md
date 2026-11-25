# Sorted trees for structural queries

For the subsequent caller-level analysis of the remaining cost, see
[Lookup and routing costs](RoutingCosts.md).

This is the current structural/encoding query backend. It extends the numeric
summaries in [SortedCounts.md](SortedCounts.md) and the positive witnesses in
[Membership.md](Membership.md). It remains an experiment **relative to fixed
admitted mathematical schemas**; those schemas are not yet proved in the math
library. There are no per-graph, per-list, per-query or per-sort admissions.

The subsequent [admission-removal work](StructuralLaws.md) proves 79 of the
161 total structural/encoding interfaces, including the empty summary and scan
recurrence cases. Sorted join/query soundness is still admitted.

## Representation and proof interface

Original graph/cycle lists and their indices are unchanged. A checked permutation
provides an auxiliary balanced view for repeated queries. Each subtree caches
`(strictNonempty,(first,last))`. Joining nonempty children requires their cached
flags and one strict comparison `left.last < right.first`; it copies the outer
endpoints. No repeated min/max calculation over a whole subtree is necessary.
Empty summaries have a false flag. Invalid summaries do not certify extrema.

There are three fixed orders: natural keys; lexicographic numeric pairs; and
lexicographic tagged vertex names (tag followed by two bit paths). Name paths
have constructor comparison rules and an indexed comparison recurrence for
alternate list layouts. The host proposes sorting and branch selection; the
certificate checks permutation/inverse witnesses, order facts and all results.

We use the native fact `true = less(a,b)`. A native `a = min(a,b)` application
can also be a single kernel operation with a suitably prepared theorem: changing
the output notation alone does not improve this bound. But this fact supplies
only non-strict order. Strict uniqueness/separation also requires disequality
(or a successor construction for naturals). The Boolean strict fact directly
supplies what all three key orders need. It avoids converting through a selected
min/max result and then proving distinctness.

The benchmark also measures the additional cost of the defined min/max selectors
once the same strict comparison is available. These are **conversion costs**, not
an assertion that every possible implementation of arithmetic min is inferior.
The production summary stores the endpoint keys directly and uses no selectors.

## Queries

- **Contains:** keep the existing positive path/lookup witness. Sortedness is not
  required; prepared final applications still take one call, cached repeats zero.
- **Exactly once:** combine cached strictness with that positive witness. An
  entire list is not scanned again for each element.
- **Absent:** exclude a subtree when the query is below its first or above its
  last key; otherwise recurse. Scalar order/equality results are shared.
- **Intersection count:** prune separated strict ranges immediately. Otherwise
  split the smaller operand. Splitting the left is always additive; splitting
  the right uses its cached strictness. Singleton left uses containment in the
  other tree; singleton right uses its occurrence count. Whole shared subtrees
  also have `intersection(L,L) = length(L)`.

The count retains its original semantics:
`sum over positions of A of [A[i] belongs to B]`. Duplicates in A count repeatedly;
duplicates in B do not. Thus swapping operands or unconditionally splitting B
would be wrong. Non-strict lists retain constructor counting, with no invalid
uniqueness shortcut. A nondecreasing duplicate view is not sorted repeatedly.

The smaller-tree split is significant: splitting the larger tree first can scan
it almost entirely when four widely spaced keys span its interval. After summary
preparation, the revised algorithm has at most O(k log n) elementary search/path
work for k distinct queried keys in a balanced n-element tree. Range pruning and
cached witnesses can do better. This excludes scalar-key proof cost and cold
permutation/summary preparation; a cold query is not O(log n) including those.

Group counts use one cached shape-preserving projection map. Unordered edge
counts use a cached map to `(p0(edge),p1(edge))`, then count both orientations,
counting equal-endpoint loops only once. This does not assume pair eta for
arbitrary objects. Mapping actual pair-valued entries reuses their original
nodes. All projected counts feed the same sorted-tree backend.

Sortedness, permutation validation, projection maps and scalar comparisons are
memoized per actual kernel node. Count transport and each direction of
intersection transport are specialized once, leaving the other argument free.
Each is backed by retained kernel facts, not unchecked symbol identification.

## Boundaries and verification

Definitions: `definitions/four-color/ordered-trees.c`. Fixed experimental
interfaces: `experiment/structure-proof.cpp`. Execution and caches:
`experiment/direct-ground.cpp`. Ordinary axioms, kernel and independent checker
are unchanged. Everything is finitary. Indexed structure/structure+encoding
now use **129 / 161** fixed schemas, versus 89 / 121 before this extension.
The 40 added schemas cover orders, summaries, intersection constructors and
transport, and projected-key counts. The mathematical proofs remain outstanding.

`MM4CT_SCAN_ORDERED=1` selects the previous execution path while keeping exactly
the same definitions, compiled vocabulary, schema inventory and challenge dump.
It does not disable the earlier numeric sorted-count or containment optimizations.

`tests/test-four-color-lookups.py` exports raw proofs, so both checkers verify
all diagnostic facts even when the final challenge would not use them. It tests
empty/singleton/duplicate and permuted trees, all three key types, loops and
reversed edges, repeated calls, interleaved and separated ranges, and 4-versus-n
intersections up to n=128. Existing corruption tests reject invalid permutation,
structural and encoding witnesses; alternate encoding tree layouts are checked.

`--lookup-benchmark 128` writes `.ordered.tsv` (tree queries) and
`.order-forms.tsv` (strict-comparison/min/max conversion costs). Length-zero
internal diagnostic rows denote the latter and are written to the separate file.
Tree preparation includes construction and summaries. Earlier cases can warm
shared scalar/recipe caches; these are not isolated cold-cost measurements.

## Complete catalog measurement

Same executable, inputs, challenge hashes and fixed schema inventory. All 633
structure+encoding cases passed both checkers in both modes; none regressed:

| | Previous path | Sorted trees |
|---|---:|---:|
| Generated calls | 111,281,553 | 95,112,570 |
| Exported steps | 102,091,233 | 86,441,675 |
| Certificate bytes | 1,039,464,296 | 880,990,744 |
| Maximum theorem slots | 222,252 | 186,626 |
| Peak child RSS, KiB | 71,020 | 62,340 |
| Generation CPU seconds | 159.90 | 146.04 |

This saves 15.33% of exported steps and 158,473,552 bytes. The baseline includes
compiling the new fixed vocabulary even though it does not execute the new
queries. Compared to the earlier recorded backend, new unused preparation adds
about 1.63M generated calls across the catalog; the previous exported total was
102,091,866. Thus the benefit is not due to hiding preparation in the comparison.
The 633 recordings repeat library work and exclude color reasoning and
presentation unavoidability. Timings were not isolated.

Reports: `build/four-color/full-ordered{,-baseline}/summary.json`,
`build/four-color/ordered-comparison.json`. The final change to separate the two
benchmark report files preserved cf219 challenge/proof hashes and kernel costs.
For cf219, the matched result is 171,077 -> 140,955 steps, and
1,741,502 -> 1,436,834 bytes. All large survey artifacts were removed per graph.

Outermost query costs (generated calls, including their lazy prerequisite work):

| Query | Previous | Sorted trees |
|---|---:|---:|
| Ordinary count = 1 | 15,696,766 | 6,817,615 |
| Unordered edge count = 1 | 3,254,962 | 2,756,976 |
| Group count = 1 | 1,820,377 | 204,516 |
| Zero counts / absence | 3,035,008 | 3,470,252 |
| Intersection = 0 | 8,889,684 | 10,029,692 |
| Intersection > 0 | 14,189,312 | 7,678,677 |
| Other positive membership | 192,745 | 28,260 |

Zero-intersection costs rise because these queries often own cold permutation
and summary preparation; total intersection cost still falls 23.08M -> 17.71M.
Across all contexts, 15,170 sorted views cost 7.27M calls to prepare and transport
(the earlier numeric-only backend built 678 at cost 1.19M). These phase counts
overlap the query table. Do not add them to it. Major remaining exclusive costs
are indexed access (13.62M), X/Y routing (12.98M), scalar comparison (5.68M),
length (5.50M) and indexed orbit rows (5.37M). Equality falls 11.23M -> 4.54M.

For the raw 4-versus-128 diagnostic, after the recorded summary preparation:

| Key | Calls | Intersection nodes visited |
|---|---:|---:|
| Natural | 280 | 5 |
| Numeric pair | 157 | 5 |
| Tagged name, 10-bit path | 230 | 5 |

Both checkers checked the entire raw diagnostic certificate (833,649 steps,
including all the earlier lookup/count diagnostics). Separated-range tests visit
one intersection node. All exact repeats cost zero. Smaller benchmark sizes
warm some caches; the accompanying TSV records preparation separately.

In the comparison-form diagnostic, once the strict result exists, min selectors
cost another 10/8/2 calls for natural/pair/name keys, max another 2 calls, and
explicit disequality another 2–456 calls in the sampled cases. The three name
comparisons themselves cost 375–422 calls with cold bit/equality work. This
supports keeping the directly usable strict fact, not deriving a second scalar
representation just to feed the structural rule. It is not a lower bound on an
alternative independently prepared min/max theorem family.
