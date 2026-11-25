# cf219: cost of reaching a resolved boundary

The current requested unit is **one arbitrary permitted recoloring in a chosen
matching family**, using the two complementary color pairs. It counts as one
step regardless of how many individual bichromatic components change.

`experiment/swap-cost.cpp --layers` now performs a fresh synchronous search:

1. Enumerate **all 199,291** proper boundary colorings up to palette permutation.
2. Initialize layer zero with the **15,180** directly extendable classes only.
3. For each unresolved class, try all three color directions. A direction wins
   if every compatible matching admits some destination in the cumulative set
   from the **previous** layer.
4. Buffer all newly resolved classes; publish them together only after the entire
   layer has been scanned. They cannot be used to justify one another that round.
5. Stop when every target is reached (or a fixed point/time limit is reached).

No old ranks or old resolved-state list enter this search. Every class records
its first layer. This establishes the minimum guaranteed depth for this matching
recurrence: a class absent at layer k has no derivation of depth at most k using
that rule. It does not establish a lower bound on shortest paths in a particular
exterior, or on proofs retaining more exterior-connectivity information.

The fresh layered result agrees with the old cost analysis for **every one of
the 95,520 resolved boundary classes**, not just the aggregate histogram.
The 11,794 target classes have the following histogram (up to palette permutation):

| Steps | Targets | Steps | Targets | Steps | Targets |
|---:|---:|---:|---:|---:|---:|
| 0 | 3,322 | 13 | 176 | 26 | 311 |
| 1 | 634 | 14 | 159 | 27 | 291 |
| 2 | 682 | 15 | 192 | 28 | 261 |
| 3 | 361 | 16 | 216 | 29 | 199 |
| 4 | 284 | 17 | 167 | 30 | 157 |
| 5 | 306 | 18 | 215 | 31 | 117 |
| 6 | 244 | 19 | 240 | 32 | 52 |
| 7 | 241 | 20 | 255 | 33 | 43 |
| 8 | 215 | 21 | 289 | 34 | 28 |
| 9 | 167 | 22 | 366 | 35 | 8 |
| 10 | 163 | 23 | 352 | 36 | 2 |
| 11 | 203 | 24 | 357 | — | — |
| 12 | 179 | 25 | 340 | — | — |

Total 11,794; maximum 36; mean 10.716 steps including the direct cases.
No further improvement is possible within this unit-cost closure recurrence:
its original ranks were already breadth-first. This does not assert optimality
among arguments retaining more information about a fixed exterior.

## Reproduction and checks

```sh
make check-four-color-swap-cost
python3 prover/four-color/experiment/swap-cost-survey.py
```

The runner defaults to `--algorithm layered` and uses the local pinned reference catalog in
`build/four-color/reference/configurations.v`. Its output directory must be new;
use `--output build/four-color/cf219-cost-repeat` for a repeat. It writes:

- `targets.tsv`: one row per target boundary coloring and its cost;
- `cost.tsv`: all proper boundary classes, with a target-membership flag and
  first-reached layer (`-1` means not reached before this run stopped);
- `cost.json`: histograms, individual layer sizes, counters, timings,
  input/table hashes, and completion/fixed-point status;
- `bulk.csv` and `cost.log`: compact construction and convergence records.

The default output is `build/four-color/cf219-layered-cost/`.
The bulk program is invoked with `--initial`: it constructs only the two extension
sets and performs **zero Kempe rounds**. The cost tool receives direct-extension
seed words and target words, with no nonzero costs. Raw trace sets live in a temporary directory and are
removed. The subprocess address-space cap is 1.5 GiB; the default time allowance
is 120 seconds per computational phase. No kernel proof is generated here.

The seed-only cf219 run took **5.75 seconds** in total: 0.080 seconds for extension
sets, **4.86 seconds** for layered search, and the remainder for input conversion
and reporting. The search examined 161,419,713 matching cases and 913,447,735
recoloring candidates. These are host operations, not kernel steps. It stopped
when the last two targets entered layer 36; the other 103,771 classes are marked
unreached at that point, without asserting they can never be reached.

For comparison, `--algorithm ranked` retains the earlier analysis that starts
with known closure ranks and then optimizes destination costs. It took 0.50
seconds after 4.0 seconds of bulk discovery (6.7 seconds including conversions).
The layered run independently confirms its costs without those supplied ranks.

`tests/test-four-color-swap-cost.py` independently constructs boundary vertex
regions and explicitly enumerates recolored vertex words. Its costs agree with
the C++ trace/Gray-code implementation on the four-neighbor wheel, cf001 and
cf002. It tests seed-only layered search over the entire boundary universe,
including unreachable classes and invariance under reversed seed order. It
also checks the region/component correspondence on small triangulated
exterior disks. These are computational regressions, not the missing kernel
proof of the general exterior correspondence.

The optional `--algorithm ranked --cost components` analysis counts changed boundary regions,
modulo global palette renaming. Its preliminary cf219 maximum falls from 56 to
47 after cost relaxation. That was the earlier counting convention; it is not
the metric of the table above. The mathematical correspondence to vertex
component swaps remains a separate proof obligation. Ordinary family-mode
analysis does not depend on that additional correspondence.

## Extracted local derivations

`experiment/sample-derivations.py` extracts complete matching covers from the
measured cost table. The current cf219 examples are:

| Depth | Boundary word | Exterior matching cases | Shared recoloring choices |
|---:|---|---:|---:|
| 1 | `01023101320131` | 5 | 3 |
| 18 | `01203021212121` | 2 | 2 |
| 36 | `01213232130213` | 14 | 9 |

These are deliberately compact examples at low, middle and maximal depth, not
random samples from which to extrapolate total certificate size. Every matching
gets a cheapest resolved successor. The extractor then shares equal choices
and greedily covers all cases; it does not claim the smallest possible cover.

Boundary positions are numbered 0–13; edge e_i joins positions i and i+1 modulo
14. A move records an edge set S. Its matching condition is that every edge in S
is paired with another edge in S. Flip the selected color pairs on boundary
intervals delimited by S. The JSON also records the changed vertex positions,
raw resulting colors, the palette-normalized predecessor and its cost, and
the selected witness for **every** compatible matching.

Verification independently checks pairing closure and reconstructs the outcome
by a boundary scan. It checks successor minimality by enumerating vertex-region
recolorings, separately from the producer's chord-subset enumeration. All sample
sources admit contracted-interior fillings, and each cost-zero successor has an
explicit original-interior filling. Earlier nonzero-cost predecessors remain
named premises: these are three local derivations, not recursively expanded
proofs down to layer zero and not kernel certificates.

```sh
python3 prover/four-color/experiment/sample-derivations.py
make check-four-color-swap-cost
```

Witnesses: `build/four-color/cf219-derivation-samples.json`; compact printed moves:
`build/four-color/cf219-derivation-samples.log`. The regression includes the
four-neighbor example and rejects missing matching cases, incomplete chord
flips, and incorrect predecessor costs.

## Prioritizing smaller case splits

The user's case-splitting metric is distinct from depth. If the chosen division
into complementary color pairs has k connected runs **of each pair on the
boundary cycle**, there are 2k active transition edges and Catalan(k) noncrossing
matching cases. For k = 2, 3, 4, 5, 6, 7 these counts are 2, 5, 14, 42, 132, 429.
These runs can be connected together in the exterior; that unknown connectivity
is why the matching cases are needed.

`--algorithm segments` starts from the same direct-extension seeds. It repeatedly
publishes all currently possible derivations at the smallest available k,
then starts looking from the smallest k again. Predecessors must belong to an
earlier publication batch. Within that k, depth chooses among available color
directions. Larger splits are attempted only after the smaller ones are
exhausted. This minimizes the maximum permitted k needed to reach each state
under this rule; it does **not** minimize the total number of matching cases in
its dependency graph. In particular, a smaller split that becomes possible
later does not replace a state's first derivation.

Both modes now extract one predecessor per matching, restricted to earlier
batches. Extraction minimizes predecessor depth, with lexical boundary word as
a deterministic tie-break. The layered baseline selects the smallest available
k consistent with its optimal depth. `cost.cases.json` counts the resulting
**shared acyclic derivation**: each distinct non-seed arrangement's justification
is included once, even when several branches/targets use it. It also reports
cases minus derived nodes (extra branches), and distinct predecessor edges,
since several matching cases can have the same predecessor. This is more useful
than summing the local splits at the target roots alone. It is not a prediction
of kernel steps, and does not include proofs of the directly extendable seeds.

Measured cf219 comparison, covering all 11,794 target arrangements:

| Metric | Minimum-depth baseline | Smaller splits first |
|---|---:|---:|
| Distinct derived arrangements needed | 50,425 | 50,373 |
| Matching cases in their shared derivation | 2,921,037 | 1,885,787 |
| Extra branches (cases minus derived arrangements) | 2,870,612 | 1,835,414 |
| Distinct predecessor edges | 877,121 | 673,995 |
| Required nodes using 429-case splits | 924 | 8 |
| Maximum target depth | 36 | 229 |
| Mean target depth, including direct cases | 10.716 | 59.226 |
| End-to-end host analysis, seconds | 9.20 | 61.36 |

Matching cases decrease **35.44%**. Timings include witness extraction and came
from overlapping runs; they are indicative rather than an isolated performance
benchmark. Search itself took 6.07 / 59.32 seconds; extraction 2.22 / 1.06 seconds.
The priority search resolved 95,497 states before the final target, compared
with 95,520 in the baseline. Only the needed shared subgraphs appear above.

The same three sample roots illustrate why this is a heuristic:

| Arrangement | Baseline depth / total cases | Priority depth / total cases |
|---|---:|---:|
| `01023101320131` | 1 / 5 | 1 / 5 |
| `01203021212121` | 18 / 226,824 | 123 / 631,680 |
| `01213232130213` | 36 / 1,891,944 | 197 / 1,281,932 |

The middle sample gets worse. Its priority proof avoids all 429-case splits,
but needs enough additional prerequisites to outweigh that saving. Optimizing
maximum branching and optimizing total shared proof work are different tasks.
The 8 targets that require k = 7 really are unreachable using only k <= 6
within this matching closure, since that restricted closure is exhausted first.
This does not say each such target needs an independent 429-case argument in
an optimal shared proof.

Reproduce:

```sh
make check-four-color-swap-cost
python3 prover/four-color/experiment/swap-cost-survey.py --algorithm layered \
  --output build/four-color/cf219-layered-cases-repeat
python3 prover/four-color/experiment/swap-cost-survey.py --algorithm segments \
  --output build/four-color/cf219-segments-first-repeat
```

Reports: `build/four-color/cf219-{layered-cases,segments-first}/`, with a compact
comparison at `build/four-color/cf219-case-split-comparison.json`. Segment tables
add `segments`, `direction` (XOR color direction), and `maximum_segments`
(minimum global arity threshold). `rank` and the historical JSON `layers.depth`
field now mean **publication batch** in segment mode; `guaranteed_swaps` and
`histogram` still measure dependency depth. Case reports include all prepared
nodes separately from the subgraph needed by the targets, plus the three sample
roots and a deepest target.

The independent Python vertex-recoloring oracle checks the priority algorithm,
its batches/depths/thresholds, and the full shared case and predecessor counts
on wheel4, cf001, cf002, and a synthetic eight-position seed set. The previous
cf219 layered table is byte-identical after this instrumentation. These are host
checks; formal Kempe semantics and kernel certification remain outstanding.

### Matching cases versus a recoloring cover

To measure the cover without changing the preceding comparison's dependency
DAG, `swap-cost --case-report TABLE.tsv OUTPUT_PREFIX` re-extracts the exact
same per-matching predecessors, collects all edge-mask recolorings to each
selected predecessor, greedily covers the matching cases, and removes redundant
choices. One chosen recoloring can handle multiple matchings. This preserves
both the earlier proof depths and all dependencies. It is not an optimization
over alternative predecessor choices.

For the 50,373 derived arrangements needed by the smaller-splits-first cf219
proof (counting shared arrangements once):

| k | Catalan options per derivation | Derivations | Mean cover size | Cover range | Total cover choices |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 89 | 2.00 | 2 | 178 |
| 3 | 5 | 3,235 | 3.78 | 3–5 | 12,235 |
| 4 | 14 | 17,065 | 7.58 | 4–14 | 129,427 |
| 5 | 42 | 25,886 | 15.75 | 5–34 | 407,623 |
| 6 | 132 | 4,090 | 30.25 | 7–67 | 123,716 |
| 7 | 429 | 8 | 102.00 | 84–117 | 816 |

Total: **1,885,787 matching cases**, covered by **673,995 recoloring choices**.
In this extraction the cover size equals the number of distinct predecessors
for every derivation: one recoloring suffices for all cases assigned to that
predecessor. Thus this attains the lower bound when those predecessor
assignments are fixed, but different assignments may allow a smaller cover.
The minimum-depth baseline has 2,921,037 cases and 877,121 cover choices: the
smaller-splits strategy saves 35.44% of cases but 23.16% of cover choices.

The exact joint histogram (k, Catalan options, cover size, frequency) is in
`build/four-color/cf219-segments-first/cover-histogram.tsv`; reports including
sample-root histograms are `covered.cases.json` in both comparison directories.
The independent Python vertex-region oracle checks both cover sizes and their
histograms on the small regression examples. No kernel operations are performed.

```sh
build/four-color/swap-cost --case-report \
  build/four-color/cf219-segments-first/cost.tsv \
  build/four-color/cf219-segments-first/covered
```

## Interrupting a batch after each derivation

`--algorithm segments-single` now publishes **one** arrangement at a time.
There is one FIFO work queue per split arity. After every successful derivation,
new cheaper work preempts the current queue immediately. New work of the same
arity goes behind already pending work, preserving breadth-first worklist order
rather than repeatedly prioritizing small lexical words. Within a single
source/arity entry, choose the available direction with minimum depth.

An entry is keyed by (source boundary, arity), initially queued once and then
retested only when a newly published arrangement could be a predecessor. Failed
entries are dormant and queued duplicates are suppressed. Reverse notifications
use proper boundary recolorings: toggle an even subset of active transition
edges for each color direction. This includes every legal chord-union move
(which is reversible), plus harmless extra notifications. Arity is unchanged by
these flips and by palette normalization. Thus lower-arity candidates cannot be
missed when a new predecessor becomes available. Simultaneous notifications are
inserted in a deterministic order. This is an incremental worklist, not a claim
of breadth-first minimum proof depth.

cf219, same seeds and 11,794 targets, compared with the previous batch strategy:

| Metric | Whole batches | One publication, FIFO worklist |
|---|---:|---:|
| Needed derived arrangements | 50,373 | 54,038 |
| Matching cases in shared proof | 1,885,787 | 1,817,801 |
| Recoloring cover choices | 673,995 | 685,826 |
| Needed 429-case derivations | 8 | 8 |
| Maximum target depth | 229 | 462 |
| Host search seconds | 59.32 | 11.16 |
| End-to-end analysis seconds | 61.36 | 12.98 |

This saves 3.61% of matching cases but increases cover choices by 1.76%. The
requested scheduling is now implemented, but it is not an optimization of total
shared cover size. These timings are indicative; the older batch measurement
ran alongside the baseline. Cover extraction was run separately after both.

The worklist made 8,963,744 source/arity trials and 158,631,426 reverse-neighbor
visits; duplicate suppression limited enqueues to 9,017,954. Those are host
operations, not kernel steps. It published 80,382 non-seed states and changed
from a higher to a lower split arity between consecutive publications 16,071
times. For example, publication 1510 uses 14 cases and publication 1511 uses
5 cases. The arity-threshold histogram is unchanged: eight targets still cannot
be reached without a 429-case split under this matching inference rule.

An initial lexical worklist trial reached maximum depth 1,245 and needed
1,869,364 cases / 693,064 predecessor edges. It was replaced with FIFO ordering;
only its compact comparison statistics remain, not its intermediate tables.

Verification: the independent Python oracle uses explicit vertex-subset
recoloring to construct reverse notifications, without the producer's ternary
traces/Gray updates. It agrees on every publication rank, chosen arity/direction,
depth, threshold, and shared case/cover histogram on the small examples.
`--case-report` also successfully reads the full new table with publication
indices above 60,000. All 11,794 cf219 targets are resolved. This remains an
untrusted computational experiment, with no new kernel theorem or axiom.

```sh
make check-four-color-swap-cost
python3 prover/four-color/experiment/swap-cost-survey.py --algorithm segments-single
build/four-color/swap-cost --case-report \
  build/four-color/cf219-segments-single/cost.tsv \
  build/four-color/cf219-segments-single/covered
```

The default output for this mode is `build/four-color/cf219-segments-single/`;
choose a fresh `--output` on repeat runs. `rank` records individual publication
order; the historical `layers` array has one entry per publication. Reports
and exact cover histograms are in that directory, with a compact comparison in
`build/four-color/cf219-single-publication-summary.json`.
