# Source and root-filter cost audit

The 10% objective remains open. These bounded measurements do not establish
an unavoidable lower bound or a full-unavoidability cost. Ordinary axioms,
kernel, and implementations were untouched.

## All 633 graphs: checked costs (2026-11-24)

The complete catalog was processed, in catalog order, in 106 batches of at
most six graphs. Every batch passed both `check-solution` and the independent
C checker. Certificates and dumps were deleted immediately after checking.
There is no sampling or extrapolation in the two measured rows below.

| Workload | Generated calls | Exported steps | Uncompressed certificate bytes |
|---|---:|---:|---:|
| Existing structural validation plus graph encoding | 396,042,549 | 222,770,322 | 2,537,453,778 |
| Numeric construction transport, including final views | 35,157,726 | 32,152,078 | 427,439,429 |
| Coloring forecast from ReuseAndSize.md | not measured catalog-wide | 1.853–1.969 billion | 27.39–28.55 GB |

The two measured workloads are **not additive**: construction transport is a
candidate component of a replacement validator, and still lacks the semantic
H/Y invariant proof. The coloring row remains a forecast from ten complete
samples, not an all-catalog measurement or a bound. The historical target-DAG
SAT-only measurements are a different workload and are not used here.

The validator certificates cost 11.3–12.0% of forecast coloring steps, or
8.9–9.3% of forecast bytes. These measured certificates deliberately repeat
shared library preparation at the beginning of every bounded batch. Exact
generated-call attribution is:

| Structural work | Calls |
|---|---:|
| Fixed-schema preparation, including 106 cold starts | 308,669,957 |
| Structural evaluation | 59,361,393 |
| Graph encoding | 17,717,262 |
| Boolean preparation | 8,868,340 |
| Constant facts | 1,398,372 |
| Batch setup and conjunction assembly | 1,905 |

Excluding schema preparation leaves **87,372,592 generated calls**. This is an
exact partition of construction work, not an exported-step attribution. Do not
subtract generated preparation from exported steps. No exact certificate size
with a single shared library across all 633 graphs has been measured. Each
validator uses 182 proved interfaces and three fixed experimental assumptions;
the batch shares those assumptions, and adds no concrete graph facts.

Construction transport has a separate exact call partition:

| Transport work | Calls |
|---|---:|
| Fixed numeric recipes | 276,872 |
| Reusable numeric accessors | 1,965,790 |
| Reusable numeric patch laws | 19,139,478 |
| Reads | 2,996,632 |
| Updates | 4,961,897 |
| Final canonical table views | 945,716 |
| Separate test-claim closure | 4,870,917 |
| Export finalization | 424 |

An additional 2,429,168 declaration calls construct its input dumps and are
reported separately from the proof-generation total. Patch laws and accessors
are shared within batches; their repeated preparation is still included above.
The test closes every trace observation as a separate claim. An eventual
H/Y integration should consume the native facts directly instead of importing
this test-only conjunction, but that saving is not claimed here.

Generation took 371.7 wall / 370.2 CPU seconds for validation and 50.9 wall /
50.6 CPU seconds for transport, summed over the bounded subprocesses. These
exclude host input construction and checking. Every subprocess had 20 seconds,
1 GiB address space, 32 MiB per output file and 6M generated calls as limits.
The largest certificate was 27,917,270 bytes; cumulative child peak RSS was
392,468 KiB. Maximum final theorem-space ranges were 595,630 (validation) and
370,090 (transport); these are not peak live-slot counts. Workspace remained
2.6 GB. Only the small report, hashes and per-graph counters are retained.

Report: `build/four-color/all-graphs-cost-20261124/summary.json`.
Reproduce with a fresh output directory:

```sh
python3 prover/four-color/experiment/graph-cost-survey.py --batch-size 6 \
  --output build/four-color/all-graphs-cost-next
```

This measures graph validation/encoding, not the full degree-dependent
unavoidability replay. It therefore does not settle the 10% target for *all*
non-coloring work. Historical all-graph reports with more admitted background
are not comparable optimization baselines for the current validator.

## Balanced catalog and rejected coordinate certificates (2026-11-24)

The root-independent coordinate experiment was implemented against the exact
old count-equivalence consumer, then removed. Its predicate universally
quantified observations satisfying one coordinate interval; fixed constructor
schemas built the filtered-table fact, and one root read transported it to
the original state. All complete certificates passed both checkers.

| Complete certificate | One root: exported | Two roots: exported |
|---|---:|---:|
| Control | 1,484,953 | 2,112,869 |
| Sequential coordinate passes | 1,487,324 | 2,118,700 |
| Single-pass subtree certificates | 1,485,151 | 2,113,067 |

Sequential passes change the residual table shape, obstructing reuse of later
passes. Only two facts were reused across the two roots. Preserving the
original tree and using a coordinate certificate only where it covered all
subtree removals nearly removed the regression, but gave no net saving.
Definitions, schemas, generator and test for both candidates were removed.
Reports: `coordinate-filter-passes.json`, `coordinate-filter-subtrees.json`.
Do not retry this as an untested separator interface.

A bounded host census instead examines sharing by **individual site**, rather
than complete model. For the first eight degree-seven hubcaps, 46 bounds use
56 site occurrences but only seven distinct site tables, each used eight
times. All 56 site/root combinations are distinct. A balanced tree preserving
row order needs 800 joins and 669 band-zero uses, with 305 distinct proposed
separators. A static spatial partition was worse: 943 joins, 784 band-zero
uses and 317 distinct separators. These are proposed operations, **not kernel
steps**, and exclude preparation and transport. The pilot deliberately retains
occurrence IDs for repeated rules. Reproduce in under the usual 20s/1GiB caps:

```
python3 prover/four-color/experiment/analyze-root-filter-sharing.py \
  build/four-color/degree7-archive/presentation.gz --caps 8
```

The inspection found that the fixed catalog itself is a cons spine, despite
the balanced input-table machinery. The retained refactor builds its balanced
tree once, proves equality with the **unchanged original literal**, and
transports symmetrization through that kernel equality. Constructor mapping
then preserves the tree in source/target extraction. It is not a new ordering
or a host-side identification. Both copies of the intentionally duplicated
rule remain. Three fixed experimental list schemas (concat empty on either
side and concat cons) support the conversion; their ordinary-library proofs
remain deferred. No per-instance assumption is added.

Empty concat outputs are normalized with those same checked identities, so
balanced filtering does not leave trees of empty lists in the scalar consumer.
The default is enabled only with constructor catalog extraction;
`UM4CT_BALANCED_CATALOG=0` restores the cons comparison.

| Complete fixture | Generated | Exported | Bytes | Slots |
|---|---:|---:|---:|---:|
| One root, original catalog | 2,242,336 | 1,484,953 | 16,594,691 | 734,647 |
| One root, balanced catalog | 2,241,714 | 1,484,614 | 16,589,552 | 732,667 |
| Two roots, original catalog | 2,895,081 | 2,112,869 | 29,221,958 | 1,360,602 |
| Two roots, balanced catalog | 2,890,529 | 2,108,287 | 29,163,659 | 1,354,154 |

The one-time equality preparation costs 2,530 calls. The reported
`catalog-balance-consumer` includes the entire symmetrization of the tree;
it is **not** the transport cost alone. Root pruning itself slightly rises:
24,950→25,142 calls on one root, 44,252→44,332 on two. Benefits come from
the complete extraction/consumer chain, not a claimed improvement in every
phase. Loaded-machine generation times were approximately 2.04→2.13s and
3.55→3.62s; there is no demonstrated time improvement. The refactor is retained
for checked tree structure and smaller certificates, not as a profound saving.

`make check-four-color-balanced-catalog` compares both modes, verifies fresh
evaluator reuse and the original indexed catalog folds, and rejects a false
stronger bound. Every successful proof passes both checkers; temporary dumps
and proofs are deleted. A constructor failure exposed a non-RAII scope in
`GuardedScalar`: scope unwinding is now automatic, preserving the original
exception instead of masking it with a LIFO assertion. No ordinary axioms,
kernel or independent implementation were changed.

The broader bounded `check-four-color-signed-counts` and
`check-four-color-guarded-scalar` targets also pass with the default, including
empty-target/source-credit, interval-query, coordinate-cover and rejection
cases. Logs: `build/four-color/balanced-catalog-{signed,guarded}-test.log`.
The workspace remains 2.6 GB. No full degree or catalog replay was run.

## Euler from certified cardinalities (2026-11-24)

This changes the proof obligation instead of optimizing its three counting
loops. The new defined checker retains every old indexed/sparse condition
except the Euler equality. It substitutes

```
n + 2*r + 6 = 6*v
n = length(edge); r = length(ring); v = length(representatives)
```

One fixed experimental schema, `euler-cardinality`, derives the **original**
indexed checker from this new checker. Its mathematical proof is deferred;
there are no per-graph assumptions. The ordinary definitions introduce no
assumptions. The old consumer, including its original Euler equality, remains
the conclusion used by source and final assembly.

The intended proof of the schema uses retained hypotheses:

1. Checked orbit tables partition the darts into finite node and face cycles.
2. Ring successor closure and the one-entry-per-face condition make the ring
   a distinct, nonempty complete node cycle. In particular a repeated ring
   entry would violate that intersection count.
3. Every node cycle outside the ring has length three, hence
   `n = 3*(N-1)+r`, where N is the number of node cycles.
4. The edge permutation is a fixed-point-free involution, so `n=2*E`.
5. Face labels and representative checks give `F=v`.
6. Substitution in the scalar equality gives `N+F+E=n+2`, the old Euler test.

This is not assuming planarity in order to prove Euler. The orbit, ring,
degree and representative facts are independently checked before applying the
fixed implication. Invalid replacement-check results are rejected explicitly;
they cannot fall back recursively to the original checker.

The native indexed/source path enables this by default;
`UM4CT_CARDINAL_EULER=0` retains the previous comparison. The existing
orbit-count optimization is enabled identically in both measurements.

| Complete fixture | Generated calls | Exported steps | Certificate bytes |
|---|---:|---:|---:|
| One root, counting Euler | 2,250,905 | 1,494,644 | 16,724,669 |
| One root, cardinality Euler | 2,242,336 | 1,484,953 | 16,594,691 |
| Two roots, counting Euler | 2,922,052 | 2,140,798 | 29,650,116 |
| Two roots, cardinality Euler | 2,895,081 | 2,112,869 | 29,221,958 |

Source structural calls fall 304,121→294,614 (five graphs), and
845,976→817,737 (seventeen graphs). Euler row evaluations fall 1,278→0
and 4,056→0. The old passes warmed some later lookups, so quiz-local work
increases slightly; complete totals above include that. Slots fall
741,995→734,647 and 1,383,484→1,360,602. This is a useful removal of a
redundant obligation, but only 9,691/27,929 exported steps saved. It does not
resolve repeated root filtering or establish the overall cost target.

`make check-four-color-cardinal-euler` checks both certificates independently
with both checkers, including a fresh evaluator and cf001/cf110/cf328. It also
rejects extra representatives, repeated ring darts and invalid face positions
with both implementations. These negative tests cover retained conditions;
they do not replace the deferred mathematical proof of the implication.
The default policy matches the explicit candidate's calls, steps and bytes.
Small reports remain in `build/four-color/cardinal-euler-regression.json`;
temporary certificates and dumps are removed. Every subprocess is bounded.

## Reusing checked orbit partitions (2026-11-24)

The indexed orbit checker already proves a finite partition, with a position
for each dart. It was subsequently scanning those same cycles to count
occurrences. The new default `orbit-count` interface reuses that certificate.
`UM4CT_ORBIT_COUNTS=0` selects the old implementation. The default enables this
only on the lightweight source-checking path, without the full sorting library.
`=1` can force it for comparisons. The standalone sorted encodings already
have cheaper count queries: forcing the new adapter adds up to 984 exported
steps on cf110 and has mixed smaller effects on cf001/cf328. It therefore does
not replace their existing path. All nine forced graph/sorting combinations
and their raw diagnostic export passed both checkers; report
`build/four-color/orbit-count-sorted-optin.json`.

For data `D=(permutation,(cycles,positions))`, let `n=length(permutation)`.
The **one fixed experimental mathematical lemma** says that, when
`structureOrbitTableCheck(D)` and `d<n` hold,

```
count(cycles[d], x) = if x<n && head(cycles[x])=head(cycles[d]) then 1 else 0
```

Its total equation retains the original count outside the stated hypotheses.
The implementation uses natural successor of zero for 1, without identifying
that numeral with a Boolean by host code. The mathematical proof of this new
global lemma remains deferred. No per-graph lemma is admitted and ordinary
axioms are unchanged.

Why the contract is valid: each checked transition advances the recorded
position modulo the unchanged cycle length, and the value at that position
is the current dart. Iterating through a full cycle therefore visits every
position, with no duplicate dart, and every entry stays in the permutation's
domain. Cycles with a common head coincide. This argument needs neither
sorting nor graph planarity.

The generator establishes both orbit-table checks before the remaining graph
checks. It records a representative witness per concrete cycle. Every count
application substitutes the fixed law using the actual checked table, bounded
representative, and indexed readbacks; the host map only proposes the witness.
The full original graph conclusion remains the consumer. Table checks are
reused later by the original checker, not established a second time.

Same binary, same fixtures, all preparation and independent checking included:

| Metric | Control: one root | Orbit counts: one root | Control: two roots | Orbit counts: two roots |
|---|---:|---:|---:|---:|
| Generated calls | 2,270,592 | 2,250,905 | 2,952,882 | 2,922,052 |
| Exported steps | 1,517,206 | 1,494,644 | 2,174,791 | 2,140,798 |
| Certificate bytes | 17,032,773 | 16,724,669 | 30,096,096 | 29,650,116 |
| Source structural calls | 324,034 | 304,121 | 877,218 | 845,976 |
| Slots | 761,343 | 741,995 | 1,414,526 | 1,383,484 |
| Generation seconds | 2.10 | 2.05 | 3.54 | 3.47 |

The one-root fixture checks five source graphs; the two-root fixture checks
seventeen. In the first, ring-row work drops 44,890→23,982 calls. There are
177 distinct registered cycles and 526 actual queries taking 13,403 calls.
In the second, 544 cycles support 1,693 queries taking 39,092 calls.
The reported `prepare_calls` (91,752 / 247,303) include **the existing orbit
validation and early table views**; they are part of source structural cost,
not an extra preparation category to add to the totals.

`make check-four-color-orbit-counts` checks both fixtures, fresh-evaluator
continuation, and a raw diagnostic certificate comparing shortcuts with the
original constructor counter, including explicit out-of-domain queries.
The final raw comparison checks 552 shortcut results and replays all 2,285,311
generated certificate steps, including diagnostics that a pruned export would
discard. Its temporary gzip stream is 14,182,624 bytes.
Both independent checkers read the raw diagnostic stream. Invalid node and
face position certificates are rejected before the shortcut is enabled.
Artifacts are temporary; the compact report is
`build/four-color/orbit-count-regression.json`. These savings do not establish
the full-catalog 10% objective.

### Rejected constructor-only intersection trial

Separating the seven existing constructor intersection laws from the sorting
library did not help the one-root fixture: 2,326,092 generated calls,
1,529,469 exported steps, 17,220,521 bytes, and 324,850 source structural calls.
That is 816 more evaluation calls and 12,263 more exported steps than the
control. The prototype was removed. Directly traversing a list does not itself
remove repeated membership checks. Report:
`build/four-color/constructor-intersection-rejected.json`.

## Shared table lengths (2026-11-24)

The extraction path previously reused table views for lookups but still counted
the length of each concrete table recursively. It now proves

```
n = length(tableShape_n(X))
```

once per size, using the existing length/concat/singleton equations. The native
application theorem is instantiated through the checked equation relating the
table shape to the actual list. Each concrete length application needs two
kernel calls (the constant value and one substitution). No integer or host
length is accepted as proof. No new mathematical definition, axiom or admitted
schema was added; the generic theorem and every view are kernel derivations.

Canonical balanced tables of size at least two prepare their view early, on
their first length query. Indexed reads subsequently reuse exactly that view.
Empty, singleton, open and noncanonical lists retain their previous handling.
The templates have owned theorem slots; concrete views use the existing cache
lifetime rules. Default is enabled; `UM4CT_TABLE_LENGTHS=0` selects the old
path. `lazy` reuses only already-present views; a numeric value >=2 sets an
eager-size threshold for controlled experiments (`1` means the default 2).

Complete cap6/b4, with all preparation and both checkers:

| Metric | Old length handling | Shared lengths |
|---|---:|---:|
| Generated calls | 2,303,750 | 2,270,592 |
| Exported steps | 1,550,362 | 1,517,206 |
| Bytes | 17,435,449 | 17,032,773 |
| Source structural calls (five graphs) | 356,687 | 324,034 |
| Evaluation calls | 545,948 | 512,790 |
| Shared schema preparation | 1,714,832 | 1,714,832 |
| Slots | 794,510 | 761,343 |

The 64-element threshold initially saved 27,067 exported steps. Extending the
same interface to all canonical tables saves 33,156; it is not an assumed
asymptotic saving. The exact default certificate has the same SHA256 as the
explicit threshold-2 candidate. Reports: `table-length-{control,64,all,default}.json`.

The final table-phase profile separates the components:

| Work | Events | Calls |
|---|---:|---:|
| Generic shape definitions | 17 | 475 |
| Generic length proofs | 17 | 2,811 |
| Concrete table/view construction | 531 | 48,806 |
| Concrete length applications | 531 | 1,062 |
| Existing-view lookup reuse | 6,696 | 0 |
| Concrete indexed-read applications | 6,696 | 12,966 |

View construction is shared with reads, not free; these figures are already
included in the complete totals. Other lookup preparation, such as bulk reader
proofs, remains separate. The archive probe now retains this compact phase
summary in addition to the semantic consumer profile.

Two complete distinct roots improve 3,051,912→2,952,882 generated calls,
2,273,811→2,174,791 exported steps, 31,361,440→30,096,096 bytes, and
1,513,570→1,414,526 slots. Fresh-evaluator continuation improves
886,375→814,718 generated calls; its export includes required earlier facts,
so it is not an independent per-root cost.

Validation (`make check-four-color-table-lengths`): cf001/cf110/cf328 with
the old permutation interface, structural rearrangement and indexed containment;
all nine exports improve. Raw diagnostic replay checks every step, including
empty, unequal and uneven lists, repeated values, malformed index witnesses,
range endpoints and cache reuse. The catalog regression covers two roots,
fresh-evaluator reuse, comparison with the original indexed folds and rejection
of a false strengthened bound. All positive certificates pass both checkers.
Reports: `table-length-structure.json`, `table-length-catalog.json`.
The raw diagnostic certificate (2,362,402 steps) was compressed while streaming
and removed after checking. Workspace remains approximately 2.6 GB.

Remaining cost is not explained away as necessary: the single-bound profile
still has roughly 95k own calls in indexed dart rows, 78k in the surrounding
base checker and 45k in ring rows. These are semantic structural checks, beyond
table extraction. H/Y/R invariant-preserving construction could avoid some
checks, but it is not yet implemented or costed and must prove agreement with
the exact numbered source map. No full non-color 10% claim follows from these
bounded results.

## Constructor catalog extraction (2026-11-24)

The semantic lazy-box path now traverses the catalog constructors directly
for symmetrization, source/target selection and aligned table mapping. It no
longer obtains each row by indexing the entire catalog. Empty, cons and concat
interfaces preserve order and multiplicity; selected rows are constructed
directly with cons, without singleton/concatenation adapters. Subtrees use the
existing evaluator cache and catalog readback store. No unbounded new cache.

These are **12 fixed experimental constructor schemas** (four operations,
three constructors), not concrete catalog assumptions. Their mathematical
proofs are deferred with the existing global computational interfaces.
The experiment's admission count rises 165 → 177. No ordinary axioms changed.
`UM4CT_INDEXED_CATALOG=1` selects the old indexed implementation for comparison.

Same degree-7 cap6/b4 input, flags and full cold preparation, both checkers:

| Metric | Indexed | Constructors |
|---|---:|---:|
| Source-table phase, generated | 109,451 | 66,237 |
| Target-table phase, generated | 28,232 | 24,248 |
| Total generated | 2,339,131 | 2,303,750 |
| Exported steps | 1,586,273 | 1,550,362 |
| Certificate bytes | 17,872,931 | 17,435,449 |
| Theorem slots | 828,229 | 794,510 |
| Generation seconds (loaded machine) | 2.220 | 2.129 |
| Peak RSS, KiB | 318,440 | 315,304 |

The two table phases fall 34.3%, but the full export falls only 2.3%. Changes
of constructor shape increase the map-root phase from 391,637 to 400,754;
the complete totals above include this regression. This is not completion
of the structural-cost redesign or evidence for the full-catalog 10% target.

Additional counters distinguish the work inside table preparation:

| Native consumer | Calls | Scope |
|---|---:|---|
| `catalog-sym` | 62,497 | Symmetrize fixed catalog once |
| `catalog-source` | 1,645 | Select source rules for this degree |
| `catalog-target` | 21,104 | Select target rules, including converse construction |
| `catalog-table` | 5,105 | Four mappings for the two sites |

These are nested within the table phases, not additional costs to sum with
them. They show that most remaining table preparation is shared catalog
transformation, rather than per-bound entry extraction.

Distinct cap6/b4 and cap0/b4 together: 3,086,360 → 3,051,912 generated;
2,308,554 → 2,273,811 exported; 31,849,824 → 31,361,440 bytes;
1,546,101 → 1,513,570 slots. Symmetrization runs once. A fresh evaluator for
cap0/b4 reusing cap6/b4's recorded facts spends 115 source-table calls and
15 target-table calls, with no repeated symmetrization. Its exported proof
still includes required earlier dependencies; 130 is an application cost,
not the size of a self-contained certificate.

Validation: `make check-four-color-catalog-extraction` compares single and
two-root costs, checks fresh-evaluator reuse, compares the constructor outputs
against original indexed folds on empty/duplicate/concatenated inputs, and
rejects a strengthened false bound. Every positive certificate passes both
checkers. `UM4CT_VERIFY_CATALOG=1` enables the indexed-reference diagnostics;
they are not part of the measured optimized proof. The existing signed-count
regressions also pass with the new default. Reports:
`build/four-color/catalog-extraction-{regression,signed}.json`.
All subprocesses retain the 20s/1GiB/32MiB/6M-call limits; temporary dumps and
certificates are deleted. No degree/catalog replay was launched.

A separate early hub-range test before converse construction was measured
and removed: it added 337 generated / 411 exported steps to the retained
single-root result. Do not keep parallel implementations of that test.

Next cost target: the source structural checks, separating certified data
access from the actual graph predicates. The 392k/401k map-root figure must
not be described as mere table extraction or multiplied by all local bounds:
it includes five source graph checks reused by other placements and roots.

## Structural rearrangement experiment (2026-11-24)

`UM4CT_REARRANGED_VIEWS=1` is an opt-in alternative to permutation arrays.
`listCountSame(A,B)` is defined as equality of occurrence counts for every
object. A stable partition of a concat tree is justified by fixed count
preservation laws, then its two halves are sorted and assembled. Identical
subtrees need no conversion. Every nonidentity relation retained in the cache
has an actual kernel proof with its endpoints checked. Host comparisons only
propose the rearrangement; existing sorted-summary proofs still justify query
pruning. Duplicate multiplicities are preserved.

This adds eleven **fixed experimental admissions**: reflexivity, six partition
shapes, recursive assembly, count transport, and both intersection transports.
They are elementary global statements, but their mathematical proofs remain
deferred. The old permutation-schema preparation is omitted in this mode.
Therefore the large cold saving below includes changing the shared mathematical
interface, not just reducing applications of the same proven library.

Complete standalone structural certificates, both checkers:

| Graph | Old / new generated | Old / new exported | Old / new bytes |
|---|---:|---:|---:|
| cf001 | 2,923,126 / 2,138,642 | 1,224,742 / 722,921 | 12,373,888 / 7,274,142 |
| cf110 | 2,999,451 / 2,217,350 | 1,635,904 / 1,142,837 | 16,576,273 / 11,563,809 |
| cf328 | 2,960,621 / 2,176,825 | 1,598,183 / 1,100,710 | 16,180,740 / 11,123,963 |

Sorting preparation falls 4,058→2,880 / 9,264→7,916 / 7,281→5,341 calls,
but total instance evaluation rises 44,519→44,958 / 118,678→121,736 /
81,010→82,368. The resulting tree shapes differ and affect subsequent queries.
Most savings come from shared preparation (roughly 2.87M→2.08M generated),
which is paid once, not once per graph. Generation times were 1.82→1.42s,
1.90→1.51s and 1.85→1.48s on the loaded machine. Slots fell about 75k per run.
Report: `build/four-color/rearrangement-regression.json`.

Full sorted-query handling is **not enabled by default** for guarded bounds.
On the same cap6/b4 fixture with constructor catalog extraction:

| Mode | Generated | Exported | Bytes | Structural calls (5 graphs) |
|---|---:|---:|---:|---:|
| Default, without full sorted library | 2,303,750 | 1,550,362 | 17,435,449 | 356,687 |
| `UM4CT_SORTED_INDEX_COUNTS=1` | 3,575,302 | 2,078,326 | 23,984,625 | 329,232 |
| Above + rearranged views | 2,796,252 | 1,583,901 | 17,916,680 | 332,642 |

Reports: `structural-sorted-control.json`, `structural-rearranged-first.json`.
Do not turn the library on by default based on these results. The new route
improves the old sorted route but does not beat the default cold certificate.
No full-catalog cost or 10% goal attainment has been established.

`make check-four-color-rearrangement` runs the three complete comparisons and
a raw diagnostic replay including numeric/edge/name keys, empty and repeated
values, both intersection directions, irregular concat and cons trees, cached
queries and range endpoints. All 2,360,325 raw steps pass both checkers. The
raw proof is streamed into gzip (14,030,165 bytes), then deleted; all subprocesses
retain the 20s/1GiB limits. Two development retries hit the file limit and a
FIFO-reader timeout, respectively; neither was a proof failure. The runner
uses stdin redirection for gzip because filename input treated the FIFO as an
empty file in this environment.

### Indexed containment alternative (implemented, opt-in)

Let E = enumerate(l). Its pairs are distinct even when l has repeated values.
If E is contained in ll and length(ll)=length(l), then ll contains every E
entry exactly once and no extra entries. Mapping second projection therefore
preserves the multiplicity of every original value. This direction needs no
additional uniqueness check. The converse inclusion alone is insufficient:
[(0,a),(0,a)] is included in [(0,a),(1,b)] and has equal length.

`UM4CT_INDEXED_COVER=1` defines `indexedCover((offset,list),tags)` as the
universal assertion that each `(toNat(offset)+i,list[i])` occurs in tags, for
i below the list length. `indexedValues(tags)` maps the second projection.
The native proof folds over the original concat tree, using cached lengths
and offsets, then uses the equal-length condition to conclude `listCountSame`.
No separate original enumeration list is constructed. The tagged list has a
single shared table view, and containment uses its prepared readbacks. We do
not generate unused concrete indexed-access conclusions for every tag.

There are again eleven fixed experimental schemas: three cover constructor
laws, three projection-map constructor laws, the finite containment/length
theorem, reflexivity and three count/intersection transports. Mathematical
proofs of these generic facts are deferred. No concrete rearrangement is
admitted. This mode takes precedence over `UM4CT_REARRANGED_VIEWS` if both
are set.

Measured sorting preparation includes tagging, the shared view, coverage,
length, projection mapping and consumer transport preparation:

| Graph | Old permutation arrays | Structural partitions | Indexed containment |
|---|---:|---:|---:|
| cf001 | 4,058 | 2,880 | 4,784 |
| cf110 | 9,264 | 7,916 | 11,752 |
| cf328 | 7,281 | 5,341 | 8,839 |

Full indexed-containment results:

| Graph | Generated | Exported | Bytes | Instance evaluation |
|---|---:|---:|---:|---:|
| cf001 | 2,139,494 | 724,867 | 7,294,501 | 46,478 |
| cf110 | 2,218,859 | 1,146,402 | 11,601,658 | 123,873 |
| cf328 | 2,178,964 | 1,107,383 | 11,192,771 | 84,929 |

This implementation does not outperform structural partitions on the measured
small lists. It is retained as an opt-in, reusable finite containment interface,
not enabled as a cost improvement. Earlier eager concrete lookups added 85,
201 and 150 generated calls respectively, all discarded by export; removing
them avoids unnecessary work but does not change exported step counts.
See `indexed-cover-preindexed.json` and `rearrangement-regression.json`.
Existing permutation-array validation already checks just one inverse equation
per row, not two.

The complete cap6/b4 guarded bound with full sorted queries and indexed
containment also passes both checkers: 2,805,048 generated, 1,596,691 exported,
18,073,413 bytes, 829,044 slots, 2.76s. Structural work on its five source
graphs costs 342,060 calls. Report: `structural-indexed-cover.json`. This is
worse than both the structural-partition alternative and the default cold
bound certificate; no full-catalog improvement is inferred.

Raw diagnostics additionally prove rejection of a missing occurrence, repeated
tag, wrong value, wrong index and length mismatch; test valid repeated values,
shifted offsets and empty lists. All 2,366,198 raw steps pass both checkers
(14,074,511 compressed bytes, deleted afterwards). They exposed a latent
ground-evaluator bug: construction of generic membership shapes marked open
constructor terms as closed data. The fast path now requires both arguments
to be literal data; open shapes remain available for recipes. Old control
costs are unchanged. Ordinary kernel/axiom/implementation files were untouched.
The constructor-catalog regression also passes after this cache fix, including
distinct roots, fresh-evaluator reuse, indexed reference folds and false-bound
rejection. Temporary certificates are removed; workspace remains about 2.6 GB.

## What the source check costs

The complete degree-7 cap-6/bound-4 fixture checks five source graphs. Its
352,291 structural calls include these disjoint named consumer costs:

| Consumer | Invocations | Calls |
|---|---:|---:|
| Indexed dart row | 426 | 116,189 |
| Enclosing indexed graph check | 5 | 73,781 |
| Ring row | 57 | 43,404 |
| Orbit-position row | 852 | 29,924 |

These are source preparation, shared by subsequent placements and roots;
they must not be multiplied by the number of charge bounds. The hot count
work still has avoidable conversion costs. In a fresh evaluator reusing the
same source/model theorems, the measured root pruning costs 13,740 calls;
count tally costs 4,945. Boolean preparation accounts for another 30,591,
once per evaluator rather than once per bound.

Report: `build/four-color/source-redesign-before.json`.

## Retained bounded experiments

`UM4CT_FACE_RADIUS=1` gives the radius expression explicit face/witness
arguments, rather than the original dart argument. Repeated darts can reuse
the whole face test. The definition layer supplies the factored expression;
the prover derives its equality with the exact original expression by kernel
substitution before installing it. An endpoint mismatch fails. No assumption
is added, and the original indexed checker is unchanged. The generic factoring
mechanism is limited to explicitly supplied, kernel-checked decompositions.

`UM4CT_FUSED_PRUNING=1` uses one additional fixed experimental mathematical
schema. It combines a padded interval-separation witness and a tail count
equivalence directly into a count equivalence after dropping the head. This
avoids constructing and consuming a singleton upper-bound proposition. Its
mathematical proof is deferred; it is graph-independent and contains no
instance data. All individual witnesses and applications are kernel proofs.

Same cap-6/b4 challenge semantics and resource limits, all preparation counted:

| Variant | Generated calls | Exported steps | Bytes |
|---|---:|---:|---:|
| Control with alignment reader | 2,346,091 | 1,593,354 | 17,937,939 |
| Face radius factoring | 2,341,894 | 1,589,082 | 17,899,661 |
| Factoring + fused pruning | 2,339,131 | 1,586,273 | 17,872,931 |

Both checkers accept each complete certificate. These are modest savings,
not attainment of the redesign goal. Options remain explicit experiments.

`tests/test-four-color-source-factoring.py` checks cf001, cf110 and cf328 with
factoring disabled/enabled, compares the admitted inventories byte-for-byte,
checks each positive certificate twice, and rejects an invalid interior
radius witness. Signed-count regressions additionally test source selection,
branch credit, empty targets, fresh-evaluator reuse, and invalid stronger bounds.
Reports: `source-factoring-regression.json`, `source-radius-regression.json`,
`fused-pruning-regression.json`, `source-pruning-final.json` in `build/four-color`.
Each subprocess is bounded to 20s, 1GiB RAM and 32MiB per artifact; the proof
generator is limited to 6M calls. Temporary proofs and dumps are deleted.

## Rejected specialization

Specializing the fused rule to each fixed head, coordinate and tail while
leaving state/residual free produced 2,392,715 generated / 1,604,078 exported /
18,092,329 bytes. Preparation outweighed application savings: an extra 53,584
generated and 17,805 exported steps. The dynamic specialization API and cache
were removed, not left as a fallback. Report: `specialized-pruning-first.json`.
This is another reason to change the count-proof representation instead of
adding caches around generic instantiation. It is not a lower bound.

## Rejected native masked-count experiment

The complete root-filter consumer was implemented and checked in several
forms: symbolic sum views shared across evaluators, then native masked-count
equations without those views, and finally fused row removal. All used defined
masked counts, fixed graph-independent experimental schemas and actual kernel
geometry witnesses. No instance fact was admitted. Each complete candidate was
accepted by both checkers.

The first version was worse. Shared views reduced repeat root filtering from
13,740 to 8,709 calls, but its complete cold export grew. The view-free version
removed that adapter; padded range reads removed redundant bounds checks;
fused row removal removed the intermediate zero-bit/zero-sum facts. The final
two-root result still did not improve the certificate:

| Degree-7 cap6/b4 + cap0/b4 | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Existing fused filter | 3,086,360 | 2,308,554 | 31,849,824 |
| Native masked count, fused removal | 3,086,847 | 2,309,050 | 31,859,645 |

Reports: `filter-control-two-roots.json`, `masked-filter-fused-two.json` in
`build/four-color`. The experimental definitions, schemas, backend, symbolic
ground-evaluator API and Makefile entries were **removed**, not made a second
permanent backend. A restored control replay has exactly the original proof
SHA256 and passed both checkers (`filter-control-routed.json`).

A second trial selected the direction of interval separation explicitly. An
inlined condition was worse because it lost sharing of equal interval pairs.
Factoring the condition into a binary function restored sharing, but saved only
32 exported steps while generating 18 extra calls and adding two fixed schemas.
That trial was removed too (`oriented-shared-two.json`). General disjointness
already shares its results; eliminating its Boolean branches is not a major
remaining opportunity.

These are failed optimizations, not a lower bound. Do not repeat either trial
without changing the actual computational work, and do not present their warm
application savings as complete certificate savings.

## Shared cyclic-position checks (2026-11-24)

The indexed orbit row now factors its position bound and wrapped-successor
test into `structureOrbitPosition((k,next),length)`. All cycles of the same
length reuse these facts. `structureOrbitPositionRow` combines the result with
the three remaining tests; a once-proved Boolean permutation connects it to
the exact old `structureOrbitRow`. There are **no new admitted schemas**.
The factorization interface validates the actual kernel equation before use;
no expression is identified by a host claim. `UM4CT_ORBIT_POSITIONS=0` selects
the previous compiler; the factored version is the default.

| Complete fixture | Old generated | New generated | Old exported | New exported | New bytes |
|---|---:|---:|---:|---:|---:|
| One root, five graphs | 2,241,714 | 2,240,250 | 1,484,614 | 1,482,195 | 16,594,137 |
| Two roots, seventeen graphs | 2,890,529 | 2,876,092 | 2,108,287 | 2,092,776 | 28,932,643 |

One-root bytes increase by 4,585 despite fewer steps; two-root bytes fall by
231,016. This is retained for shared cyclic arithmetic, not presented as a
large total saving. Whole source checking drops from 818,075 to 800,188 calls
on two roots. The 2,704 orbit rows now use only 79 distinct grouped position
evaluations. Their combined owner cost drops from 159,903 to 142,020; the
86,820-call table-wrapper cost is unchanged. Slots fall 1,354,154→1,339,277.
Generation in one comparison was 3.77→3.66 seconds; memory stayed about 480 MiB.

`make check-four-color-orbit-positions` compares both complete fixtures,
checks the default, a fresh evaluator importing the first result, and standalone
cf001/cf110/cf328; all positive proofs pass both checkers. Twelve corrupt
node/face position witnesses are rejected. Each subprocess remains capped at
20 seconds / 1 GiB / 32 MiB per artifact / 6M calls. The small report is
`orbit-positions-regression.json`; generated proof/dump files are removed.

### Cycle-level consumer contract (trial rejected below)

Do not keep optimizing the 79 small arithmetic evaluations. The remaining
cost is connecting every dart to the permutation/orbit/position tables. Test
a cycle-cover certificate with this fixed contract, rather than a different
Boolean encoding of the same row:

- Input: permutation P, orbit table O, position table Q, proposed list C of
  complete cycles; all three tables have length n.
- Cycle heads in C are strictly increasing; cycles are nonempty, and the sum
  of their lengths is n.
- For every cycle c and index k, with d=c[k], check d<n,
  P[d]=c[(k+1) mod length(c)], O[d]=c, Q[d]=k.
- Fixed mathematical conclusion: the existing `structureOrbitTableCheck`
  holds for (P,(O,Q)).

Why coverage follows: Q prevents duplicate darts within one cycle; O prevents
overlap between distinct cycles, and strictly ordered heads prevent listing
the same cycle twice. Thus n distinct bounded entries cover the n-element
domain. No additional explicit permutation witness is required. This finite
counting argument is the single deferred mathematical interface; concrete
lookups, lengths and ordering still require kernel proofs. Do not accept a
host-selected list of cycles as coverage evidence. First check the contract
on empty, omitted, duplicated, overlapping and malformed partitions, then
price the complete native certificate including new recipe preparation.

### Rejected source-validation trials (2026-11-24)

The contract above was implemented with actual definitions and fixed
experimental mathematical interfaces, not per-graph admissions. Complete
cycle rows, lengths and ordering were kernel checked. Q establishes uniqueness
inside a cycle; O and strictly ordered heads establish disjointness; total
length then supplies coverage. A host model also tested 154 valid permutations,
1,377 mutations and 10,000 random tables. That host test is not a mathematical
proof of the fixed interface.

The cost comparison used the same one/two-root fixtures and original final
consumer, counting all new setup and exported dependencies:

| Implementation | One-root generated / exported | Two-root generated / exported |
|---|---:|---:|
| Retained validator | 2,240,250 / 1,482,195 | 2,876,092 / 2,092,776 |
| Indexed cycle cover | 2,260,821 / 1,503,110 | 2,940,199 / 2,157,109 |
| Constructor-chain cover, interpreted native links | 2,315,558 / 1,560,426 | 3,093,422 / 2,312,990 |
| Constructor-chain cover, supplied native facts | 2,369,322 / 1,574,158 | 3,260,473 / 2,355,940 |
| Constructor-chain cover, specialized models | 2,402,518 / 1,593,046 | 3,364,274 / 2,402,955 |
| Existing orbit program specialized per model | 2,251,683 / 1,496,024 | 2,915,299 / 2,139,421 |
| Existing dart program specialized per model | 2,253,771 / 1,499,383 | 2,917,906 / 2,142,789 |

The cover removes some repeated indexed-cycle checks, but introduces explicit
link and segment states carrying owner, index, successor and tables. Their
packing, transport and assembly cost more than the old shared row evaluations.
Passing native lookup facts to the generic template instantiator does not make
that cost disappear. Specializing each model adds another layer of preparation.

The last two trials needed **no additional mathematical admissions**: partial
evaluation proved an exact native equation for each existing row with its
model fixed, then compiled its residual expression. This saved some field
substitution, but preparing and transporting the specialized programs cost more
overall. Even orbit-only structural work rose from 800,188 to 841,123 calls.
These are implementation results, not lower bounds on a better proof design.

Positive proofs passed both checkers, including fresh evaluator reuse and
standalone cf001/cf110/cf328. Twelve malformed position witnesses were rejected.
The specialization test then failed its strict improvement assertion, as it
should. All failed implementations, extra definitions/admissions and temporary
test scripts were removed; only small reports remain under build/four-color:
`cycle-cover-{indexed-regression,interpreted-chain,native-facts,fixed-model}.json`
and `model-rows-{orbits,darts}.json`. Certificates and dumps were deleted.

The retained two-root source cost is 800,188 generated calls for 17 graphs:
142,020 in orbit rows (including shared position checks), 86,820 in orbit-table
wrappers, 123,169 in radius checks and 80,310 in ring checks. These exclusive
owners include prerequisite readbacks first encountered there. They are not
intrinsic lemma costs or exported costs. Shared library preparation is separate
and should be amortized once, as requested by the user. The full 10% target is
still unmeasured.

The next substantial representation change to price is the checked local-map
construction interface below, rather than another encoding of the same rows.
One bounded transition pilot must include extraction/update/correspondence
proofs and preserve the actual consumer obligations before larger replay.

## Source construction audit (2026-11-24)

The next redesign is about graph validation, not shaving another few calls from
root filtering. Shared preparation is amortizable; do not multiply it by bounds.
`source-parts-regression.json` separates the existing indexed dart expression
without constructing any new terms or changing a proof. On the two-root fixture,
all 17 source checks cost 818,075 calls. Disjoint consumer ownership includes:

| Owner | Events | Calls |
|---|---:|---:|
| Orbit-position rows | 2,704 | 159,903 |
| Orbit-table wrappers/preparation | 34 | 86,820 |
| Radius fragment | 1,352 | 123,169 |
| Ring rows | 185 | 80,310 |
| Permutation fragment | 1,352 | 31,425 |
| Connectivity fragment | 1,352 | 33,420 |
| Labels/bridgelessness fragment | 1,352 | 30,193 |
| Quasicubic fragment | 1,352 | 27,199 |

These are generated-call ownership figures, not per-component exported sizes.
Early shared readbacks are charged to their first consumer. The complete proof
remains 2,890,529 generated / 2,108,287 exported / 29,163,659 bytes,
1,354,154 slots. The control and instrumented proof AND challenge hashes agree;
both pass both checkers. Generation in this run was 3.63 s (machine load varies).
`make check-four-color-source-profile` reproduces this bounded audit.

`experiment/construction-trace.py` now implements local H/Y/R updates. Every
extension changes at most two old N cells and two old F cells and appends two
darts to E/N/F. It uses `N^-1 = F E` and `F^-1 = E N` to locate writes without
searching arrays. Rotation uses at most k inverse steps and respects the
reference overflow identity. Tests include coincident write addresses, short
rings, rotation overflow and random intermediate maps. Exact final E/N/F,
ordered ring and contract darts agree with the separate old producer for all
633 configurations. This is **host-only verification, not a kernel theorem**.

The host census has 29,199 extension occurrences, 20,596 distinct extension
outputs and 28,311 distinct rooted states including rotations. Without sharing,
batched updates would rebuild 796,767 internal pair-tree paths in total, plus
258,479 table reads. Cf219 alone has 48 extensions, 437 reads and 1,313 internal
update paths. These numbers are NOT kernel-step estimates: read proofs, update
recipes, invariant lemmas, final correspondence and preparation are not priced.
The report is `construction-trace-audit.json`; run
`make check-four-color-construction-trace` (20 s / 1 GiB cap, no certificates).

### Exact next interfaces

1. A construction-state certificate for the actual rooted map, preserving
   validity, plainness, connectivity, planarity and quasicubicity at H/Y
   boundaries. Reference `cfmap.v` proves these at `cpmap_plain`,
   `cpmap_cubic`, `cpmap_connected`, `cpmap_bridgeless`, `cpmap_planar` with
   the `cubic_prog` hypothesis. Do not assume the entire invariant at arbitrary
   intermediate up/down operations. Those operations are useful for data
   transport; the invariant preservation lemmas should follow H/Y boundaries.
2. Batched persistent tuple updates with a final table view. Share actual
   construction-state theorems across identical rooted states. The final
   concrete map must be the same kernel node or be joined by an actual proved
   equality; host comparison is only a test. Count this correspondence before
   deciding that construction saves work.
3. A cycle-wise partition certificate and a face-wise radius certificate.
   Construction alone does not eliminate the dominant orbit and radius work.
   The current table/position witnesses and per-dart radius evaluation are
   verifier artifacts, not mathematical requirements to preserve unchanged.
   A redesigned verifier may change them, but its soundness must conclude the
   same structural/quiz semantics with all ring/contract/graph obligations.

The construction prototype is deliberately not wired into the prover: no
host assertion discharges a source obligation. First measure a kernel-proved
table-update/correspondence pilot, including preparation, before implementing
a whole alternative source verifier. Keep final ring simplicity, face arities,
radius, contracts, numbered graph correspondence and reflected-map handling
explicit. No significant kernel saving is yet claimed for this redesign.

### Checked persistent tuple transport pilot (2026-11-24)

`definitions/four-color/tuple-patch.*` constructs an ordinary defined binary
function for a sorted set of positions in a power-of-two pair tree. The first
argument is the old tree; the second is a sparse tree of replacement values.
At a node with just one changed child, the values argument is passed directly;
at a node with two changed children, it is split. The other child is the
original projection, not a rebuilt copy. Empty replacement is X; replacement
of a leaf is Y. There is no assumption that arbitrary objects satisfy pair eta.

`prover/four-color/tuple-patch.*` produces native kernel facts for these pair
and projection circuits. Every composition is a kernel substitution; every
projection uses the actual pair definition and existing projection laws. It
does not perform Boolean/arithmetic automation or introduce assumptions.
Actual readbacks are retained by exact (operator,input,values) keys. The owner
can clear them and destruction releases them. A mutation visits the union of
its affected paths, not the entire table. Reads share visited projection paths.
There are no list adapters inside this pilot.

The driver records all reads and sparse table changes in the local constructor
trace. Its final challenge is the conjunction of their exact equality claims;
the unevaluated operation is kept explicitly in each claim, so export cannot
discard a calculation by turning the statement into reflexivity while building
the challenge. Its data uses ordinary canonical numeral definitions. Literal
trees, patch functions and claim definitions are counted in a separate recorded
declaration phase and included in the dump, not silently treated as free.

| cf219 transport | Separate writes | Batched paths |
|---|---:|---:|
| Native reads | 4,214 | 3,896 |
| Native updates | 20,490 | 10,634 |
| Equality-claim closure | 11,825 | 7,709 |
| Export finalization | 4 | 4 |
| All generated proof calls | 36,533 | 22,243 |
| Exported steps | 33,136 | 20,154 |
| Proof bytes | 299,192 | 183,642 |
| Declaration calls, separate | 5,876 | 4,342 |
| Of these: projection/patch definitions | 504 | 871 |
| Dump bytes | 197,177 | 148,089 |

This compares two transport algorithms, **not** two end-to-end graph validators.
The separate-write test has more equality claims; compare the native update
row when isolating the benefit of batching (48% fewer calls). Both intermediate
claims and term construction are reported. Timing is about 0.009 seconds for
cf219's batched proof and about 0.016 for separate writes on this machine;
sub-millisecond differences between repeated runs are not meaningful.

cf001/cf110/cf219 in one evaluator exports 43,170 steps / 394,251 bytes, versus
49,038 steps / 446,546 bytes summed over separate batched runs. Shared native
read/update work is 29,685 calls versus 35,237 separately. Patch/path declaration
work is 1,245 calls versus 2,136 separately. This is actual reuse of kernel
facts and definition nodes across graphs, not an extrapolation to 633 graphs.

Clearing the cf219 cache after each record raises generated work to 28,277 but
leaves the exported certificate exactly the same size and step count: export
already removes that duplicated work. The warm cache uses 15,841 retained facts
versus a peak of 202 with clearing, and the process remains about 16 MiB. That
cache saving must not be presented as a certificate saving. All tested cases
stay below 18 MiB process RSS; the shared three-graph run retains 32,341 facts.
Final used theorem space is also reported (not claimed to be a peak counter).

Reproduce `make check-four-color-tuple-patch`. The test reads the existing
reference configurations.v for cf219, whose small standalone fixture is not
vendored. It uses 20 s / 1 GiB / 32 MiB subprocess/artifact caps; the driver caps
declarations plus proof work at 6M calls. Both checkers pass the edge cases,
symbolic X/Y leaves, empty updates, cf001/cf110/cf219, cold/warm and shared-batch
runs. Wrong reads, wrong replacement values, changes to untouched siblings,
duplicate/out-of-range/unsorted positions are rejected. Temporary dumps and
proofs are deleted; `build/four-color/tuple-patch-regression.json` is retained.

**Missing at this milestone:** numeric-address/path
correspondence (now supplied for reads below), semantic H/Y boundary invariants, the final numbered-map view,
and all residual radius/ring/contract checks. Padding and capacity growth in
the pilot are explicit data construction, not a proved graph transformation.
The host constructor agrees with the old graph producer, but this does not
discharge any of these semantic obligations. The next bounded gate is one
complete H/Y interface application with those bridges charged. Do not add this
transport to the existing full validator and call the combined cost a saving;
it must replace the relevant validation work.

### Numbered reads and canonical final views (2026-11-24)

`experiment/tuple-numbering.*` now connects native pair-tree reads to
`structureAt`. For each (view shape, index), it derives and retains
`selector = structureAt(view, index)`. The concrete table stays folded as
`view(tree,tree)`; one substitution combines its actual definition, the
constant index application and the native selector result. There is no
concrete list reconstruction during a numbered read. Table shapes and their
accessors are reused across graphs. Shared accessor preparation still uses
the existing direct ground recipes, not a new unchecked numeric evaluator.

The 23 fixed table/arithmetic equations are factored into
`experiment/ground-table-rules.*`, used by both StructureProof and this pilot.
The helper constructs statements only; its caller provides actual theorems.
The experimental driver explicitly admits those fixed statements before
reading records; no indices, graph data or instances are admitted. The plain
tuple pilot still has no new assumptions. The successor-numeral control uses
the same background as the numbered pilot, so its dumps differ from the
older canonical-numeral control. Fixed declaration/axiom setup is in the dump;
the declaration counter below measures problem data and program definitions,
not building the fixed background or proving its deferred mathematics.

The list view splits its *logical length* in halves, regardless of spare
pair-tree capacity. Its leaves contain the appropriate pair-tree selectors.
Thus final materialization yields exactly the canonical concrete list used
by the graph-input producer. It needs only definitions, pair projections and
False's existing constancy, with no list-associativity proof or new law.
This is the table representation bridge, not yet the semantic H/Y theorem.

| Generated work | cf219 alone | cf001, cf110, cf219 shared |
|---|---:|---:|
| Fixed recipe preparation | 2,436 | 2,436 |
| Reusable shape/index accessors | 22,933 (150) | 26,435 (182) |
| Native numbered reads | 6,271 | 13,346 |
| Native batched updates | 10,634 | 21,800 |
| Final canonical permutation lists | 1,865 | 4,514 |
| Separate test-claim closure | 8,184 | 20,064 |
| Export finalization | 4 | 4 |
| Total generated | 52,327 | 88,599 |
| Exported steps | 45,859 | 76,669 |
| Certificate bytes | 442,569 | 731,634 |
| Problem declaration calls, separate | 5,401 | 10,448 |
| Dump bytes | 190,523 | 352,027 |
| Final used theorem space | 44,250 | 72,035 |

The three separate accessor preparations total 56,563 calls; actual shared
preparation is 26,435. This is measured reuse, not an all-633 extrapolation.
cf219's raw projection reads cost 3,896, versus 6,271 for numbered reads:
2,375 extra calls over 437 queries. The final-view test also retains three
additional equality claims; their 39 calls are in claim closure, not view cost.
Adding final views changes later cache reuse in the shared batch, so its read
and update columns differ slightly from the batch without final views.

Measured proof generation was 0.027 s / 18 MiB RSS for cf219 and 0.047 s /
29 MiB for the shared batch. Times exclude import and independent checks and
are not stable wall-time benchmarks. `peak_cached_facts` in the report counts
only TuplePatchProof's native cache; RSS and theorem space include the other
caches. All generated certificates are checked by both kernels and removed.

Reproduce `make check-four-color-tuple-numbering`. It covers every logical
prefix length and index through depth four with symbolic X/Y entries, empty
and out-of-range reads, final canonical lists, three real graph traces, and
five corrupted results. Each subprocess has 20 s / 1 GiB / 32 MiB caps.
The unchanged pure tuple tests and complete bounded orbit-position regression
also pass. The latter retains exactly 2,876,092 generated / 2,092,776 exported /
28,932,643 bytes on its two-root fixture: the rule-statement refactor did not
change the existing validator certificate. Neither the full cost target nor
H/Y preservation is claimed by this pilot.

### Rejected table-hull summary

An opt-in canonical subtree-hull prototype passed both checkers but saved only
588 exported steps on two roots (generated calls increased by 5); on one root
it increased bytes. Existing `localTableWithin` already shares most canonical
band facts. The extra definitions, four schemas and test were removed. Small
measurements remain in `table-hulls-regression.json`. Do not repeat it as an
untried architectural improvement.

## Numeric writes and unchanged-subtree sharing (2026-11-24)

The tuple pilot now proves numeric write semantics, in addition to raw pair
replacement. `listSet(L,(i,v))` is defined in the ordinary finitary list library:
it normalizes L and i, preserves the list's length, and replaces the indexed
value. An out-of-range write leaves the normalized list unchanged. Its four
fixed experimental equations (empty, cons head/tail, concatenation) are admitted
once; there are no per-index, patch-pattern or graph-specific assumptions.
The ordinary axioms have not changed.

For each `(capacity, changed positions)`, the generator proves a symbolic
equation between the numeric write program and the list view of the persistent
pair-tree patch. Contents and replacement values remain arbitrary X/Y data.
Each concrete update then uses two additional kernel steps to apply that law.
Reads retain the already prepared shape/index projection laws. Final tables
materialize in the validator's exact canonical balanced-list shape.

The important optimization is to leave unchanged subtrees folded. A shared
projection/view equation transports an entire untouched subtree, instead of
rebuilding all its list nodes. The control is `--eager-patch-views`.

| cf219, same diff-based write trace | Eager views | Shared untouched views |
|---|---:|---:|
| Patch-template preparation calls | 116,158 | 82,830 |
| Total generated calls | 157,671 | 124,343 |
| Exported steps | 150,195 | 116,723 |
| Certificate bytes | 1,522,898 | 1,152,792 |

The final measurement instead retains all construction instructions, including
no-op writes, and adds the three final canonical table views. A host census of
all 633 constructions has 87,597 updates but only 5,079 distinct patch patterns
(993 occur once). Sharing is by pattern and capacity, independently of graph
identity. Numeric preparation is consequently reusable across graphs; bounded
batches deliberately repeat it at their boundaries.

`make check-four-color-tuple-numbering` checks symbolic prefixes, symbolic
patches, empty/out-of-range cases, cf001/cf110/cf219, shared batches, the eager
control and seven corrupt results. `make check-four-color-tuple-patch` checks
the underlying assumption-free pair-tree transport. Both use both checkers
and delete certificates after checking. Reports are in
`build/four-color/tuple-numbering-regression.json` and
`build/four-color/tuple-patch-regression.json`.

This closes the numeric table-write interface, **not H/Y preservation or graph
validity**. The trace producer already resolves repeated addresses by host
assignment order; integrating it into a semantic H/Y theorem must justify that
order, capacity growth, and the invariant. The pilot must not be subtracted
from the existing validator as if it were already a replacement.

## Earlier consumer investigation and deferred alternatives

A bounded host pilot (`experiment/analyze-charge-diagram.py`) tests compiling
the entire target-minus-source function, rather than filtering rule lists.
On cap6/b4, an ordinary ordered decision diagram exceeded 20,000 construction
states. Preserving sums independent of a decision avoided that expansion:
2,536 reachable circuit nodes / 8,253 edges, with 200 seeded reference
evaluations agreeing. The root upper bound ignoring exclusions is 5 while the
required bound is -1. A simple coordinate-splitting search with the eight
exclusions still exhausted its 20,000-state budget. Reports are
`charge-diagram-cap6-b4.json`, `charge-circuit-cap6-b4.json`, and
`charge-circuit-search-cap6-b4.json` in `build/four-color`.
This is **not a proof or a kernel-cost estimate**, and no circuit backend has
been added to the prover. An exact whole-function diagram and a naive
coordinate search are not currently justified replacements for the existing
bound witness DAG. Any continuation must exploit that DAG or improve the
bound algorithm before spending effort on a kernel translation.

Changing the representation of the root-filter equality alone is exhausted by
the trial above. The next redesign must avoid repeated geometry certification,
not merely move it between a predicate and a native count equation. Candidate
interfaces should share a separator independently of the complete root state,
or propagate filtered models down the actual restriction tree. Keep the small
residual solver, multiplicities, source credit and final charge/map conclusion.
Do not assume exact-root memoization solves this: a bounded host census of the
first eight degree-seven hubcaps found 46 bounds, eight distinct root parts and
56 site instances, all 56 distinct as `(root part,site)`. This is host data only,
not proof cost. Shared ancestry or coordinate restrictions must be explicit.

The H/Y/R producer also suggests a more radical source representation:
certify local persistent-table updates and invariant preservation instead of
checking every final dart. Local transport and numeric writes are implemented
and measured above; **invariant preservation is not implemented or costed**. It cannot
replace all current checks automatically: ring simplicity/arities, radius,
contract conditions, and the exact numbered graph/quiz correspondence still
need proofs. A whole-array update per construction step would merely trade
one expensive traversal for another. Do not claim savings without closing the
same semantic source consumer. The source-part audit above now takes priority
over further tuning of root filtering.
