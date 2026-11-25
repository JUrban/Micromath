# Guarded local bounds: integration contract

Current implementation: [native consumers](NativeConsumers.md) are the default;
`--legacy` selects the older evaluator measured below. Conclusions and input
formats are preserved; the direct mode uses a fixed indexed-source interface.

U4b combines the existing arithmetic DAG with checked quiz matches, without
changing `localBoundConclusion` (which remains universal over degree vectors).
All definitions are finitary. This is still an isolated fixed-schema experiment.

Input `C=(L,matches)` contains the existing local-bound data L and a list of
quiz-match certificates. Kind 3 DAG leaves use their pivot as a match index.
Their box must be contained in the matched box, with the same hub size.
Every match is checked once; every other DAG node uses the existing checker.
Kind 4 carries `pivot=(cell,cut)`. Both children precede the parent and retain
its excluded-target list. The U2 complementary-box checker verifies their
boxes are exactly the intersections with `degree[cell]<=cut` and `>cut`.
This also supports unbounded upper ranges; the current search heuristic only
proposes splits of bounded nonsingleton intervals.

The intermediate statement contains both the checked computation and:

```
forall degree vectors D:
    (for every match M: not fit(M.box,D)) -> localBoundInstance(L,D).
```

The fixed DAG-induction schema proves this intermediate statement from the
extended checker. In a kind-3 leaf, containment and its forbidden-box premise
give the contradiction. Other cases are unchanged. The root and every child
transition must be checked, including both children and exclusions.

For source structural data S define:

```
configurationExcluded(S) = forall (G,h):
    minimalMapCounterexample(G) ->
    not mapConfigurationOccurs((structureMap(S),S.ring),(G,h)).
```

The final theorem retains `configurationExcluded(S)` for every matched source
as an explicit premise. It universally quantifies a pair (ambient map G, anchor
dart a), requiring minimality, carrier membership and the stated hub arity,
and obtains `localBoundInstance(L,mapDegreeObservations(G,(a,hub)))`.

A **separate fixed transport schema** connects the intermediate theorem to
this map theorem. Its pending proof uses symbolic-location soundness, valid
quiz/preembedding, and the explicit configuration exclusions. No concrete
configuration, box, bound or lookup result is admitted. The same actual S
object used by the quiz must be used by its eventual coloring/exclusion proof;
names and catalog numbers are not evidence.

This closes a conditional local-bound consumer. It does not prove any
configuration exclusion or finish unavoidability. Next consumers are the
configuration/coloring connection and presentation coverage. The first hubcap's
score aggregation is now [assembled](HubcapAssembly.md) from these results.

## Implemented theorem and schema separation

`definitions/four-color/guarded-bound.{c,h}` contains the definitions. The
original local-bound definitions are unchanged. The extended producer reuses
the same search with optional match and range-split callbacks; its outputs are
still untrusted and cannot pass the original verifier with the new leaf kinds.

`structure-proof` supports an optional named intermediate conclusion. This
family uses two fixed schemas, declared before any concrete input:

1. `guardedBoundCheck C -> guardedBoundIntermediate C`, where the intermediate
   is the conjunction of the check and the universal conditional vector bound.
2. `guardedBoundIntermediate C -> guardedMapConclusion C`.

The second schema encompasses the pending symbolic-location/quiz transport
mathematics; it is **not a proved geometric theorem**. Its conclusion retains
the actual `configurationExcluded(S)` predicates. Connecting coloring
certificates to those predicates remains separate mathematical work. No
instance-specific fact is introduced by either schema.

There are **155 fixed schemas** in map mode: 153 evaluation/fold laws and these
two mathematical implications. `--vector` uses only the first induction schema
with the vector conclusion (154 schemas); `--sample` evaluates a concrete
conditional vector formula with no induction/transport (153 schemas).

## Checked bounds

Positions here are one-based and refer to the original part.

| First-hubcap premise | DAG nodes | Matches | Status |
|---|---:|---:|---|
| site 2 <=5 | 5 | 1, cf001 | Conditional map theorem checked |
| site 4 <=-2 | 1 | 0 | Checked, no configuration premise |
| site 5 <=0 | 1 | 0 | Checked, no configuration premise |
| sites 1+3 <=7 | 5 | 1, cf001 | Conditional map theorem checked |
| sites 6+7 <=0 | 293 | 29, 13 oriented sources | Full conditional map theorem checked |

The fifth premise has one additionally checked **subpart**: hat 1 is in [5,7),
spoke 6 is 5, spoke 7 is 7, and its hat and first two fans are 5, in addition
to the original first-hubcap constraints. A three-node complementary split
closes it with cf024 (hat 1 =5) and cf119 (hat 1 =6). This theorem makes **no**
claim to exhaust the fifth premise by itself. The full search now closes all
branches after adding reflected source maps. The previously open branch with
hat 1 >=6 and one fan >=5 matches reflected cf111. The existing root locations
and exact-arity checker suffice; no new navigation assumption was necessary.
The full DAG has 143 rule splits, 3 range splits, 97 incompatibilities,
29 matched leaves and 21 arithmetic leaves.

Reflection supplies actual permutation tables and traversal witnesses to the
unchanged checkers. It does not identify mirrored data with the original S.
The exclusion hypotheses refer to cf111/mirror, cf112, cf118/mirror, cf119,
cf117, cf402, cf403/mirror, cf001/mirror, cf024, cf121, cf113, cf122/mirror and
cf027/mirror. Names here are descriptive; the theorem contains their data.

These are numerical count bounds. The separate [assembly](HubcapAssembly.md)
combines them into a map-charge conclusion under fixed generic transport
schemas; their geometric proofs and presentation-tree coverage remain open.

## Measurements and verification

| Recording | Generated calls | Exported steps | Bytes | Generation seconds |
|---|---:|---:|---:|---:|
| Site 2, map theorem | 3,374,112 | 2,319,435 | 28,215,526 | 1.70 |
| Site 2, vector theorem | 3,374,080 | 2,319,417 | 28,213,051 | 1.68 |
| Four actual premises, shared recording | 7,432,230 | 5,021,506 | 63,350,242 | 3.54 |
| Fifth-premise subpart, two range alternatives | 2,243,380 | 1,467,572 | 16,924,324 | 0.98 |
| Four premises, numeric/interval sharing | 6,773,957 | 5,021,506 | 63,343,448 | 3.35 |
| Full fifth premise, raw baseline | 35,818,167 | 35,818,173 | 525,274,529 | 6.19 |
| Full fifth premise, numeric/interval sharing, raw | 30,466,121 | 30,466,127 | 445,982,528 | 6.40 |

Reports under `build/four-color/`: `guarded-bound-first-v2`,
`guarded-bound-vector-v2`, `guarded-bound-four-v2`, and `guarded-range-v1`.
All pass both checkers. The four-premise batch uses 794,336 KiB peak RSS and
1,328,353 theorem slots. All large artifacts are deleted immediately.
Map transport application adds 32 generated calls and 18 exported steps;
these are **applications of admitted generic mathematics**, not its proof cost.
Most finite work remains table alignment/indexing and the existing structural
checks; per-operation exclusive counts are in each report's `costs.tsv`.

The last three reports are `guarded-first-four-v3`, `guarded-last-raw-v1` and
`guarded-last-raw-v3`. Raw export streams every executed rule (plus the six
wrapper calls outside the reported generation interval), so its step count
is not comparable to dependency-pruned export. The normal exporter exceeded
the 1.5 GiB address-space limit on the full fifth premise; raw export succeeds
under that same limit, using 830,284 KiB RSS and 5,885,719 theorem slots. Both
checkers pass. The final proof/dump are deleted immediately after checking.

Numeric/interval sharing caches canonical ground operations after their
arguments evaluate, using a kernel congruence equality to reach that shared
node. It saves 14.9% of calls and 15.1% of raw bytes. Whole-row/map normalized
calls are deliberately not added to this cache: testing that broader policy
increased single-use entries, slots and runtime. No schema changed.

```
make -j2 check-four-color-guarded-bound
python3 prover/four-color/experiment/guarded-bound-replay.py --first-four \
  --output build/four-color/NEW-GUARDED-BOUNDS
python3 prover/four-color/experiment/guarded-bound-replay.py --range-case \
  --output build/four-color/NEW-RANGE-PART
python3 prover/four-color/experiment/guarded-bound-replay.py --last-bound --raw \
  --output build/four-color/NEW-FIFTH-BOUND
```

Tests cover map/vector modes, reuse of a weaker matching box by a stronger
leaf, empty match lists, complementary splitting, 20 corrupted witnesses,
an additional reflected-source corruption, and three pointwise semantic
samples. One sample fits the forbidden part and
has actual count difference 6; deleting its exclusion premise is rejected.
Two samples avoid the forbidden part and satisfy the bound non-vacuously.
The original local-bound checker still rejects kind-3 leaves. Source/match and
combined structural/coloring regressions pass. A repeated cf001 quiz run has
identical dump/proof hashes and step counts after the shared evaluator change.

The reusable finite evaluator and U2 interval checker avoided a second
implementation of evaluation or complementary-range validation. The saved
open branch isolated the missing reflection. Comparing the reference's richer
root representation showed that changing the checked root format was unnecessary
for this bound. The next friction is scalable retention/export for much larger
presentation coverage: streaming removes exporter memory, but keeps more steps.
The current milestone stays below the existing limits without an exporter
rewrite. Open search errors still retain diagnostics and never become proofs.

## Choosing local-bound pivots before proof generation

The guarded producer now defaults to `terminal` pivot selection. Every candidate
has the same immediate negative-branch benefit: exclude one possible target.
The chooser therefore examines the positive intersection first, preferring an
arithmetic/impossible leaf, then an exact quiz-match leaf, then an open branch
with the smallest remaining deficit. This is a heuristic, not a claim of optimal
DAG size or complete search. Both branches still need certificates. All target
multiplicities and negative-branch exclusions are retained.

Proposal exploration never publishes matches to the certificate. Only matches
actually referenced by selected kind-3 leaves are serialized; an explicit check
rejects unused entries. This avoids both wasted structural proofs and gratuitous
source exclusions. Degree-box classifications are cached separately from their
exclusion lists; quiz proposals use bounded LRU caches, including negative
results. Caches only save host search: the existing prover/checkers validate
every selected witness. No checker, mathematical definition or schema changed.

A matched comparison on the first ten reference Hubcap terminals (fresh recording
per terminal, same binary/options, raw export):

| Selection | DAG nodes | Generated calls | Exported steps | Bytes |
|---|---:|---:|---:|---:|
| First unknown target | 1,526 | 61,959,075 | 61,959,135 | 935,181,919 |
| Prefer closed positive branch | 702 | 54,858,980 | 54,859,040 | 818,737,578 |

This saves **11.46% of generated calls and 12.45% of bytes**. Generation/export
CPU is 52.34 → 46.07 s; proposal time 7.09 → 8.03 s. Peak RSS is
1,037,072 → 877,252 KiB; maximum slots 7,326,827 → 5,858,647. These runs
prove the same reference terminal obligations with different witness DAGs and
selected source exclusions; their serialized inputs/challenges are not identical.
Both checkers pass both versions. No export pruning accounts for the savings.

The first twenty optimized terminals all pass: **115,346,728 generated calls,
115,346,848 raw steps, 1,729,112,115 bytes**, including preparation repeated in
each recording. Their 1,570 DAG nodes replace 3,474 baseline proposal nodes.
This is coverage of twenty terminals, not the complete 1,989-terminal presentation.
At line 75, 568 → 214 DAG nodes allows a 9,289,399-call / 144,555,680-byte
certificate within the 1.5 GiB address-space cap. The old proof fails allocation
under that cap; no successful baseline certificate cost is claimed for it.

Reports: `build/four-color/hubcap-pivot-comparison.json`,
`hubcap-first10-baseline/summary.json`, `hubcap-first20-terminal/summary.json`.
The runner retains only small reports and removes each dump/proof after both
checks; byte totals above are cumulative traffic, not retained disk usage.

```
python3 prover/four-color/experiment/hubcap-survey.py \
  --start 0 --limit 20 --batch 1 --output build/four-color/NEW-HUBCAPS
# Same reference terminals, old pivot policy:
python3 prover/four-color/experiment/hubcap-survey.py \
  --start 0 --limit 10 --batch 1 --pivot first --output build/four-color/NEW-BASELINE
```

The survey caches catalog proposals across terminals but deliberately records
one terminal at a time. It reports selected coverage separately from full
coverage, enforces the existing resource caps, compares fixed schema inventories,
and stops on an open branch or proof failure. `presentation-replay.py --fan-line`
also accepts `--pivot first` for comparisons. Unsupported/open searches never
produce placeholder leaves. Regression tests cover both pivot policies, repeated
sites, positive/negative cache hits and eviction, both backends/checkers, and
existing corrupt-witness rejection.

The main remaining cost is still finite table/source validation, not weighted
hubcap assembly: line 75 spends 9,181,983 of 9,289,399 calls inside its six
local-bound proofs (including their sources). Source structural checks alone
cost 4,126,637 calls for 27 sources. Shared-source preparation and retention
across actual consumers are therefore more promising next targets than shaving
the handful of final hubcap composition calls.

A second twenty-terminal batch also passes (through reference line 160), for
**40/1,989 checked Hubcaps**: 218,861,339 generated calls, 218,861,579 raw
steps, 3,261,894,931 cumulative bytes, 199.03 generation/export CPU seconds.
Maximum RSS is 1,008,076 KiB and slots 6,948,139. These independent recordings
repeat source preparation and are not an estimate for shared full-presentation
replay. Reports: `hubcap-next20-terminal/summary.json`, `hubcap-coverage.json`.
Line 32 additionally passes with the original broader reference-base hypothesis.
The next coverage offset is 40. Workspace after automatic cleanup is 2.3 GB.

The bounded runner and native component profiles were useful: they separated
host search improvements from actual kernel savings and isolated source checking
as the remaining large cost. One baseline allocation failure remains documented
rather than raising the cap. Cross-terminal source-proof sharing remains open;
the host cache implemented here does not provide that kernel sharing.

## Reusing terminal proofs in bounded recordings

`hubcap-survey.py` now defaults to eight adjacent reference terminals per
recording (`--batch 1` restores isolated recordings). It passes the unchanged
case objects to the existing conjunction builder. Actual source/quiz results,
local tables and prepared recipes are retained across terminals; temporary
applications are trimmed at hubcap boundaries. This does not identify graphs
by catalog names, omit local checks, change guards, or introduce assumptions.
The definitions and native lemma interfaces already support this reuse.

For exactly the same eight serialized cases, same binary, raw export and both
checkers:

| Recording | Generated calls | Exported steps | Bytes | Source checks |
|---|---:|---:|---:|---:|
| Eight separate recordings | 44,884,300 | 44,884,348 | 671,224,798 | 82 |
| One eight-terminal recording | 20,829,176 | 20,829,182 | 319,167,403 | 25 |

Savings are **53.59% of generated calls / 52.45% of bytes**. Generation/export
CPU falls 37.69 → 13.19 s. Peak RSS changes 877,252 → 896,880 KiB and maximum
slots 5,858,647 → 5,867,431. Case hashes were reconstructed and matched against
the earlier isolated input hashes; no witness-selection difference explains the
savings. The combined challenge is their conjunction, not the same single-case
challenge. Reports: `hubcap-batching-comparison.json`, `hubcap-batch8-v1/summary.json`.

A batch including the expensive line 75 also passes: lines 71,75,77,80 take
16,934,551 calls / 254,800,888 bytes, peaking at 857,208 KiB. Eight is a bounded
measurement/default batch size, not a mathematical limitation or a claim that
sharing has reached its theoretical optimum. All recordings still use the same
1.5 GiB address-space, 30-second phase and 1 GiB file limits. Failure records
identify the affected lines and retain diagnostics; they are not counted as
coverage. Every successful recording compares its fixed-schema inventory and
deletes its large artifacts after both checks.

This removes the largest measured duplicate work without complicating the
mathematical interfaces. Remaining finite checking still validates source
structure, exact quiz matches, arithmetic counts and both branches of each
local DAG. Larger recordings/continuations could save more repeated preparation,
but are a resource/retention question, not justification for unchecked reuse.
The next work is coverage with these native interfaces; revisit their design
if another actual failing or expensive consumer exposes a new bottleneck.

With this batching, another **169 terminals** pass both checkers: consecutive
offsets `[40,200)` and the last nine `[1980,1989)`. Combined with earlier checks,
coverage is **209/1,989**; the middle interval remains unchecked. New recordings
total 331,077,255 generated calls / 331,077,387 raw steps / 4,856,422,031 bytes,
212.87 generation/export CPU seconds; peak RSS 1,256,416 KiB and slots 7,825,365.
Reports: `hubcap-coverage-40-120`, `hubcap-coverage-120-200`,
`hubcap-tail-coverage`, aggregate `hubcap-batched-coverage.json`.
No resource limits needed raising and no new schemas were needed. This is not
full presentation closure: source exclusions, Similar dependencies and the
remaining global mathematical work are still explicit obligations.
Scoped native/legacy tests also reject two corrupt cases after valid cases have
warmed the shared cache (`hubcap-batching-tests-final.log`).

The subsequent [direct list recipes](ListRecipes.md) address indexed traversal
inside these bounds: 70.53M → 39.88M generated calls on 24 matched terminals.
The seven new generic equations raise native scoped inventories to 196; legacy
inventories are unchanged. See Current.md for current verification and limits.
