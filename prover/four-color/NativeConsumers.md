# Native computational consumers

The direct backend is now the default for `quiz-certificate`,
`quiz-match-certificate`, `local-bound-certificate` and
`guarded-bound-certificate`, and now `hubcap-assembly-certificate` and
`presentation-certificate`. `--legacy` selects the previous evaluator;
`--direct` remains an explicit synonym for the default. Their Python runners accept the same options. Existing input formats and checked
conclusions are preserved.

This is computational replay under fixed experimental interfaces. It does not
prove the global soundness lemmas, discharge configuration exclusions, or complete
unavoidability or the four-color theorem.

## Incremental application-cache retention (2026-11-23)

Repeated full scans of the native application cache had become a measured host
bottleneck: a live degree-7 sample spent 161.53 CPU seconds applying recipes and
157.76 seconds trimming their caches. The proof facts and retention policy are
unchanged; checkpoints now normally examine only applications inserted since
the preceding checkpoint.

The insertion journal is bounded to 262,144 keys. Its overflow, a changed
retention-policy set, or a changed query-cache threshold decision forces a full
scan. The first checkpoint always scans fully. Callers without an explicit
stable policy also scan fully. Complete table views and external operation sets
only grow during the evaluator lifetime; the other retained facts have stable
operand classifications. `clear()` resets checkpoint state. No theorem survives
without its existing retention/ownership mechanism, and no fact is obtained
from the journal itself.

`MM4CT_FULL_CACHE_TRIM=1` selects the exhaustive control.
`MM4CT_VERIFY_CACHE_TRIM=1` exhaustively verifies after every checkpoint that
all retained facts satisfy the same pre-scan predicate. The optional policy
key is a contract: callers must change it whenever their predicate can reject
a previously accepted entry. `StructureProof` supplies the exact set of retained
operations; all its other policy inputs are fixed for that evaluator.
The small `cache-trim.tsv` report counts full scans, incremental scans and
visited entries; it is retained by `presentation-replay.py`.

Matched complete conditional degree 6, same binary, input and snapshot:

| Measure | Full scans | Incremental scans |
|---|---:|---:|
| Generated kernel calls | 37,592,345 | 37,592,345 |
| Raw exported steps | 37,592,351 | 37,592,351 |
| Certificate bytes | 526,704,293 | 526,703,983 |
| Peak theorem slots | 1,207,713 | 1,207,713 |
| Released cache entries | 35,287,399 | 35,287,399 |
| Exporter CPU seconds | 116.325 | 63.045 |
| Exporter peak RSS, KiB | 217,132 | 225,128 |

Both checkers pass. The 310-byte difference results from slot reuse order, not
fewer instructions. Reports: `incremental-trim-degree6-{before,after}`. These
runs predate retention of the scan-counter TSV; timing totals remain in their
logs. Complete degree 5 additionally passes exhaustive policy verification:
one full scan, 102 incremental scans, 547,387 entries examined, 514,263 released;
2,490,128 calls / 2,490,134 raw steps / 32,266,921 bytes. Its report is
`incremental-trim-degree5-verified`. Small presentation regressions compare
release counts and final cache size under all three modes and check certificates
independently. Prefix reload and actual final assembly also pass. This improves
generation speed without changing mathematical dependencies or kernel cost.

The shared consumers also pass with exhaustive cache-policy verification:
`check-four-color-typed-splits` (183 ground cases, 17 invalid cases),
`check-four-color-presentation-scope` (32 invalid scopes/transforms and two
corrupt warmed-cache batches), and `check-four-color-guarded-bound` (20 corrupt
witnesses plus wrong-source/dropped-premise checks). These exercise changed
retention policies and repeated components, not just one constant policy.
Both proof checkers run on the valid certificates; invalid witnesses are
rejected. Log: `incremental-trim-consumer-tests.log`.

## Normalized index queries (2026-11-23)

`localIdCount` compares `toNat` of the entries, so ordinary object-equality
count facts cannot be applied directly. Two definitions provide a precise
interface: `listNaturalKeys(xs) = listMap(xs, b. toNat(b))`, and
`localFullIndexCount(xs,q) = localIdCount(length(xs), (xs,q))`.
The experiment adds one fixed mathematical equation:

```
localFullIndexCount(xs,q) = structureListCount(listNaturalKeys(xs),toNat(q))
```

This count/map equation is still admitted background mathematics. No list,
query answer, sort, or finite range fact is admitted. The three natural-key
constructor laws are **proved** by specializing the existing generic map
laws. On numeral lists, normalization produces the exact same kernel node.
The shape of the list is preserved; there is no per-entry representation
adapter. Proper prefixes and reads beyond length keep the original recurrence.

For the actual `count = 0` consumers, the compiler applies that equation
through equality **once per expression**, obtaining an ordinary absence
query. A successful lookup proves membership without computing multiplicity;
negative queries reuse numeric range facts. Normalization, range summaries,
and query results share the existing 65,536-entry checkpoint cache budget.
Cache eviction drops intermediate applications, not the prepared interfaces.

The index family prepares only the count/map/range and membership library.
It does not prepare the permutation, uniqueness, intersection, or nonnumeric
order theory. `MM4CT_SORTED_INDEX_COUNTS=1` is an explicit comparison with
that heavier library; it is not the default. `MM4CT_PREFIX_INDEX_COUNTS=1`
selects the old indexed query path while retaining the same declared schemas.
`MM4CT_INDEXED_COUNTS=1` additionally selects the indexed recurrence itself.
`MM4CT_VERIFY_LIST_RECIPES=1` compares the new count recipes against that
recurrence, including duplicates, unordered keys, empty lists, proper prefixes,
and zero-padded reads. Kernel endpoint checks remain unconditional.

Representative complete fifth first-hubcap bound (both checkers):

| Measure | Previous implementation | Normalized absence |
| --- | ---: | ---: |
| Generated calls | 4,400,700 | 4,022,472 |
| Raw steps | 4,400,706 | 4,022,478 |
| Certificate bytes | 64,128,048 | 56,371,604 |
| Schema preparation calls | 1,419,468 | 1,714,792 |

Reports: `native-meet-after` and `normalized-index-slim3`. The extra preparation
is included, not subtracted. With the same new binary and input, the prefix
control (`normalized-index-slim-control`) costs 4,475,930 calls / 64,089,381
bytes versus 4,022,472 / 56,371,604. Compiler-generated auxiliary definitions
differ across these modes, so their snapshot hashes differ; the generic
mathematical schemas and the input statement are unchanged.

Complete conditional degree 6 also passes both checkers: 37,592,345 calls /
37,592,351 raw steps / 526,704,293 bytes, versus the preceding implementation's
38,509,667 / 38,509,673 / 540,132,495. The new run used 218,584 KiB RSS and
1,207,713 theorem slots. Its 103.59 CPU seconds exceed the earlier 79.88-second
run: this is a certificate saving, **not** a claimed speed improvement.
Source exclusions remain explicit in this benchmark.

Same new binary and input, with the prefix-only control: 37,997,993 calls /
532,384,276 bytes / 108.77 CPU seconds. Normalized absence: 37,592,345 /
526,704,293 / 103.59 seconds. Reports are
`normalized-index-slim-degree6-{control,v3}`; their additional compiled
definitions differ, as in the standalone comparison.

The actual bounded final-path fixture, including live coloring/reflection,
uniform cap and degree 5, also improves: 15,197,944 → **14,764,414 calls/raw
steps**, 210,985,526 → **203,222,544 bytes**. It uses 445 fixed assumptions;
unprocessed degrees 6–11 remain explicit premises. Prefix-only construction,
actual reload, both independent checking implementations and malformed/wrong
prefix tests pass (`normalized-index-integration.log`). Guarded consumers,
typed/scoped/root presentations and corruption tests pass in
`normalized-index-tests.log`. These checks do not establish the full theorem.

Rejected first version: enabling the entire ordered-count library increased
the representative certificate to 5.29M calls despite saving about 446k calls
in the actual query consumer. It also lost query facts at row checkpoints.
The retained implementation removes that eager preparation, fixes cache
ownership, and compiles absence instead of exact multiplicity. Do not restore
the full library merely because its per-query profile looks smaller.

## Native box intersection and cost attribution (2026-11-23)

The standalone guarded-bound exporter now selects the same native box/index
recipes as the presentation consumer. `native-bound-family.h` centralizes this
selection; do not benchmark a different algorithm accidentally. Older standalone
measurements used indexed box scans and are not measurements of the integrated
presentation path.

Box intersection now has three fixed constructor equations: empty left list,
cons/cons, and cons/empty (padding the right interval with `(0,0)`). They are
input-independent experimental mathematical assumptions, declared before any
instance data; proving them from list recursion remains background work. They
do not assume any concrete intersection or row check. Each cons step evaluates
one interval intersection and reuses the checked tail result. The production
path requires these constructor shapes; `MM4CT_INDEXED_MEETS=1` explicitly
selects the old indexed comparison, also used with `MM4CT_BALANCED_BOXES`.
`MM4CT_VERIFY_LIST_RECIPES=1` compares the recipes with the original definition
on empty, unequal-length, padded and truncated boxes and during actual replay.

Matched complete fifth first-hubcap bound, identical input and snapshot:

| Measure | Indexed intersection | Constructor intersection |
| --- | ---: | ---: |
| Generated calls | 4,533,832 | 4,400,700 |
| Raw exported steps | 4,533,838 | 4,400,706 |
| Certificate bytes | 66,465,065 | 64,128,048 |
| Global schema preparation | 1,419,468 | 1,419,468 |
| Peak RSS (KiB) | 456,028 | 446,660 |

Both checkers pass. CPU was 4.96/5.35 seconds in concurrent development runs;
this is a certificate reduction, not an established generation-time improvement.
Reports: `build/four-color/native-meet-{before,after}/summary.json`. This is a
representative bound, not a full-presentation or full-4CT estimate.

The complete conditional degree-6 presentation also passes both checkers on
both sides with identical input/snapshot hashes: **41,089,934 -> 38,509,673 raw
steps**, **576,437,452 -> 540,132,495 bytes** and **94.00 -> 79.88 CPU seconds**.
Schema preparation stays 1,450,627 calls. Peak RSS is 221,548/222,988 KiB and
slots 1,210,231/1,275,578: tail reuse saves proof work at a small retention cost.
Meet facts are bounded at 65,536 entries between checkpoints, including when a
consumer requests retaining the whole operation. Reports:
`build/four-color/native-meet-degree6-{before,after}/summary.json`.

With `MM4CT_PROFILE_DIRECT=1 MM4CT_PROFILE_ROUTING=1`, `consumers.tsv` attributes
each kernel call to the nearest logical row/root consumer. Its own costs are
disjoint and sum to the operation profile's own costs. Nested row checks are
separate entries; scalar helpers remain attributed to their consumer. This
avoids adding recursive inclusive totals or mistaking X/Y projection counts
for the mathematical operations to optimize. On this bound, possible-target
checks own about 816k calls across 1,340 rows; native intersection removes the
1,225 indexed intersection rows. Source structural checks are separate work.

## Direct source interface

`quizCheck(C)` still includes the original structural checker in its definition.
A new defined `quizLocal(C)` contains just the root, traversal, parent and face
coverage checks. For an indexed structural certificate Q and a quiz tail T, put

```
D = p0(p0(Q))
C = pair(D,T)
```

The fixed, input-independent interface is

```
indexedCheck(Q) && quizLocal(C) -> quizCheck(C)
```

It composes indexed structural soundness with the existing quiz definition. It
is currently admitted once before reading any input. No graph, quiz or match is
admitted. Replay proves both hypotheses and applies this interface directly to
produce the native fact `true = quizCheck(C,C)`. There is no intermediate
`true = structureCheck(D,D)` fact or execution of the old structural checker.
The old definition remains in the vocabulary because the consumer statement is
unchanged, not because it is evaluated.

The untrusted proposer constructs incidence/position witnesses from D's constructor
tables. Missing candidates become zero and must pass actual bounds/lookup checks;
proposal dictionaries or searches never discharge an obligation. The original D
is used as a kernel subterm of Q, so the interface cannot silently check a different
source. The candidate definitions themselves and their constancy proofs are
recorded and counted.

Actual native results are cached by `(function, first argument, second argument)`.
The direct engine validates those endpoints before retaining a resolver's theorem.
Repeated identical quizzes reuse that actual fact. Different quizzes on the same
D share its indexed structural proof while checking their local data separately.
No catalog label or metadata name identifies source maps.

`GroundCheckFamily` optionally specifies the source checker and local checker.
The default family path uses only prepared native application recipes. Unknown
operations fail; there is no fallback to the old evaluator. The compiler follows
reachable primitive recurrence bodies before input, instead of compiling every
fold registered in a family. Some unused folds describe quantified semantic
conclusions and must not be treated as computational programs.

## Cost and sharing

Matched inputs and binaries, both checkers passing. MB is decimal, uncompressed.
The first two rows use dependency-pruned export; the last uses raw streaming on
both sides, so its step count is not comparable to an optimized export.

| Workload | Legacy steps | Direct steps | Legacy bytes | Direct bytes |
|---|---:|---:|---:|---:|
| Four quizzes: cf001, cf003, cf006, cf219 | 2,882,654 | 612,655 | 34,280,284 | 6,603,796 |
| First four guarded bounds | 5,021,506 | 1,795,094 | 63,344,942 | 21,339,779 |
| Complete fifth guarded bound, raw | 30,022,224 | 8,367,826 | 439,133,845 | 128,729,274 |

Generated calls respectively decrease 3,986,968 -> 768,440;
6,723,386 -> 2,169,067; and 30,022,218 -> 8,367,820. The six extra raw steps are
recording setup outside the reported builder interval.

The large case has 293 DAG nodes, 29 matches and 13 oriented source graphs.
It checks each source once and reuses 16 entire quiz results. Its measured direct
subcosts are 1,889,520 calls for source construction/checking, 140,957 for local
quiz checks, and 4,142 for constant setup/consumer transport. These are subsets
of total evaluation, not additional costs. Most remaining work is local-bound
arithmetic/interval/DAG processing, not structural verification.

Source reports distinguish `source_checks`, reuse by a different quiz
(`source_reuses`), and direct-cache hits on whole quizzes (`external_hits`).
The regression with two different postorders plus a duplicate checks one source,
two local quizzes and sharing of the repeated result. A mutated source after a
valid source is rejected, preventing accidental cross-source reuse.

The application cache uses a hash table with exact three-symbol equality.
Changing from the ordered map preserves dump and certificate hashes on the large
raw run, while reducing CPU from 7.95 to 6.80 seconds and peak RSS from
1,041,284 to 986,888 KiB. No theorem is identified merely by its hash.

There is still a resource tradeoff on this larger raw workload. In the final
matched trial, legacy/direct CPU was 5.43/6.43 seconds, RSS 830,608/987,432 KiB,
and generator slots 5,885,721/6,099,265. Direct generation is slower there despite
the much smaller certificate, because it retains many small application facts.
For the smaller workloads, CPU improves 1.63 -> 0.60 and 2.93 -> 2.06 seconds;
RSS improves 454,016 -> 171,412 and 790,692 -> 460,076 KiB. Individual timings vary.
Do not claim that fewer kernel calls automatically make the host program faster.

Reports: `build/four-color/source-comparison-final/comparison.json`.
The hash-cache comparison is in `source-last-bound-v1` and
`source-last-bound-hash-v1`. Large dumps/proofs are removed after both checks.

## Full 633-quiz catalog

All 633 original catalog quizzes passed both the kernel checker and independent
checker. Every input hash and source-catalog hash matches the historical legacy
run. These are separate fresh recordings, including repeated preparation; this
is the quiz/structural obligation, not the complete four-color proof.

| Measure | Legacy | Native |
|---|---:|---:|
| Generated calls | 1,179,004,458 | 220,336,187 |
| Exported steps | 788,252,176 | 180,709,172 |
| Certificate bytes | 9,296,945,929 | 1,973,249,008 |
| Generation/export CPU seconds | 489.99 | 168.89 |
| Kernel checking CPU seconds | 41.18 | 9.34 |
| Independent checking CPU seconds | 40.08 | 9.25 |
| Maximum generator RSS (KiB) | 290,292 | 114,912 |
| Maximum theorem slots per run | 515,344 | 392,432 |

This removes 81.3% of generated calls, 77.1% of exported steps and 78.8% of
certificate bytes. The baseline uses an older binary; the smaller matched
comparisons above use identical current binaries for both modes. Reports and
hash comparison: `build/four-color/source-quiz-catalog-v1/{summary,comparison}.json`.
All large certificates and snapshots were deleted after checking. Workspace
usage remains about 2.3 GB.

## Verification and usage

```
make -j2 check-four-color-native-consumers
make -j2 check-four-color-legacy-consumers
python3 prover/four-color/experiment/quiz-replay.py \
  --names cf001,cf003,cf006,cf219 --output build/four-color/NEW-QUIZZES
python3 prover/four-color/experiment/guarded-bound-replay.py \
  --raw --last-bound --output build/four-color/NEW-GUARDED-BOUND
```

The default tests cover all seven quiz constructors (16 mutations), nine matches
including reflections/skew questions (11 mutations), six plain bound DAGs and
15 semantic samples (17 mutations), and guarded map/vector/sample proofs
(20 mutations plus wrong reflected source and loss of exclusion premises).
Both checkers run. The added sharing test independently checks different
postorders of the same quiz and rejects a corrupted second source. Legacy suites,
standalone direct/indexed structure suites and scoped-presentation regressions
also pass.

The quiz inventory is 66 fixed schemas versus 63 in legacy mode; matches 68/65;
guarded bounds 158/155. Three extra schemas are the net change after removing
old structural fold recurrences and introducing indexed recurrences and the
single shared quiz interface. Plain local bounds retain 104 schemas, or 103 for
semantic samples. These are admission counts, not counts of proved global lemmas.

## Native component assembly

Hubcap and presentation assembly now use the native backend by default. Their
semantic conclusions, fixed schemas, guards, and input formats are unchanged.
No additional assembly admissions were introduced. The net three-schema change
from legacy comes from the indexed source interface described above.

For each fixed rule `P(v) -> Q(v)`, the component builder proves the concrete
premise, applies that rule, and retains `true = Q(v,v)`. The direct compiler
marks Q as external and compiles P as a root. Evaluation of Q retrieves that
actual retained fact; an absent fact is an error. It never tries to evaluate
Q's quantified body or creates a fact from its metadata. Both the publisher and
the direct engine check the full kernel endpoints. Final consumer transport
continues through the existing schemas, retaining every exclusion/forcing guard.

Between completed hubcaps, selective cache trimming releases application facts
except source/quiz and component conclusions, indexed-check roots, list lengths,
small numeric/interval calculations, and the existing selected operation families.
Trimming while a native application is active is rejected. Cached facts are
retained kernel theorems; source-witness identifiers are not proof evidence.
The assembly callbacks deliberately remain outside native evaluation, so they
cannot discard a borrowed fact still being consumed by a recursive application.

The native and legacy consumer test targets now include hubcap, unscoped and
scoped presentation tests. They check both export modes, both checkers, repeated
components after trimming, and reject 15 invalid hubcap witnesses, 20 invalid
unscoped presentations and 31 invalid scope/transform cases. Native fixed-schema
inventories: 175 hubcap, 180 unscoped presentation, 184 scoped presentation.
These remain admissions, not proved mathematical theorems.

### Matched assembly measurements

Each pair uses identical input and binary hashes. Small fixtures use optimized
export; reference runs stream raw steps. All eight certificates passed both
checkers and were then removed. Reports:
`build/four-color/native-assembly-comparison-v1/comparison.json`.

| Case | Generated calls, legacy → native | Exported steps, legacy → native | Bytes, legacy → native |
|---|---:|---:|---:|
| Small hubcap | 1,086,425 → 269,034 | 821,114 → 204,083 | 9,201,163 → 2,133,181 |
| Small scoped presentation | 1,116,901 → 280,430 | 844,057 → 211,489 | 9,484,949 → 2,223,173 |
| First reference hubcap | 34,993,191 → 9,879,829 | 34,993,197 → 9,879,835 | 515,401,417 → 153,974,352 |
| First actual Similar branch | 52,567,202 → 14,712,127 | 52,567,208 → 14,712,133 | 799,200,903 → 222,603,741 |

For the Similar branch, generation/export CPU falls from 11.28 to 9.85 seconds;
peak RSS from 1,135,784 to 837,656 KiB; theorem-space high-water from 8,321,498 to
5,035,834 slots. Trimming releases 9,885,088 temporary native applications across
three hubcaps. The final cache holds 732,442 entries before final cleanup.
There are 21 source checks, 46 external-fact cache hits, and zero runtime unfolds.

The standalone first hubcap still has a retention tradeoff: CPU 8.62 → 8.00 s,
RSS 997,172 → 1,038,064 KiB, slots 6,713,672 → 7,322,309. It has no between-hubcap
boundary, so native application facts accumulate within the five local bounds.
This is within the unchanged 1.5 GiB limit but is not a memory improvement.

The Similar branch's generated component costs are 14,556,017 for the 17
local-bound inductions, 493 for their map transports, 12,330 for three weighted
cover proofs, 435 for count-to-score assembly and 87 for score composition.
Source structure (3,150,494), local quiz checks (242,092), and source transport
(6,170) are **included** in those local-bound costs, not additive. Native recipe
preparation is 33,017 calls; total Boolean/native preparation is 34,285.
Likewise the report's `component_calls` is included in `evaluation_calls`.
The remaining cost is predominantly finite local-bound checking, not semantic
component transport.

Verification log: `build/four-color/native-assembly-all-tests.log`.
The existing recipes, exact endpoint failures and independent checkers made
integration straightforward. The main friction is cache granularity: retention
is still coarser than a local-bound DAG's last use. Do not silently count freed
applications as eliminated kernel steps; only theorem slots are released.

[TypedRefinements.md](TypedRefinements.md) now covers typed fan checks and the
reference base fallback. The next obligation is complete leaf witnesses and full
presentation import (see Current.md). Native assembly is integrated; the global
mathematics and full unavoidability coverage remain unfinished. Further cache
work should be driven by a measured memory/cost issue, not delay that coverage.
