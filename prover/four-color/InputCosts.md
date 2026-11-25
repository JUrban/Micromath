# Direct counterexample filters (cf219)

The integrated computation now derives Kempe exclusions directly in the form
consumed by LRAT replay. It keeps one common assumption `C`:

```
C = counterexampleOccurrence && normalizedProperContractedColoring
```

This is the same challenge as in [DiagramCertificate.md](DiagramCertificate.md).
`C` is not the conjunction of all the theory clauses. The ordinary mathematical
connection to a least counterexample remains an obligation in
[DiagramAssembly.md](DiagramAssembly.md). No such theorem has been added to the
ordinary library by this optimization.

## Block observations and reuse-based layouts (2026-11-20)

The four proposed follow-ups were investigated in order on the **same cf219
witness, clauses and LRAT**. The admitted prefix is unchanged at 70,986 equations;
all new observer recipes are proved during recording.

| Cumulative implementation | Generated calls | Exported steps | Certificate bytes |
|---|---:|---:|---:|
| Previous complete result | 4,514,446 | 3,919,465 | 57,651,640 |
| Block-based observations, fixed five-label layout | 4,385,684 | 3,743,529 | 55,408,120 |
| Reuse-based positional layout | **4,292,879** | **3,626,169** | **53,677,462** |
| Demand-driven RUP inheritance (rejected) | 4,292,801 | 3,626,169 | 53,677,462 |

The retained changes save **293,296 exported steps (7.5%)**, **3,974,178 bytes
(6.9%)**, and **221,567 generated calls (4.9%)**. Peak theorem slots fall from
1,216,874 to **1,040,067**. Both main and independent checkers pass, including
raw streaming. No ordinary-theory mathematical claim has been added.

### 1. Consume blocks in the boundary observer

Previously, observation unpacked each five-label list block into single-label
views, applying the observer law separately at every position. The new recipe
is prepared per observer state and prefix constructor. It composes the admitted
single-label equations into a proved block equation, then specializes this at
the actual suffix. The output is still the exact right-associated literal-filter
tree consumed by SAT: there is no new SAT input format or conversion pass.

Use the block path for boundary-order observations; when a reused clause needs
an output-order permutation, the single-label path handles the ordered prefix
and can switch to blocks once the remaining order is unchanged. This preserves
the earlier single-use optimization.

At fixed five-label width, preparation takes **17,960 calls**, included in
430,015 observation calls (previously 558,308). The full certificate saves
175,936 steps. With the selected mixed layout, preparation falls to **7,169**
and observation costs **374,899 generated calls**. Export tag 10 retains
**292,081 steps**, versus 482,865 before these changes. The counters overlap:
block preparation is part of observation composition, not an additional cost.

`diagram-replay.py` enables this path by default. Set
`MICROMATH_DIAGRAM_BLOCKS=0` for the original single-label observer. Regression
checks cover both paths, raw/pruned export, reordered/reused inputs and malformed
witness rejection.

### 2. Choose a shared positional layout from reuse

The untrusted planner considers blocks of one through six labels. At each
position it estimates distinct transducer applications and the shared recipes
needed for each possible length; dynamic programming chooses the lowest summed
estimate. It charges recipe preparation as well as applications. This is an
approximation, not an optimality claim: cross-position sharing, bounded cache
collisions, count/observer/seed work and proof pruning are checked by the full
measurement afterward.

For cf219 it chooses **5,3,2,1,1,1,1**, rather than 4,5,5. The same layout is used
for every input and result list, so a flipped list still has the exact node of
its predecessor. There are no per-use conversions between representations.
The short tail blocks avoid many cold long-prefix recipes: flip preparation
falls from 238,443 to 144,185 calls, although block applications rise from
433,137 to 446,064. The full proof, including seed/count/observer effects, is
smaller by a further 117,360 exported steps.

The driver defaults to this planning step. It takes **1.45 seconds**, with zero
kernel operations. Reuse `--block-layout 5,3,2,1,1,1,1` to skip planning on later
runs. `--fixed-blocks --block-size 5` restores the old uniform-width behavior.
The low-level flip tool retains its old default; mixed and adaptive layouts are
explicit options there. Raw/pruned regressions also cover mixed layouts,
identity tails, cache collisions, and rejection of an incorrect total length.

### 3. Demand-driven RUP inheritance: rejected

The trial kept assumption availability unchanged but delayed the kernel proof
of inheritance until its first use. Parent facts were materialized before
opening a child scratch scope, and a sparse undo log restored pending facts.
Both checkers and the nested/deleted/historical-unit regressions passed after
adjusting cost instrumentation to account for deferred work outside the hot
application count. Kernel validation was unchanged.

All 99,604 inherited fixed points were still needed: lifting remained 199,208
calls. Only construction ordering changed enough to save **78 generated calls**;
exported steps and bytes were identical. The extra lifetime machinery was
removed. The eager two-substitution inheritance remains in use.

### 4. Shared groups of Kempe premises: census, no packaging added

`experiment/premise-reuse.py` measures predecessor groups without kernel calls.
On the same 43,688 derived boundaries:

* The existing balanced conjunctions contain 122,309 all-predecessor subgroups;
  121,772 are distinct, leaving only 537 repeated uses.
* Of 79,792 two-predecessor groups, only 528 repeat the same ordered pair.
  Ignoring order increases this to 1,558 repeats, but then Boolean permutation
  and transport costs must be paid.
* Across **all** co-occurring pairs (allowing a different grouping), the maximum
  frequency is six. A greedy disjoint regrouping finds just 498 pairs used at
  least four times, with 2,110 uses altogether. This is a heuristic census,
  not a bound on every possible abstraction or regrouping.

Preparing a combined predecessor fact is not enough: each use must also
transport the tuple of flip outputs and connect it to the cover's conjunction.
With this low reuse, there is no demonstrated advantage over one substitution
per transport and one per conjunction node. No speculative packaging lemmas
were added. The census and its reproduction tool are retained for other diagrams.

### Complete measured result

| Generated work | Calls |
|---|---:|
| Seed checking and compatibility | 556,383 |
| Counts | 79,615 |
| Flips, including recipe preparation | 1,035,062 |
| Predecessor goodness transport | 213,110 |
| Joining premises | 213,110 |
| Closing consequences | 131,132 |
| Observations, inputs, SAT and final assembly | 2,064,467 |
| **Total** | **4,292,879** |

The last row includes 374,899 observation calls, 143,877 native input/cofactor
calls, and 1,328,463 SAT replay calls. These are generated counters, not separate
exported contributions.

Reports: `build/four-color/next-final/summary.json` (automatic layout),
`build/four-color/next-final-explicit/summary.json` (same layout supplied),
`build/four-color/next-final-raw/summary.json`, and
`build/four-color/next-premise-reuse.json`. With the saved layout, pruned
construction/export is **3.43 s / 709,100 KiB RSS**; automatic planning brings
the total to **4.87 s**. Raw streaming is **1.56 s / 286,700 KiB**, exporting
4,292,879 steps / 62,450,480 bytes. These are individual local timings, not
statistical benchmarks. Large artifacts and regenerated witnesses are removed.

The scoped recipe representation and generated/exported counters helped choose
between the trials. The remaining profiling limitation is that a single tag
still combines flip/count/seed work; the existing explicit phase counters give
generated costs, but do not partition shared exported dependencies. Further
work should sample other hard diagrams before extrapolating this layout result.

## Closing, block recipes and RUP transport (2026-11-20)

The next optimization keeps the same problem, SAT clauses and LRAT. The first
six rows also use exactly the same Kempe witness; only the last reselects its
predecessor DAG using the revised operation costs. All new recipe preparation
is included. Both checkers passed every retained variant.

| Cumulative implementation | Generated calls | Exported steps | Certificate bytes |
|---|---:|---:|---:|
| Previous single-use input baseline | 5,022,645 | 4,397,179 | 64,257,712 |
| Pull back True through the count fact | 4,891,715 | 4,266,247 | 63,123,094 |
| Five-label blocks | 4,719,403 | 4,123,602 | 60,736,624 |
| Direct filter exchange for inherited RUP facts | 4,769,410 | 3,934,791 | 57,940,902 |
| Larger bounded exchange cache | 4,530,409 | 3,934,791 | 57,940,902 |
| Direct complement elimination on RUP exit | 4,533,562 | 3,932,036 | 57,838,422 |
| Revised witness cost model | **4,514,446** | **3,919,465** | **57,651,640** |

This saves **477,714 exported steps (10.9%)**, **6,606,072 bytes (10.3%)**
and **508,199 generated calls (10.1%)** against the baseline.
The new witness uses 43,688 derived boundaries and 213,110 predecessor uses.
It slightly increases those counts but shares the evaluation recipes better.
Its search takes 19.5 seconds separately from certificate generation.

The mathematical interface families are unchanged. For the fixed-witness rows,
the admitted prefix remains 70,470 equations. Reselecting witnesses requests
additional instances of the same generic cover/flip interfaces: 70,986 equations
(376 more covers and 140 more flip transitions). These experimental interfaces
still need ordinary-theory proofs. No concrete target goodness is admitted.

The retained changes are:

* **Closing:** given `True = p(L,L)`, substitute twice into the cached law
  `True = True(p,p)`, using `True = True(True,True)`. This gives
  `True = True(L,L)` in one kernel call. Closing a Kempe consequence now takes
  three calls instead of six, plus **68 preparation calls total**. The count
  proof is reused rather than generically instantiating constancy at each list.
* **Five-label recipes:** larger proved blocks reduce flip traversal enough to
  pay for their preparation. On the fixed witness, flip calls fall from
  1,259,851 to 1,082,614, including preparation rising from 143,160 to 252,459.
  Six-label blocks were worse (4,402,919 exported steps with the old RUP
  transport), so the integrated driver defaults to five.
* **RUP inheritance:** let `M = f(X,M)` and `N = neg(X,M)`. Prepare the direct
  exchange `neg(X,f) = f(X,neg)` once per filter pair. Two substitutions yield
  `N = f(X,N)`. This removes tuple packing, projections and Boolean reshaping.
  In the final run, inherited facts cost 199,208 calls; context entry costs
  26,008, and shared schema preparation 100,204. These are generated counts.
* **Bounded reuse:** a non-evicting 32,768-entry exchange cache avoids repeated
  recipe construction. On the fixed witness it eliminates 239,001 generated
  calls with byte-identical certificate size, and reduces measured exporter
  time from 4.42 to 4.07 seconds. It stores no context-dependent facts.
* **RUP exit:** use `positive = diff(C,negative)` directly with
  `M = C(X,M)` and `False = negative(X,M)`, avoiding an intermediate positive
  application and an OR partition. This saves another 2,755 exported steps.

The pair-specific RUP strategy is enabled by `diagram-replay.py`, not by the
shared SAT backend globally: on larger variable sets its preparation could be
more expensive than the existing per-literal tuple recipe. Set
`MICROMATH_FILTER_LAZY_EXCHANGE=0` to compare the old transport. Both strategies
are tested on raw/pruned proofs, both literal polarities, nested and deleted
clauses, historical units, duplicate literals and deep replay; the lazy tests
also pass without embedded-CNF filters.

Final generated-cost partition:

| Work | Calls |
|---|---:|
| Seeds | 548,401 |
| Counts | 95,132 |
| Flips (including 238,443 recipe preparation) | 1,066,111 |
| Predecessor goodness transport | 213,110 |
| Combining goodness premises | 213,110 |
| Closing (including 68 preparation) | 131,132 |
| Observations, input preparation, SAT and final assembly | 2,247,450 |
| **Total** | **4,514,446** |

Within the last row, SAT replay is 1,328,037 calls, native observation evaluation
558,308, and native cofactor preparation 143,877. Costs of shared exported
subproofs cannot be partitioned by these generated counters. Transport and
joining remain one call each per predecessor; further savings there would need
shared larger premise packages or fewer predecessor dependencies, rather than
another local rewrite shortcut. Flip evaluation and SAT replay remain the
largest measured phases.

Reports: `build/four-color/closing-final-verified/summary.json` and
`build/four-color/closing-final-raw/summary.json`. Pruned generation/export:
**3.95 s / 881,952 KiB RSS**; raw: **1.64 s / 316,232 KiB**, exporting
4,514,446 steps / 65,356,664 bytes. Peak slots **1,216,874** (up 5.5% from
1,153,936); this improves certificate cost, not theorem-slot usage. Timing is
from individual local runs, not a statistical benchmark. CaDiCaL takes about
0.11 seconds. Large artifacts and regenerated witnesses are removed after checks.

Reproduce using the updated witness command in
[DiagramCertificate.md](DiagramCertificate.md). The old witness model remains
available with `--evaluation-block-size 4 --closing-cost 6`; the recommended
model is `--evaluation-block-size 5 --closing-cost 3`. It is an untrusted cost
heuristic; all selected witnesses are checked in the resulting kernel proof.

## Single-use theory inputs (2026-11-20)

The retained implementation optimizes certificate steps/bytes, including all new
recipe preparation. On the **same cf219 witness, clauses and LRAT proof**:

| Implementation | Generated calls | Exported steps | Certificate bytes |
|---|---:|---:|---:|
| Previous output-ordered default | 5,254,280 | 4,558,735 | 66,414,267 |
| Previous boundary-order alternative | 5,566,425 | 4,524,100 | 65,963,909 |
| Shared diagonal transition recipes | 5,039,022 | 4,432,655 | 64,684,353 |
| Final single-use input path | **5,022,645** | **4,397,179** | **64,257,712** |

The final result saves 161,556 exported steps and 2,156,555 bytes against the
previous default; it also beats the previously smaller boundary-order proof.
Both the kernel checker and independent C checker pass. The admitted prefix is
unchanged (70,470 equations); no new semantic assumption was introduced.
Reports: `build/four-color/native-final-verified/summary.json` and
`build/four-color/native-final-raw/summary.json`. Pruned generation/export took
4.92 s / 878,596 KiB peak RSS. Raw streaming took 2.49 s / 315,956 KiB, exporting
5,022,645 steps / 72,441,692 bytes. Peak theorem slots: 1,153,936; this is not a
slot-count improvement. Large dumps, certificates and regenerated witnesses are
removed after the checks.

There are 8,660 single-use native inputs: 3,535 used to infer a literal and 5,125
used to close a contradiction. Another 208 inputs are reused. The changes are:

* Prepare each observer transition in diagonal-filter form once. Substituting
  the same tail fact twice replaces repeated conversion through `And(p,tail)`.
  The result retains the original kernel node; no observer-application copy is
  introduced.
* For a single-use unit input, consume the observer's actual equation
  `false = And(true,F)` directly through `sat_lrat_add_filter_unit`. A cached
  per-literal dual law absorbs `And(true,...)`. Derive only the demanded
  cofactor fixed point, not an intermediate whole-clause zero theorem.
* Keep these inputs in shared boundary order until extracting the cofactor.
  Eager output ordering duplicated some observer evaluations and exported more
  steps. Reused inputs retain the output-ordered interface.
* Retain a bounded cache of literal-pair exchange equations. Its entries never
  evict during a session, so a recursive caller cannot lose a borrowed theorem.
  On cf219: 23,034 hits, 2,578 misses, capacity 4,096. No context-specific facts
  or mutable clause trees enter this cache.
* Retire native input certificates after their last planned use, respecting
  deferred-replay pins. Logical clause records remain available.

For a 14-literal clause, the resulting unit application is **13 kernel calls**:
12 substitutions combine its 13 known complemented-literal fixed points, and
one substitution applies the prepared cofactor law. Measured: 3,535 applications
/ 45,955 calls. The 5,125 single-use conflict applications take 90,673 calls
(including closing the mask equality). Neither number includes preparation;
global fact materialization was zero for these uses in this run.

The full preparation/replay accounting is:

| Work | Generated calls |
|---|---:|
| Shared observer evaluation and goodness application | 551,771 |
| Native input/cofactor preparation, including shared recipes | 143,877 |
| SAT replay, all inputs and learned clauses | 1,513,901 |

The single-use application numbers above are subsets of SAT replay, not extra
costs. Remaining seed/family/Kempe construction is measured separately in the
report. Exported costs cannot be partitioned per clause because facts are shared.

Two alternatives were rejected and removed: an observer-application proof
program (4,603,288 exported steps), and its diagonal version (4,471,903), which
lost against the shared-node transition path. A separate use-time complement
conversion also saved only 368 exported steps; the direct observer-to-unit
interface supersedes it. These are not selectable production backends.

`MICROMATH_DIAGRAM_UNIT=0` compares the ordinary native zero interface;
`MICROMATH_DIAGRAM_BOUNDARY_ORDER=1` also leaves reused inputs in boundary order.
The final default needs neither switch. Regressions cover native unit inputs at
first/middle/last source positions, wrong proof shapes and permutations, repeated
use rejection, raw kernel replay, and the full diagram's two independent checks.
Run `make check-four-color-assembly`, `make check-sat-filters`, and
`make check-sat-filters-embedded` **sequentially**: the last target recursively
builds/runs the second and should not race it when linking test binaries.

## Proof interface

For a SAT literal `l`, write `p_l` for the complement of its atom, evaluated on
the two projections of the packed input. Define its binary filter by

```
F_l(X,Y) = (C(p0(X),p1(X)) && p_l(X)) && Y.
```

A clause `l0 || ... || ln` is imported as a kernel equation

```
false = F_l0(X,F_l1(X,...F_ln(X,Y))).
```

The native observation transducer evaluates a proved good boundary directly to
this composition, including the selected palette permutation. Its generic
observation law says that a good boundary annihilates this counterexample filter
for every mask `Y`. The concrete equality is derived using the checked boundary
fact and the transducer equations. There is no intermediate OR-clause proof.

`sat_lrat_add_filter` reconstructs the exact composition from the declared signed
literal array and checks the supplied kernel theorem's endpoints. It retains
that theorem and the prepared filter structure. LRAT propagation then uses the
same filter backend as ordinary SAT. Graph/lex constraints and the new broad
interior-family clauses still enter through ordinary clause absorption.

The generic transducer and observation equations are **admitted experimental
interfaces**, replacing the previous clause-form observer. Their proofs are
not included in these costs. No concrete good boundary or native clause theorem
is admitted. Both the kernel and independent checker validate the complete
certificate relative to the explicit admitted prefix (70,470 equations).

## Broader initial clauses

One generic fixed-graph extension interface takes an arbitrary interior coloring:
if its interior edges are proper, `C` implies a boundary collision. Specializing
it to an actual witness proves a positive clause saying that some boundary
vertex has a color forbidden by that witness. This excludes every compatible
boundary at once. Its expression is built in the exact final SAT clause order,
so specialization needs only Boolean simplification, not reordering a large OR.

cf219 has 768 palette-expanded interior witnesses; SAT needs 148 of their broad
clauses. Deriving those clauses costs 207,539 calls. The smaller SAT problem has
35,076 input clauses and 19,684 RUP additions (whole learned clauses). Its LRAT
is 2,656,006 bytes. Native and clause-input comparisons use this same problem
and LRAT. Selection retains 58,576 of the 58,696 supplied boundary derivations,
including the ancestors of the 8,472 required Kempe targets.

## Full measured cost

All rows use the same one-pass shared-cost witness. Preparation and theory-to-SAT
conversion are included; proof export removes unused dependencies.

| Integrated mode | Generated calls | Exported steps | Proof bytes |
|---|---:|---:|---:|
| Original individual clauses | 13,363,746 | 8,233,003 | 116,950,104 |
| Broad initial clauses, shared observation, dependency selection | 10,454,250 | 6,625,215 | 94,771,554 |
| **Direct counterexample filters** | **6,874,529** | **4,603,988** | **66,993,447** |
| Direct filters, raw streaming | 6,874,529 | 6,874,529 | 96,387,491 |

The direct-filter change saves 30.5% of exported steps and 29.3% of certificate
bytes against the comparable broad-clause path. Compared with the original
integrated result, the reductions are 44.1% and 42.7% respectively.

Generated calls in the native result partition as follows:

| Work | Calls |
|---|---:|
| Seed proofs and copies | 535,214 |
| Kempe count/flip/transport/combination | 2,060,654 |
| Direct native observation evaluation | 857,774 |
| Native filter structure preparation/import | 1,210,986 |
| Broad interior-family clauses | 207,539 |
| Extracting graph/lex SAT premises | 6,962 |
| SAT replay, including remaining ordinary-input conversions | 1,992,603 |
| Other shared preparation and final assembly | 2,797 |
| **Total** | **6,874,529** |

Before direct filters, 4,881,847 of the 6,750,599 calls labeled “SAT replay” were
actually input conversion. Afterwards, ordinary-input conversion costs 130,880
calls for 392 converted inputs. This does **not** mean that input handling now
costs only 131k: the native evaluation and filter preparation above cost another
2,068,760 calls. The improvement is measured in the complete certificate, not
merely a transfer between counters. Hot filter applications cost 379,378 calls
in both runs; SAT propagation itself was not the main bottleneck.

Pruned export takes 7.28 s, compared with 6.70 s before direct filters. Peak RSS
falls from 1,079,748 to 991,820 KiB; theorem-slot high water **rises** from
1,195,429 to 1,493,741. This is a certificate-size improvement, not a speed or
slot-count improvement. Raw export takes 2.40 s with 347,368 KiB peak RSS.
Main and independent checking take about 0.49 and 0.46 s for the pruned result.
These exporter times exclude witness search, SAT-input generation (1.54 s),
CaDiCaL (0.22 s), and the separate host LRAT audit.

Reports are under `build/four-color/{diagram-cf219-selected,broad-cf219-profile,
native-cf219-1,native-cf219-stream}/summary.json`. The driver removes large proof,
dump, CNF and LRAT artifacts after checking; small logs and admitted-prefix
inventories remain. This is one configuration, not a new measured catalog total.

## Follow-up: omit unused composite forms

Native input now uses `filter_compose_unfolded`, the same definition-only
constructor used for evaluation cofactors. The imported tree is a right spine
with literal left children, and its literals have distinct filter symbols.
Consequently, orientation only shuffles literal filters, whose forms are cached;
composite predicate normal forms and unary certificates are never needed.
Evaluation, CNF containment and zero closing use the composition definitions.
This is narrower than a general lazy-normalization framework: ordinary input
conversion and consumers needing full forms retain the existing constructors.

No admission, SAT problem, LRAT, observation evaluation or challenge changed.
The eager baseline was rebuilt and rerun from the same regenerated witness.
All four complete pruned/raw runs passed both checkers.

| Metric | Eager native preparation | Definition-only preparation |
|---|---:|---:|
| Native input preparation calls | 1,210,986 | **458** |
| Total generated calls | 6,874,529 | **5,663,586** |
| Pruned exported steps | 4,603,988 | **4,603,905** |
| Pruned certificate bytes | 66,993,447 | **66,992,513** |
| Raw certificate bytes | 96,387,491 | **80,892,775** |
| Theorem-slot high water | 1,493,741 | **1,146,284** |
| Pruned exporter wall seconds | 5.00 | 4.52 |
| Pruned exporter peak RSS, KiB | 989,172 | 895,948 |
| Raw exporter peak RSS, KiB | 346,068 | 313,952 |

Generation drops 17.6%, slots 23.3%, and raw certificate size 16.1%. Pruned size
barely changes: export was already discarding the redundant forms. Raw wall time
was 2.43 s for the eager run and 3.35 s initially / 2.22 s on repetition for the
candidate. Prefix preparation also varied from 0.54 to 0.86 s despite unchanged
work, so treat timings as individual observations, not a stable speedup claim.
The candidate is worthwhile for its measured work, slots and streaming savings.

Reports: `build/four-color/{lazy-native-eager-repeat,lazy-native-cf219,
lazy-native-eager-stream,lazy-native-stream,lazy-native-stream-repeat}/summary.json`.
The remaining theory-to-SAT cost is 857,774 native observation calls plus 458
import calls. SAT replay is 1,992,188 calls (415 fewer); Kempe costs are unchanged.
Further certificate-size work must target the retained observation or orientation
proofs, not the now-eliminated composite preparation.

Regressions include all three output positions of a native ternary clause,
subsequent binary propagation, raw kernel replay, endpoint/sign rejection, and
the existing independently checked native four-color fixtures. Both normal and
embedded SAT regression suites pass.

## Observation evaluation breakdown

A more detailed counter splits the remaining 857,774 calls without changing
proof construction (generated/exported counts and certificate size unchanged).
The measured run is `build/four-color/observation-profile/summary.json`.
Both checkers pass; fixture tests check that the counters partition the total.

| Observation work | Generated calls |
|---|---:|
| Expose single-label views of block-encoded lists | 54,085 |
| Compose the suffix filter and adapt it to the transition's And form | 402,217 |
| Instantiate the one-label transition, including diagonal constructor view | 206,376 |
| Substitute proved goodness and evaluated observer into the semantic law | 62,076 |
| Prove left-True identity, cancel True && F, return the zero equation | 133,020 |
| **Total** | **857,774** |

There are 8,868 required palette-image observations and 51,594 uncached
(state,list) evaluations. State includes boundary position, cumulative edge color,
and palette. The counter reports 8,858 cache hits; one hit reuses the complete
remaining suffix. Each state transition costs exactly four calls; each final
semantic application seven and each Boolean finishing sequence fifteen.

The observer decodes edge-color differences (three possible nonzero XOR labels)
into vertex-color tests. It does not rerun Kempe search. A boundary's existing
goodness proof is reused, including across palette images. The resulting filter
is a composition of (C && vertex-has-color) filters, whose zero theorem is the
input expected by SAT.

Candidates, not measured improvements yet: prepare the left-True finishing law
once instead of deriving it via identity and commutativity for every image;
compile transitions into composed-filter form to avoid repeated And/composition
conversions; investigate shared block transitions only if their preparation pays
for itself. The existing flip engine's block recipes are not automatically an
observer recipe because the observer also depends on position and palette.

## Direct LRAT-ordered observations

The native observer now asks `sat_lrat_filter_order` for the output positions
recorded by LRAT planning. Its result is a stable right-associated filter chain:
requested outputs first, then the remaining literals in boundary order. The
producer evaluates the boundary observer directly to that node and imports its
zero equation with `sat_lrat_add_filter_ordered`. SAT validates the complete
position permutation and exact equation; no literals or conditions are dropped.
The declared clause and the LRAT remain unchanged.

Evaluation proceeds from the tail. An active head is prepended. A passive head
is inserted after the active prefix of the already evaluated suffix, using a
shared, **proved** literal-filter commutation lemma:

```
H_a(X,H_b(X,Y)) = H_b(X,H_a(X,Y)).
```

The proof of this lemma uses the existing Boolean associativity/commutativity
laws and the actual literal-filter definitions. It is prepared once per required
literal pair. Each concrete insertion uses kernel substitutions and composition
definitions. There is no completed boundary-order filter theorem followed by a
whole-clause conversion. A selected prefix already in boundary order shares the
ordinary suffix-cache entry instead of duplicating its evaluation.

The semantic observation law is applied with a direct kernel substitution;
there is no general template-instantiation walk. The left-True identity is now
prepared once, reducing final simplification from 15 to about 6 calls per image.
All new recipes are proved during recording. The experimental admitted prefix
still has 70,470 equations, with no new semantic assumptions.

Same witness, same 35,076 clauses and 19,684 RUP additions:

| Mode | Generated calls | Pruned steps | Proof bytes |
|---|---:|---:|---:|
| Previous definition-only import | 5,663,586 | 4,603,905 | 66,992,513 |
| Direct semantic application/shared identity, boundary order | 5,566,425 | **4,524,100** | **65,963,909** |
| **Direct LRAT-ordered observation (default)** | **5,254,280** | 4,558,735 | 66,414,267 |

The requested order changes 3,726 of 8,868 needed palette-image exclusions.
SAT orientation preparation falls from about 543k calls to 99,276. Observer work
rises from 760,234 to 894,024 compared with the equally simplified boundary-order
path; nevertheless total generation falls by 312,145. Pruned export is 34,635
steps / 450,358 bytes larger than that comparison because some of the previous
orientation work was discarded. This is an explicit generation/certificate
tradeoff, not a claim that ordering minimizes the pruned proof.

The ordered run's 894,024 observation calls comprise 54,085 list-decomposition,
524,599 composition, 217,784 transition, 44,340 semantic substitution and 53,216
finishing calls. Shared commutation preparation costs 25,644 calls **within**
composition. Native import still costs 458 calls. There are 54,446 evaluated
state/list/order entries, versus 51,594 for boundary order: some suffix sharing
is lost when different clauses request different output positions.

Pruned exporter: 4.79 s, 892,400 KiB RSS, 1,152,874 theorem slots. Raw exporter:
5,254,280 steps / 75,215,159 bytes, 2.14 s, 319,492 KiB RSS. Both modes pass the
main and independent checkers. Reports:
`build/four-color/ordered-native-final{,-boundary,-stream}/summary.json`.
As before, timing observations vary with the environment.

Default invocation is unchanged. Set `MICROMATH_DIAGRAM_BOUNDARY_ORDER=1` to
reproduce the comparison while retaining direct semantic application and the
shared finishing lemma; `0` selects the default LRAT ordering.

Tests cover requested outputs at each of three positions, two requested outputs
with an intervening passive literal, native raw kernel replay, and rejection of
duplicate/out-of-range positions or an equation for a different order. The full
SAT suites and independently checked four-color fixtures pass. Generated large
artifacts are removed after each run.

Further improvements could compile the original block-list observer directly
into ordered block recipes. This has **not** been implemented or measured; the
current observer still visits individual edge labels using cached evaluations.

## Why ordering can increase the pruned proof; single-use inputs

The export profiler now labels native observation construction with tag 10;
SAT orientation is tag 6. These are first-construction ownership counts for
retained proof nodes, not independent per-lemma costs. The complete paired runs
are `build/four-color/{native-usage-profile,native-boundary-usage-profile}`.

| Retained proof steps | Boundary order | LRAT order | Difference |
|---|---:|---:|---:|
| Observation (tag 10) | 605,651 | 714,728 | +109,077 |
| Orientation (tag 6) | 149,076 | 75,582 | -73,494 |
| Other stages | 3,769,373 | 3,768,425 | -948 |
| **Total** | **4,524,100** | **4,558,735** | **+34,635** |

The 542,844 generated boundary-order orientation calls include 393,577 duplicate
facts and only 191 unused unique facts. Thus the main reduction at export is
**duplicate elimination**, not unused distinct mathematical preparation. Merely
moving the same algebra earlier need not save retained steps; the producer's
ordered views have different sharing and additional expression certificates.

A trial kept all boundary decoding independent of order and derived cached
permutation equalities afterwards. That restored 51,594 decoder entries but
exported **4,569,914 steps / 66,634,245 bytes**, worse than the fused evaluator.
It has been removed; its report is `build/four-color/ordered-native-views`.
This rules out the earlier suggestion that duplicate decoding alone explained
and would eliminate the regression. The algebraic view certificates matter too.

The LRAT planner counts effective hints, excluding satisfied hints and hints
after a contradiction. For these native Kempe inputs it records:

* 8,660 inputs used exactly once (97.7%).
* 206 used twice, two used three times; no unused imported inputs.
* 9,078 uses in total; 5,139 inputs are used only for conflict, with no output
  direction requested.

`sat_lrat_input_usage` exposes these preparation hints without treating them as
proofs. Tests exercise the counts and distinguish unit use from a final conflict.

The use-time investigation is completed in the single-use section above. Its
retained result is a direct observer-to-unit interface with shared preparation,
not a second proof engine that reconstructs each observer under a propagation mask.

## Unsuccessful alternatives

* Supplying broad clauses alongside every individual seed clause costs
  6,679,903 exported steps / 95,543,494 bytes, slightly worse than replacing the
  covered individual exclusions.
* Proof-producing RUP merging groups four colors at a coordinate and emits
  shortened exclusions. Even with superseded clauses hidden from the solver,
  the measured individual-clause run costs 10,175,305 steps / 143,340,924 bytes.
  Broad clauses plus merging also lose. `--merge forward|reverse` remains an
  explicit experimental comparison, not a default.
* Deriving a target-DAG root by eager four-way Boolean packing exceeded the
  4 GiB memory cap (pruned) or 1 GiB file cap (raw). That candidate was removed.
  The older cheap standalone target-DAG SAT proof assumed root exclusion as an
  input, so it is not a full computational certificate or a valid whole-pipeline
  size estimate. Adding DAG gate definitions alone was already measured worse.

## Reproduction and next obligation

Regenerate the one-pass witness using the command in
[DiagramCertificate.md](DiagramCertificate.md), then run:

```
python3 prover/four-color/experiment/diagram-replay.py \
  --witness build/four-color/diagram-cf219.witness \
  --output build/four-color/NEW-CF219-RUN
```

The defaults are `--native --families --trim`. For the previous comparison use
`--clause-inputs`; add `--individuals --no-trim` for the original input style.
Use `--raw` for streaming. Regenerated intermediate witnesses should be removed
after inspection. `make check-four-color-assembly` checks exact/DAG/family/native
modes, raw/pruned exports, tiny caches, corrupt witnesses and both checkers.
`make check-sat-filters check-sat-filters-embedded` covers the shared backend,
including native-input endpoint/sign rejection and direct kernel replay.

The single-use and shared-transition work above addresses observation evaluation
and orientation preparation. The mathematical consumer remains a proof of the generic
extension/Kempe/observation interfaces and the least-counterexample connection;
this optimization does not discharge those obligations.
