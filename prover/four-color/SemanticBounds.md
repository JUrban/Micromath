# Semantic bound certificates: replacement contract

Status: the direct generator is implemented and connected to presentation and
combined replay, opt-in with `MM4CT_SEMANTIC_BOUNDS=1`. It has checked small real
bounds and a presentation fixture, not the full catalog. Fixed, input-independent
mathematical equations are admitted in the isolated experiment; no finite
instance or search row is admitted. Ordinary axioms are unchanged.

## Budget and verification gate

The user target is **all non-coloring computational proof work <= one tenth of
coloring**. Include graph structure, unavoidability, transports, assembly and
shared preparation; do not hide preparation in a separate unbudgeted category.
Count preparation only once in a combined run. Do not sum degree reports whose
coloring prerequisites overlap. On current complete raw batches, use:

```
python3 prover/four-color/experiment/proof-cost-budget.py REPORT --require-budget
```

The degree-10 batch has 66,448,108 coloring-side calls (including preparation
and exclusion transport), versus 1,022,212,022 other calls: its diagnostic budget
is 6,644,810, requiring a 153.84-fold reduction. This is a batch comparison, not
a full-catalog forecast. For pruned exports, generated-call attribution is not
an exported-step attribution. Ultimately check both generated and exported cost.
The user clarified that 10% is a target, not a promised achievable bound. A
failure to reach it must be investigated in terms of necessary checks or case
splits, not justified by the costs of the old implementation. Under machine
load, prioritize kernel calls/steps; wall-clock comparisons are not reliable.

**Do not start expensive jobs.** Use small actual local bounds, bounded time,
and both independent checkers before contemplating a larger experiment.

## Semantic state

`definitions/four-color/semantic-bound.c` defines:

- Model M = (target boxes, source boxes), preserving multiplicities.
- State S = (observation box, excluded boxes), without search-node/table IDs.
- Node N = (S, (positive allowance, negative allowance)).
- `localStateAllows(S,v)`: v has the box length, fits the box, and fits none of
  the excluded boxes. Existing list/natural operations supply totalization.
- `localChargeBound(M,N)`: for every allowed observation vector, the count of
  fitting targets plus the negative allowance is at most the count of fitting
  sources plus the positive allowance.
- `localDataBound(C,N)` names that statement with the original local problem's
  target/source arrays. Keeping C folded avoids constructing either array for
  a proof that only uses exclusions. The arrays are computed lazily, and source
  construction is also skipped when an upper bound alone closes a leaf.
- `localCountUpper/Lower(S,(L,n))` bound the number of fitting boxes in L for
  every allowed observation. Multiplicities are preserved.
- `localBoxCover(P,(Q,R))` gives equal lengths and universal coverage of P's
  fitting observations by Q or R. It is semantic, not a program validator.
- `localStateRefines(P,Q)` states that every observation allowed by Q is
  allowed by P. It transports both upper and lower summaries.

The statement has no node tags, child indices, predecessor-order premise,
certificate length, or whole-program validity predicate. A kernel theorem for
each child is the proof dependency; no separate numerical predecessor check is
needed. Missing child facts must fail construction, never become assumptions.

## Implemented direct rules

1. **Conservative leaf bounds.** An unclassified target contributes upper bound
   one; an unclassified source contributes lower bound zero, without testing
   whether either fits. Improve a target to zero with a disjointness or exclusion
   witness; improve a source to one with a containment witness. Combine checked
   bounds in shared balanced sums and finish with the scalar inequality. Never
   prove an exact possible/forced count when an adequate inequality suffices.
2. **Target-fit split.** For any box D, derive the parent from the child with
   box intersected with D and the child with D added to the exclusions. Both
   preserve the model and allowances. No requirement that D have a particular
   target-table index is needed for this case split. The generic intersection
   lemma must respect the existing padded-range semantics and vector length.
3. **Coordinate split.** Derive a parent from two complementary coordinate
   refinements. One head-cover law intersects the affected range with
   `[0,cut+1)` and `[cut+1,infinity)`. One prefix law lifts through an unchanged
   head. The shared suffix is not traversed. The final bound rule checks the
   actual child facts against that cover; no whole-vector split validator.
4. **Impossible state.** Close from an empty interval, or from containment in
   an excluded box. Supply the actual witnessing coordinate/box and its proof.
5. **Configuration match.** Use the already checked match and the actual
   configuration-exclusion premise. Preserve that premise until catalog closure.
6. **Root transport.** With the decoded original part and empty exclusions,
   transport the bound to the existing `LB_CONCLUSION` / guarded map consumer.
   Prove exact agreement; do not change the final challenge or count multisets.

All nontrivial rules may use the authorized fixed, input-independent
mathematical interfaces. Their scalar/box witnesses and finite applications
must be proved. In particular, a proposed upper/lower count is not an axiom.

## Sharing that matters

Maintain bound summaries, not complete truth tables of exact fit outcomes.
Refining a box or adding an exclusion preserves previously certified upper and
lower bounds. Transport that aggregate fact once. Update only classifications
needed to tighten the bound, using persistent balanced summaries so unchanged
subtrees retain the same symbols and theorems. Share models by actual target
and source arrays, independently of the particular search graph/part/budget.

## Implementation and checks

`experiment/semantic-bound-proof.cpp` prepares native equations before reading
instance data. During generation each equation evaluates only its computational
premise and consumes actual child theorems. Missing facts fail, with no unfolding
fallback into quantified semantic definitions. The shared evaluator's new
equation API checks the resulting kernel endpoint before retaining a fact.

Host classification is memoized by actual box/state symbols and recursively
summarized over constructor trees, not rescanned at every list suffix. Proof
summaries reuse identical subtrees and transport aggregate bounds through target
intersections and added exclusions. An unchanged useful count reuses the parent's
summary; a changed count descends into the constructor tree. Refinements are
actual kernel facts, not host assertions. Coordinate refinements currently do
not participate in this summary inheritance. Local bound and refinement facts are released after the
root; release uses an index of those entries, not a scan of the full cache.

Standalone `local-bound-certificate --semantic` proves the original
`LB_CONCLUSION`; `guarded-bound-certificate --semantic` proves the original
`GB_MAP_CONCLUSION`, retaining its actual configuration-exclusion premise.
Presentation consumers receive that same theorem. The outer presentation and
hubcap proofs still use their existing interfaces. Unreachable search rows are
irrelevant to the semantic conclusion and are not validated as a program.

```
make check-four-color-semantic-bound
```

The bounded tests compare the same inputs and mathematical endpoints, run both
checkers, reject false allowances, missing assumptions/children and incorrect
coordinate covers, and remove dumps/certificates afterward. Guarded comparisons
use `--indexed-sources` on **both** paths, as the combined pipeline does. Reports
are `build/four-color/semantic-bound-{case0,case2,batch,range,presentation}.json`.
They separate cold schema preparation, recorded generation, exported steps,
bytes and exclusive semantic-rule applications. `evaluation_calls` includes
`component_calls`; those fields must not be summed.

An additional bounded comparison exercises the complete 79-node fifth local
bound, with 26 configuration matches and three coordinate splits:

```
timeout --kill-after=2s 55s python3 tests/test-four-color-semantic-bound.py --guarded last --compare
```

It is deliberately outside the default small regression target. Each subprocess
has a 25-second deadline, 1 GiB address-space limit and 128 MiB file-size limit.
The outer deadline also bounds the untrusted witness search. Reports persist;
the challenge dumps and proofs do not.

## Checked comparison (2026-11-23)

Both paths use the same inputs, endpoints and indexed configuration checker.
Preparation is included once in each row; exported steps are dependency-pruned.
These are local bounds with configuration exclusions still explicit, not closed
4CT proofs. Machine load makes generation time unsuitable for this comparison.

| Input / backend | Generated calls | Exported steps | Certificate bytes |
| --- | ---: | ---: | ---: |
| Four real local bounds / old validator | 2,746,188 | 1,701,913 | 18,319,276 |
| Four real local bounds / semantic | 2,471,973 | 1,401,140 | 14,743,661 |
| 79-node bound / old validator | 4,022,472 | 3,296,733 | 45,919,886 |
| 79-node bound / semantic | 3,448,806 | 2,695,865 | 37,368,499 |

For the 79-node semantic bound, cold schema preparation is 1,714,615 calls.
The 1,681,369 evaluation calls include these exclusive components:

| Component | Calls |
| --- | ---: |
| Configuration matches, header checks and map transport | 1,038,743 |
| Construct aligned target table | 337,331 |
| Construct aligned source table | 143,059 |
| 160 disjoint-coordinate witnesses | 57,839 |
| 1,634 inherited upper/lower summaries | 37,582 |
| 36 target-split combinations | 2,010 |
| Three coordinate covers and combinations | 1,183 |

Remaining evaluation work includes leaf combinations, impossible-state witnesses,
refinement facts and root agreement. The report records all rule applications.
Slots fall from 2,481,235 to 1,916,570 on this example.

Inheritance has a small preparation tradeoff: the seven-node synthetic arithmetic
fixture grows by 1,264 exported steps; the four-real-bound batch saves 5,506.
It is retained as the shared refinement interface, not presented as a universal
per-input saving. There is no large speculative cache spanning unrelated bounds.

The 36 split combinations cost
little; this sample provides no evidence that unavoidable case splitting forces
the remaining high cost. In the saved degree-10 plan, all 2,293 local bounds have
zero source boxes, so the implemented upper-only rule can avoid source preparation
there; that is workload inspection, not a measured degree-10 improvement.

The remaining table/lookup and match preparation costs are not certified lower
bounds. In particular, cold table construction can dwarf the direct node rules.
Do not extrapolate these small tests to an all-catalog cost or claim the 10%
target is met. Broader replay stays stopped pending further small comparisons.

## Shared evidence and direct table construction (2026-11-23)

The preceding table is the baseline before the following changes.

- A batch owns actual `SC_CHECK` / `OC_CHECK` theorems keyed by the complete
  source term. Coloring publishes its structural fact; later match consumers
  use it instead of reconstructing an orbit witness and checking the graph
  again. The native checked-source/quiz equation costs 13 calls in the real
  cf001 integration. It is one additional fixed experimental schema, not an
  admitted graph fact. Reflections cannot reuse an original graph's fact without
  a theorem for the reflected structure, including its auxiliary tables.
- A bounded store (16,384 entries) retains actual native application facts for
  designated catalog transformations, aligned tables and quiz checks. It is
  shared across evaluator lifetimes and graphs. Keys include the operator and
  both arguments; returned kernel endpoints are checked. Per-state bound and
  refinement facts are still released locally. This is not an arbitrary cache
  of every intermediate theorem.
- Alignment uses two padded slices, directly prepended to an output tail.
  `localBoxSplice` is an ordinary definition; its fixed native equations skip
  prefixes and share suffixes instead of performing modular arithmetic and
  indexed lookup independently at every output cell. The optional
  `MM4CT_VERIFY_ALIGNMENT=1` checks the result against the original construction.

The 79-node cold run now uses **3,419,680 generated calls, 2,665,876 exported
steps, 36,725,010 bytes**. It still pays for graph/catalog preparation. Its
1,651,603 evaluation calls include 867,348 for structural validation, 118,589
for local quizzes, 325,758 for the target table and 123,496 for the source table.
These initial costs have not disappeared.

Destroying that evaluator and running a second one over the same input uses
**233,058 additional calls**, of which 207,305 are evaluation. Structural and
local quiz checking take zero additional calls; target/source table readback
takes 115/15. The remaining evaluation includes disjointness witnesses (57,427),
map/root work (48,478), upper-summary transport (33,902), and intersection
refinement (17,183). The whole two-run recording costs **3,652,744 calls**;
its pruned certificate has the same 2,665,876 steps as the cold proof. This is a
cache-lifetime diagnostic, **not a fresh-proof cost or a prediction for distinct
bounds**. The original graph/table evidence remains in the exported dependency
chain. Report: `semantic-bound-reuse-last.json`, including `recording_costs`.

A separate test connects actual cf001 coloring to its guarded bound, with
coloring exclusions discharged, and compares sharing enabled/disabled on the
same input hashes:

| Full small integration | Generated calls | Exported steps | Bytes |
| --- | ---: | ---: | ---: |
| No shared source facts | 2,743,688 | 1,425,850 | 19,277,214 |
| Shared checked source | 2,717,104 | 1,409,531 | 19,043,410 |

The bound's duplicate structural checking falls from 37,771 calls to zero;
source-to-quiz transport falls from 272 to 13. Local quiz work increases from
3,801 to 15,244 because the two paths prepare/use different views; the total
comparison includes this loss. Initial structure and schema preparation are
included. Both checkers pass. Report: `shared-source-integration.json`.

```
make check-four-color-shared-source
python3 tests/test-four-color-shared-source.py --compare
python3 tests/test-four-color-semantic-bound.py --guarded last --reuse-sources
```

Only the last command uses the optional larger bounded fixture. The small
semantic target now also checks original-vs-slice alignment and sharing after
evaluator destruction. All temporary certificates are deleted.

Next measure reuse across **different** bounded consumers of the same catalog,
then replace any remaining repeated graph/table preparation. Cold table
construction and schema preparation still need attention; the modest cold-run
saving does not establish the 10% target. Do not resume full degree/catalog jobs
to conceal these remaining costs in a larger total.

## Demand-driven box proofs (2026-11-23)

`MM4CT_LAZY_BOXES=1` now changes representation, rather than caching more eager
evaluations. It is currently opt-in within the semantic backend.

An aligned box stays the closed defined term `align(decode(rule), (hub,site))`.
The defining kernel equations establish this representation; a registered
deferred-value marker only controls evaluation, and cannot prove an observation.
Length and coordinate queries use native kernel theorems. Decoded coordinate
`5*q+r` is obtained from sector `q` with one of five fixed field rules, including
the inactive-field and out-of-range cases. Rotation is handled by the existing
index formula. The proof generator never needs to construct unused fields.

Whole-box consumers still receive actual materialized boxes, when needed. An
explicit kernel equality transports the consumer's arguments. In particular,
materializing `decode` uses its actual definition with `rule_substitute2`; a
reflexive equation for the named definition would return the deferred term again.
No host alias substitutes for that transport. Box-table mapping traverses the
existing cons/concat constructors directly and preserves their grouping, rather
than indexing every row to reconstruct a sequential list. Singleton proofs are
applied only to actual singleton constructors, not arbitrary trees of length one.

There are eleven additional fixed experimental equations (length/index views
and constructor mapping), independent of graph, rule, hub and site. Their
mathematical proofs remain part of the deferred background work. There are no
additional instance admissions and no changes to ordinary axioms or the kernel.

### Checked costs, including preparation

| Input | Eager exported steps | Lazy exported steps | Eager bytes | Lazy bytes |
| --- | ---: | ---: | ---: | ---: |
| Small arithmetic bound, case 0 | 859,602 | 638,186 | 8,772,052 | 6,467,273 |
| Two distinct bounds, one recording | 1,052,973 | 890,969 | 10,734,753 | 9,060,657 |
| Actual cf001 coloring -> bound | 1,409,531 | 1,302,924 | 19,043,410 | 17,534,644 |
| Cold 79-node bound | 2,665,876 | 2,413,705 | 36,725,010 | 33,266,264 |

Case 0 generated calls decrease **1,723,968 -> 1,505,140** and evaluation calls
**380,527 -> 160,666**. Slots decrease **583,869 -> 371,358**. Measured generation
time was 1.33 -> 0.99 seconds, but kernel cost is the optimization criterion on
this loaded machine. Reports: `semantic-eager-case0.json`,
`semantic-bound-case0.json` (check its options; later runs can replace it).

The distinct-bound test first proves the site `[1]` bound, destroys its evaluator,
then proves the different `[0,2]` bound using the same shared store. The second
consumer's calls decrease **226,608 -> 80,226**, including evaluation
**200,737 -> 53,227**. The *whole recording* decreases
**2,279,080 -> 2,028,487** generated calls. Its target-table construction now
costs 4,045 calls; graph/quiz validation adds zero calls. This is actual reuse
between different mathematical consumers, not repeating the same target.
Reports: `distinct-eager.json`, `semantic-bound-reuse-distinct.json`.

The actual coloring/bound integration decreases **2,717,104 -> 2,612,167**
generated calls and **282,322 -> 176,720** bound-evaluation calls, including all
initial graph evidence. Peak RSS of the lazy run was 262,392 KiB. Reports:
`shared-source-eager.json`, `shared-source-lazy.json`.

The 79-node check passes both kernels and negative tests. Generated calls fall
**3,419,680 -> 3,171,445**, evaluation **1,651,603 -> 1,402,143**. Target/source
tables fall **325,758/123,496 -> 128,498/4,361** calls; disjointness witnesses
fall **57,935 -> 20,802**. This cold run still checks 15 source structures
(872,635 calls) and local quizzes (118,589); those actual facts can be reused
when the same sources were already checked by coloring, but are included here.

Two regressions were investigated next:

- Native table mapping preserves constructor groupings, including empty and
  skewed concatenations inherited from filtering. Summary transports rise from
  1,541 applications / 35,443 calls to 3,270 / 75,210. The fused `localTableOnto`
  constructor now restores the canonical output spine without a second
  normalization traversal, removing this regression.
- Intersection refinement rises **17,372 -> 59,816** calls. The current deferred
  box materialization was initially blamed on general equality transport.
  Instrumentation disproved that diagnosis: 45 transports cost only 170 calls;
  constructing the boxes costs 44,643. A proposed native transport cost more
  and was removed. The symbolic-state design below avoids that construction.

Report: `semantic-bound-last.json` (lazy options). This is why the new path
remains opt-in; its substantial overall savings do not excuse those overheads.

Both kernels checked these certificates. The bounded suite additionally checked
arithmetic branches, impossible intersections, coordinate splits, presentation
assembly, missing-premise rejection and evaluator destruction. The explicit
`MM4CT_VERIFY_ALIGNMENT=1` test materializes both the slice construction and
the original indexed construction and compares their actual outputs, even
when the main proof uses deferred boxes.

```
make check-four-color-lazy-boxes
MM4CT_LAZY_BOXES=1 python3 tests/test-four-color-semantic-bound.py --guarded match --reuse-distinct
```

For a bounded reproduction outside the runner, `--input-only PATH` writes only
the selected witness. `MM4CT_NATIVE_DEPTH_LIMIT=N` gives an optional evaluator
depth guard; with `MM4CT_PROFILE_DIRECT=1`, exhaustion includes the recent named
consumers. It is a debugging guard, not a bound on mathematical validity.

Remaining work: apply the same demand-driven design to the surrounding
presentation/degree consumers, audit cold catalog transformations and shared
schema costs, and obtain an all-non-coloring budget. These bounded savings do
**not** establish the 10% goal, and no unavoidable lower bound has been shown.

## Residual counts and symbolic states (2026-11-23)

These are opt-in, measured replacements, not additional validators:

- `MM4CT_RESIDUAL_COUNTS=1`: `localCountEquivalent(S,(original,residual))`
  preserves the count **with multiplicity** on every observation allowed by S.
  Refined states filter only their parent's surviving targets. One fused
  refinement law relates the result back to the original table. An unchanged
  suffix has an identity fact; duplicate zero-contribution witnesses are reused.
- `MM4CT_SYMBOLIC_STATES=1` (requires lazy boxes): construct child states from
  the parent's actual term using `localMeet`. Do not reconstruct every coordinate
  or use the search file's child-box/exclusion snapshots as evidence. Coordinate
  cuts use `localRangeBox` masks and one cover law. The proof memo is keyed by
  both search-node index and actual state; two paths are never identified from
  host claims of equivalent intersections.
- A box intersection stays folded. Length and coordinate facts follow from
  fixed equations. `localSubsetOffset` checks a constraint list directly against
  a box view; universal intervals skip the observation lookup. The first trial
  used the ordinary indexed subset fold and regressed to 2,459,586 exported
  steps. That regression was repaired, not adopted as an unavoidable cost.
- `MM4CT_SPARSE_MATCHES=1` affects the **untrusted witness producer**. Re-run
  the successful quiz at the same roots while recording the coordinates it
  actually reads, including inner-root dependencies. Replace unread coordinates
  by universal intervals. Then replay the proposal and check it in Micromath.
  No new mathematical assumption is needed for this change. Previously archived
  inputs retain their old witnesses until regenerated. The source graph, quiz,
  locations, hub and numerical bound remain the same; the witness boxes change.

All new fixed equations are input-independent experimental interfaces. The new
predicates/masks have ordinary finitary definitions. None of these changes
modifies the kernel, ordinary axioms, or final four-color challenge.

The same 79-node search, 26 matches and 15 source graphs gives:

| Certificate design | Generated calls | Exported steps | Bytes |
| --- | ---: | ---: | ---: |
| Old validator | 4,022,472 | 3,296,733 | 45,919,886 |
| Lazy boxes, before canonical table fix | 3,171,445 | 2,413,705 | 33,266,264 |
| Fused table construction | 3,122,792 | 2,365,144 | 32,617,769 |
| Residual counts | 3,094,168 | 2,336,011 | see `residual-last.json` |
| Symbolic states and direct constraint scan | 3,084,134 | 2,325,692 | 32,111,172 |
| Also sparse match witnesses | 3,045,708 | 2,286,630 | 31,559,090 |

Each row includes cold preparation once. The final row changes only the match
witnesses, so it is not a byte-identical-input comparison. The local-bound
problem and its actual configuration-exclusion assumptions are unchanged.
The matched scopes are conditional local bounds, not closed 4CT certificates.

On the last row, 36 intersection refinements cost **681 calls**, down from
59,811 in the residual-count control; the three coordinate covers cost 137.
Thirty exclusion leaves still cost 44,702, and six positive source bounds cost
11,550. Match boxes retain 152 constrained coordinates out of 910 slots.
The root's graph/match evidence costs 1,027,583, including 872,221 calls checking
15 source structures and 118,588 for local quizzes. These source facts are
reusable, but are **included** in the cold measurement.
The reported cold generation time is 3.527 seconds and peak theorem slots
1,528,782. Timing is a single loaded-machine observation, not a speed claim.

Destroying the evaluator and replaying the same bound with shared source/table
facts takes **167,511 calls**, versus 214,403 for the residual-count control.
This is a diagnostic for remaining instance work, not an amortized estimate for
distinct bounds. It still spends 43,270 on exclusion containment, 31,676 on the
map/match interface, 20,861 on disjoint-coordinate witnesses, and 12,034 on
positive containment. The repeat's final pruned proof is identical in size to
its first proof; do not add repeat calls to an estimated useful certificate.

Reports: `semantic-onto-last.json`, `residual-last.json`,
`residual-warm-last.json`, `sparse-symbolic-last.json`,
`semantic-bound-reuse-last.json`. Small suites exercised both checkers, false
bounds, missing assumptions/children, coordinate-cover corruption, distinct
bound reuse, evaluator destruction, and the actual cf001 coloring consumer.
All large artifacts were deleted after checks. Reproduce the bounded suite:

```
make -j2 check-four-color-symbolic-bounds
```

The optional 79-node measurement uses the same resource limits described above:

```
MM4CT_LAZY_BOXES=1 MM4CT_RESIDUAL_COUNTS=1 MM4CT_SYMBOLIC_STATES=1 \
MM4CT_SPARSE_MATCHES=1 timeout --kill-after=2s 55s \
  python3 tests/test-four-color-semantic-bound.py --guarded last
```

The 10% all-catalog target remains open. These reductions do not establish a
lower bound: source preparation, repeated match navigation and containment
interfaces still need scrutiny. Do not restart complete degree/catalog jobs.
The symbolic-state memo distinguishes different terms reaching the same node.
The narrower-state transport described below now handles compatible merged
histories; host equality of interval arrays never identifies kernel states.

## Certified state sharing and pruning excluded branches

`localExclusionsCover(more,fewer)` states that every box in `fewer` occurs in
`more`. Its cons rule checks an actual indexed membership witness. Together
with box containment and equal lengths, it proves state refinement, which
transports an already proved charge bound to a narrower state. A node with
incomparable histories is still proved under each actual state. Separate
`--shared-state range` and `--shared-state exclusions` tests exercise merged
histories; the latter requires a new exclusion-membership proof, not merely
the identity/empty cases. Both checkers accept them. This is an interface
correctness test, not a claim that a tiny empty leaf benefits from transport.

`MM4CT_SHARED_EMPTY_CONSTRAINTS=1` derives and remembers
`true = localSubsetOffset(X, tail)` for a completely unconstrained tail. This
has **no new admission**: the recursive construction uses offset-empty and
offset-any, with X still symbolic. `MM4CT_SKIP_CONSTRAINT_RUNS=1` adds an
ordinary definition for an unconstrained prefix and three fixed equations
(empty, cons, offset-skip). Its actual constructor readback is shared across
states. A run costs a checked prefix construction once, then one skip rule
and scalar addition at each use, instead of replaying every empty coordinate.
All these equations concern arbitrary inputs, not a particular box or graph.

The larger change, `MM4CT_EXCLUDED_TARGETS=1`, avoids proving impossible
positive branches. If `meet(state.box,target)` is contained in an excluded box,
the corresponding target contributes zero. The generic rule checks the
exclusion index, the required length bound, and containment. A second rule
combines that zero fact with the negative child's bound directly. It eliminates
26 of the 36 target splits in the 79-node example; only ten use both children.
The zero fact is established at the earliest applicable ancestor. Checked
refinement/transitivity facts then transport it without repeating containment.
Count summaries still retain multiplicities, and no coloring/configuration
exclusion premise is discharged by these rules.

The root diagnostic found 21 individual targets already covered by the match
exclusions. This is different from cancelling signed terms: only three targets
can be matched injectively to dominating source terms, and the root remains
unclosed. `experiment/analyze-charge-cancellation.py` records this host-only
diagnostic; it is not proof evidence. The implemented exclusion pruning uses
actual native theorems for every proposed witness.

Complete `QM_CHECK` facts are now shared across evaluator lifetimes as well as
`QZ_LOCAL` and source-graph facts. A match includes its actual source, degree
box and locations, so this reuses the exact theorem and cannot transfer a quiz
to a different embedding by name.

On the same 79-node problem and sparse witnesses:

| Design | Cold generated | Exported | Bytes |
|---|---:|---:|---:|
| Previous symbolic/sparse version | 3,045,708 | 2,286,630 | 31,559,090 |
| Shared unconstrained suffixes | 3,045,820 | 2,285,874 | 31,550,698 |
| Also skip internal runs | 3,038,377 | 2,278,589 | 31,458,074 |
| Also prune excluded targets | 3,022,296 | 2,262,493 | 31,238,966 |
| Also ancestor transport / shared matches | 3,021,772 | 2,261,747 | 31,228,135 |

Shared preparation remains included: 1,714,768 calls in the final cold run.
Peak theorem slots are 1,504,288 in the standalone cold run (1,504,568 in
the prime/repeat run). Recorded cold generation time is 3.438s;
machine load makes this descriptive, not a speed comparison. The repeated
bound after evaluator destruction costs 115,228 generated / 86,499 evaluation
calls (previously 167,511 / 139,486). Repeating the same bound is a diagnostic,
not the expected cost for a different bound. Its remaining exclusive component
costs include 27,763 for 25 intersection/exclusion witnesses, 15,547 for 109
disjointness witnesses, 11,965 for six exclusion leaves, 9,406 for four positive
containments, and 1,480 for map/match evidence. Reports:
`shared-empty-last.json`, `constraint-runs-last.json`,
`excluded-targets-last.json`, `semantic-pruned-cold-last.json`,
`semantic-pruned-last.json`. The standalone cold and prime/repeat exports
have identical step/byte counts; the former explicitly checks fresh generation.

Rejected: separating static box disjointness from required-constraint transport
saved work on a repeat but raised the first exported proof by 2,976 steps.
That implementation was removed; `shared-apart-reuse-last.json` records the
comparison. It is not an enabled alternative hiding a certificate regression.

The bounded symbolic suite also covers presentation consumers, distinct-bound
reuse and the coloring handoff. One integration fix preserves native list
normalization in presentation families instead of overwriting that setting.
A duplicated child reference can now yield a valid proof by pruning or sharing;
the test independently checks such a proof if produced, and separately rejects
an input missing both live child derivations. False allowances, missing match
assumptions and the quiz mutations remain rejected.

The full 10% target is still open. No necessary case-splitting lower bound has
been established. The outer presentation validators and remaining containment
costs are still targets for redesign; these small measurements do not justify
restarting a complete degree or catalog replay.

One bounded host-only probe also read the first hubcap from the archived
degree-10 input (without unpacking it to disk or generating a proof). Its nine
bounds have **no negative/source terms**. Grouping mutually incompatible targets
already closes two at the root, replacing proposed 23-node and 19-node searches
with groups having 16 and 14 pairwise exclusions respectively. The other seven
need stronger reasoning: greedy grouping is one or two above their allowance.
This is not an optimality result. Report: `exclusive-groups-degree10-first.json`.
The diagnostic has a 16 MiB streaming-prefix limit and was run under 20 seconds;
it does not invoke a kernel replay. Investigate direct at-most proofs for these
nonnegative counts before spending more effort on signed-term cancellation.

The archived degree-10 plan itself has **2,293 bounds / 46,557 search nodes**,
all with zero source terms. These are census counts, not kernel measurements.
The 79-node mixed-sign regression is useful for coverage but is not a
representative full-degree cost model.

`experiment/bound-sat-probe.py` also tested the first nine source-free bounds:
degree thresholds obey monotonicity, target flags imply their interval tests,
checked-match boxes are forbidden, and a one-sided sequential counter asserts
that the allowance is exceeded. This is the actual interval/count problem,
not a compressed encoding of the existing search DAG. CaDiCaL proves all nine
UNSAT; the text RUP traces and their propositional Micromath translations are
checked (including the independent checker). A variant removes root-implied
conditions and already excluded targets before building the counter.

The simplified variant still costs **18,485–110,340 exported steps per bound**
for the propositional part alone. For example, the first bound costs 49,944
exported / 66,902 generated calls; generated phases are 3,742 library, 5,287
input clauses, 1,232 imports, 56,635 RUP, plus six final calls. The 133-node
bounds cost about 110k exported. All input-CNF preparation is included here,
but **no interval/count-to-bound bridge is implemented or counted**. These
numbers are not an end-to-end alternative or a forecast for the catalog.
Reports record the rebuilt SAT exporter's hash. Nothing in this experiment
modifies the SAT prover, and all CNFs, LRATs, dumps and certificates are deleted.
The scripts run in under a second on this sample, with 20-second subprocess,
1-GiB address-space and 32-MiB file limits.

This cheap experiment prevents investing in a naive SAT integration that is
already too expensive before semantic conversion. A native at-most proof with
shared count expressions (or a substantially better propositional certificate)
is still worth investigating. No necessary exponential or large case split has
been demonstrated; the existing cost remains an optimization target.

## Scalar-count redesign: separate import from the mathematical bound

The fresh 23-node source-free archived bound (hubcap 0, bound 5) exposes an
important cost split: of **155,053 evaluation calls**, **129,308** construct the
target table; only about **25,745** remain for the bound and closure. The cold
run also prepares 1,714,607 library calls. Its complete certificate has 632,966
exported steps / 6,432,061 bytes. Do not charge a shared table construction to
every bound, or treat any of these interpreter costs as necessary mathematics.
`experiment/semantic-archive-probe.py` now checks one unchanged archived bound
and retains a compact component breakdown while deleting proof artifacts.

A source-conflict caching variant was measured and removed because it regressed
that same endpoint. The replacement now being developed operates on Boolean
patterns and scalar count expressions. Its checked core, fixed mathematical
interfaces, measurements, and exact missing consumer obligations are in
[ScalarCounts.md](ScalarCounts.md). The two small real pattern sets take
2,304 / 1,994 calls after shared preparation, **including** a checked equality
back to input-order sums. Those initial core measurements exclude import.

The integration now proves both unchanged archived bounds (5 and 6), including
actual interval functions, root pruning and the quantified guarded/map endpoint.
Bound 5 drops to **625,370 exported steps / 6,352,400 bytes**; fresh generation
is **1,899,708 calls**. The new quantified closure takes only **42 calls**.
The continuation shares catalog facts (table import **3,138 calls**, rather
than 129,308) and named Boolean schemas (scalar preparation **70 calls**).
Its remaining recurring root-pruning cost is 10–12K calls and is not justified
as necessary. The next redesign is guarded scalar counting without per-state
residual-list reconstruction. See ScalarCounts.md for full cost partitions,
fixed experimental assumptions, checked regressions and resource bounds.
The full non-coloring/coloring ratio is still unknown for the new representation.
