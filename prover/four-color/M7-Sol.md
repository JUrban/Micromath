# Finishing M7: independent Sol handoff

Prepared 2026-11-30 from the implementation, native providers, reference proof,
and checked reports. M7 completed on 2026-12-01. See the
[verification record](M7-Current.md#admission-free-replays) for the final
checks. This guide replaces the coarse
remaining-work estimates in MathematicalStages.md. The earlier technical agent
is paused; this handoff does not require that agent or its conversation history.

Read the root AGENTS.md, this directory's AGENTS.md, and
[M7-Current.md](M7-Current.md). Work independently through the packages below.
Do not ask the user to supervise routine implementation decisions. Preserve
unrelated library changes. No new admissions are authorized, including fixed
ones. Kernel, axioms, implementations/, and Mathematics.md remain protected.

## Result and stopping condition

Replace the remaining mathematical interfaces used by the **native semantic**
discharging/presentation pipeline with ordinary finitary proofs. In particular:

- checked source bounds give the uniform outgoing cap and hence exclusion of
  positive charge outside degrees 5 through 11;
- each presentation node directly proves its semantic scoped claim;
- a checked initial root gives exclusion of positive charge at its degree;
- the actual degree-5 presentation and a bounded typed/mirror/reuse path run
  through these proved interfaces and both C checkers.

Generic results retain configuration-exclusion hypotheses. M6 supplies those
in the catalog consumer; do not assume exclusions merely because a source name
is present. M8 (Euler positive charge and final combinatorial assembly) and M9
(transport from planar drawings) are outside this task.

The final audit must distinguish registered imports from imports actually used
in exported dependencies. An unused admission in a prefix is still an admission
in that prefix: remove unused registrations from the selected profile, or report
them explicitly. Do not exempt `euler-cardinality` just because its name contains
Euler: it is a finite structural-check interface, not M8's positive-charge theorem.

## What already exists

Do not restart these proofs. Locate them through the named theorem getters and
the challenge registry `definitions/four-color/finitary-challenges.c`.

| Interface | Status and existing names |
|---|---|
| M7.1–2 semantic bounds | Core 47/47 equations proved; interval, count, refinement, signed bounds, guarded/map roots. This does **not** cover every optional native adapter. |
| M7.3 actual occurrence | `quiz-match-occurrence`; dense/indexed source checking and preembedding construction checked. |
| M7.4 actual counts and scores | `map-discharge-converse-fit`, `map-discharge-incoming-bound`, `map-discharge-source-table`, `map-discharge-target-table-bound`, `map-discharge-local-score`. |
| M7.4 hubcap transports | `hubcap-count-score` and `hubcap-score-map`; ordinary native providers `hubcap-count-to-score` and `hubcap-score-composition`. |
| M7.5 aggregation | `hubcap-weighted-aggregation`, native provider of the same name. Both C checkers, including repeated sites, mixed weights, odd budgets and malformed inputs. |
| M7.6 cap implies outside-range exclusion | `map-discharge-charge-cap`, `uniform-charge-range`; exact native degree-cap consumer checked. Source coverage is still missing. |
| M7.7 logic | `presentation-forced-reflexive`, `presentation-forced-transitive`, `presentation-success-pullback`, `presentation-forced-from-success`, `presentation-obligation-weaken`, `presentation-asymmetric-split`, cover and hypothesis-list laws. |
| M7.10 root logic | `presentation-semantic-root`; native `presentation semantic root` already ordinary. The semantic **step** is not. |
| M7.11 initial root | `map-initial-sector-fits`, `map-initial-part-fits`, `presentation-degree-root` have a passed fresh/continuation/reuse report. Confirm alternative-C replay and native integration in R0; do not rewrite these proofs. |

The initial-root report was completed at the end of the previous session:
`build/proof-dev/m711-degree-root-verify/report.json`. It records a fresh
`presentation-degree-root` proof of 12,642,638 generated calls / 5,884,093
exported steps / 65,983,978 bytes; its continuation takes 23,908 / 16,446 /
214,513 bytes. This report alone records `check-solution`, not the additional
alternative C check. Reports and snapshots may later be retired by retention.

Other useful small reports are `build/four-color/m75-weighted-native.json`
and `build/four-color/m76-degree-cap-native.json`. They include actual remaining
import names. Do not compare their counts as if they selected the same profile.

### Existing source map

- `prover/four-color/semantic-{bounds,pointwise,refinement,charge,exclusions}.*`
  and `semantic-guarded.inc`: generic vector/count proofs and actual-map closure.
- `part-map.c`, `part-map-*.inc`, `quiz-geometry.c`, `quiz-occurrence*.inc`:
  actual degree observations, movement, fitting and occurrence.
- `discharge-count.c` and its includes: actual counts, converse, native alignment,
  catalog validity, score readback, weighted sums, and uniform charge.
- `presentation-logic.c`, `presentation-degree-root.inc`: existing scope and root
  proofs. Keep new geometric branches in independently manageable modules.
- `prover/arithmetic/finite-sum*.inc`:
  reusable integer-sum laws. Search before adding another summation framework.
- `structural-laws.c`: exact native equation provider registration and dispatch.
- `experiment/semantic-bound-proof.cpp`: efficient semantic node composition.
- `experiment/uniform-bound-proof.h`, `guarded-bound-certificate.cpp`:
  the remaining legacy source-bound route to replace.
- `experiment/presentation-proof.h`: native semantic step/root consumers.

The definitions of the relevant meanings are in `definitions/four-color/`:
`source-bound.c`, `uniform-bound.c`, `part-split.c`, `presentation-scope.c`,
`presentation-root.c`, `discharge-score.c`, `discharge.c`, `semantic-bound.c`.
The `.h` files specify tuple layouts and enum namespaces.

## Mathematical argument and boundaries

Let E, N, F be the map edge, node and face permutations. Let
O(M,a,n) be the degree-observation list, five entries per sector. Write
Fit(B,M,a,n) for fitting B against that list. Outgoing(M,x) counts **rule
positions**, with duplicates, that fit exactly at F^-2(x). Then

```
score(M,x) = outgoing(M,E(x)) - outgoing(M,x)
charge(M,a) = 60 - 10*n + sum(score(M,x) over the n face darts)
```

The first part is already proved: actual matches produce occurrences; excluded
configurations forbid those matches; semantic upper/lower rule counts give
signed local score bounds; weighted double coverage bounds the full charge.
It remains to use these facts in source-bound and presentation consumers.

For presentations, `PS_VALID(n,(M,a))` means a minimal counterexample, a live
dart, face arity n, and **positive actual charge**. `PS_SUCCESS(B,n)` means no
such hub fits B. `PS_FORCED((A,B),n)` means every such hub fitting A also fits B.
An obligation is `H => (Forced(base,box) => Success(box))`, with H a scope of
already stated success hypotheses. This is the semantic assertion each node
must prove; a table index is only a way to retrieve its inputs.

Two important corrections are already identified:

1. `HA_PREMISE` now retains `HC_ENTRY_ALL`. The old premise lost the entry-size
   and site-range evidence. Native code supplies the already checked evidence;
   do not weaken the new theorem or recheck the finite entries.
2. `SB_CHECK` does **not** assert that every listed match has this source hub.
   Only a match leaf checks the selected match's hub. The old unrestricted
   `GB_AVOID_ALL` map transport cannot obtain every match's exclusion from
   geometry without that condition. This is an identified proof-interface gap,
   not a claimed kernel counterexample. Use active same-hub matches in R1–R3.

### Avoid these detours

- Do not prove `SB_NODE_ALL` sound by induction over a host proof table when the
  generator can apply the existing semantic count lemmas at each visited node.
- Do not add a validator/trace for presentation execution. The existing
  `PS_STEP` consumes only local evidence and immediate child claims.
- Induction over a mathematical list, finite sum, or typed part is appropriate.
  Packaging a bespoke execution into recursion and then proving it sound is not.
- Do not enumerate maps, observation vectors, or hub/site/coordinate triples.
  The catalog is fixed finite data; prove its small invariants once and cache.
- Do not replace the true incoming count by the converse overapproximation.
  Count identity on source indices and the converse inequality are already done.
- Do not repeat the C12/C3/C4/C5 converse work. Their exact native result is done.
- Do not turn a typed fan split into a claim about arbitrary flat vectors.
- Do not treat `DR_SYM` as a literal symmetric list: its comparison branch can
  omit a redundant reflected partner. R10–R12 address the actual semantics.

## Implementation order

The dependency DAG is [m7-remaining-plan.json](m7-remaining-plan.json).
These are bounded consumer obligations, not promises of one session each.
Keep a live implementation of the final step dispatcher as soon as R6/R8/R13
start closing cases. Missing cases must fail explicitly, never import a fallback.

| Order | Packages | Gate closed |
|---|---|---|
| 1 | R0 | Recover checked work and inventory actual remaining providers |
| 2 | R1 → R2 → R3 → R4 | Source bounds, uniform outgoing cap and outside-degree exclusion |
| 3 | R5 → R6 → R7 → R8 | Plain/typed split geometry and correct asymmetric scope |
| 4 | R9 → R10 → R11 → R12 → R13 | Charge-preserving similarity and closed/local reuse |
| 5 | R14 → R15 | All native presentation node kinds proved |
| 6 | R16 → R17 | Complete adapter inventory and bounded actual integration |

### R0 Recover the checked endpoints

Read `M7-Current.md` and the reports above. Confirm the new initial-root provider
is wired in `structural-laws.c`; finish its alternative C check if unrecorded.
The root builder exists in `presentation-degree-root.inc` and is not a new task.
Similarly preserve the checked native `uniform-charge-range` provider.

Make a compact ledger for each selected native import: exact equation, provider,
where used, existing named proof or missing obligation. Separate source,
semantic hubcap, scoped presentation, and full degree-root profiles. The recent
42-import hubcap and 16-import degree-cap reports include optional list/catalog
adapters; do not confuse those with the already proved core 47 equations.

Gate: exact next consumer is R1, with existing root/cap results reused. Do not
spend a new session rereading or rebuilding all M1–M7 preparation.

### R1 Source semantic bound

Use `localCountUpper(state,(table,bound))` with
`state=(box,excludedBoxes)` and `table=SB_TABLE(C)`. This asserts a bound for
every observation allowed by that state. Exclusions are box objects, not counts
of distinct rules; table counts preserve every original rule position.

Parameterize/reuse the existing count/refinement engine with the source table
as its upper table and no lower table. Its five source node cases are:

1. arithmetic leaf: sum retained possible contributions;
2. empty/excluded leaf: the state permits no observation;
3. rule split: meet with a selected table box versus exclude that box;
4. configuration match: the branch lies inside a proved forbidden match box;
5. coordinate split: use the existing semantic box-cover law.

Prepare a root adapter from that exact upper-bound predicate to `SB_INSTANCE`.
For external match exclusions, carry their proved no-fit facts or their semantic
guard explicitly. Use only cited same-hub matches; do not assert a same-hub
fold for every unused match in the input list.

Gate: a simple source DAG composes actual semantic upper bounds without
`source-bound-induction`. New names here are design obligations, not existing
theorems. Reuse `semantic-count-*`, refinement and exclusion APIs first.

### R2 Source native generator

Wire R1 into both standalone `--source` and the cases consumed by `--uniform` /
`--degree-cap`. `guarded-bound-certificate.cpp` currently rejects `--semantic`
with `--source`; adding an internal source semantic mode is necessary, merely
setting `MM4CT_SEMANTIC_BOUNDS` will not select it.

Reuse the existing proposal DAG and original indices as hints. Kernel proofs
must establish each selected refinement/leaf/merge. If a shorter semantic proof
skips a redundant hint, that is fine; do not accept an unproved child. Do not
turn source bounds into a signed discharge problem by manufacturing a fake
local-bound input and transporting back through large definitions.

Gate: the four real source cases (degrees 5,6,7,8; current proposed node counts
9,75,79,13) check with both C checkers. No source-table induction import is
registered/used in this path. Preserve bad-bound, missing-match, cyclic-node,
invalid-index and invalid-kind rejection tests.

### R3 Source bound on actual maps

For a minimal map and live anchor of the checked hub arity, instantiate R1 with
its actual observation vector. For each active match, combine its checked
`QM_CHECK`, same-hub fact, actual vector fit, and `quiz-match-occurrence`.
Configuration exclusion contradicts that occurrence, yielding the no-fit fact
needed by R1. Finish `SB_MAP_CONCLUSION` with the original safety assumptions.

Use a reusable active-match map theorem, not geometry rederived at every leaf.
An explicitly guarded/filter-selected list of active boxes is acceptable; share
its construction/readback. Do not change the meaning of unrelated guarded bounds.
Do not try to prove the unrestricted legacy map-transport adapter by silently
adding same-hub evidence. Retire it in this path.

Gate: no `source-bound-map-transport` import. Test a valid input containing an
unused other-hub match as well as a selected wrong-hub corruption. The former
must not become an illicit global hypothesis; the latter must fail validation.

### R4 Uniform source coverage

Prove the exact `UB_PREMISE => UB_CONCLUSION`. At arbitrary live x let
n=arity(x), a=F^-2(x). If `lo <= n < hi`, choose case index `n-lo` from the
checked contiguous case list. Its initial part fits by `map-initial-part-fits`,
its source conclusion applies at a, and `map-discharge-source-table` identifies
the count with Outgoing(M,x). Transport arity along the face once.

Outside `[lo,hi)`, every rule's checked length lies inside the support interval,
so no exact rule fit is possible. Use the indexed count characterization to get
zero; there is no need to evaluate another table or sample more arities.
For the actual data `[lo,hi)=[5,9)`, bound=5. Feed the uniform theorem to the
already proved `uniform-charge-range` to exclude positive charge outside [5,12).

Gate: remove `uniform-source-coverage`; both C checkers on the four source cases
and cap. Preserve rejection of incomplete/reordered support, restricted initial
parts, and the attempt to infer the same cutoff from bound 6. Do not run
`uniform-replay.py` yet: it also requests color/SAT diagram work.

### R5 Plain split on actual observations

Use the existing interval partition/box-cover theorem for the `PT_CHECK` kind-3
certificate. Specialize to O(M,a,n), using its checked length. Prove both coverage
and the one-branch predicate characterization needed to transfer a forced base.
No map surgery or typed constructor analysis is needed for this case.

Gate: inputs for the existing `presentation-asymmetric-split` theorem for kind1,
in either first-branch orientation; do not yet unfold the entire node dispatcher.

### R6 Existing typed constructor updates

For `TS_GOOD(part,spec)`, first treat splits that retain the sector constructor.
Prove the exact fitting characterization:

```
ExactFit(TS_SPLIT(p,(j,loc,k,high)), M,a)
  iff ExactFit(p,M,a) && branch(degree(loc at F^j(a)), k, high)
```

Here high=0 means `degree <= k`, high=1 means `degree > k`. Retain minimal-map,
live-anchor, validity, hub-length and good-split premises. Use raw decoded-field
readback and existing actual coordinate/fan lemmas. Instantiate the interval
split rule once at the updated coordinate; all other coordinates are shared.

Reference: `part.v` `part_update`, `updatePs` through `updateP8f3`, `fitp_split`.
Gate: exact local constructor laws for plain spoke/hat and already present fans.

### R7 Typed constructor promotion

Handle the remaining plain-to-degree-6/7/8 promotions when splitting a fan.
The exact spoke interval forces the corresponding face size; the newly exposed
fans satisfy [5,infinity) by the existing minimal-map face-size theorem. Reuse
the checked period/fan identities, rather than building a second geometric theory.

Then lift R6/R7 from the selected sector to the part using the shared prefix
index and fit/concat laws. Invalid specs retain the normalized part by definition;
do not discard totalization or claim the unguarded characterization.

Gate: typed fitting equivalence for all supported locations and constructors;
tests include exact6/7/8 promotion, low/high branches, last sector, invalid
location/cut and unavailable fan. The result is about actual maps, not all vectors.

### R8 Asymmetric split and fallback

Translate `PS_LOCAL_ROW` kinds1 and8 into the inputs of
`presentation-asymmetric-split`. For kind8 the left base is the split of the
typed base when that split is good, otherwise it is the concrete left child.
Use R7's common branch predicate for parent/base in the first case; reflexivity
handles the fallback. The right child's context adds **success of the first
child's base**, not merely its concrete box.

Keep scope hypotheses as semantic propositions. Apply the checked hypothesis
list laws to the native labels; do not prove soundness of label execution.
Gate: native one-step split cases close with immediate child proofs only, both
orders and fallback included. Preserve missing/escaping/extra label rejection.

### R9 Rotation preserves valid hubs

O(M,a,n)=A++B implies the appropriately advanced observation word is B++A;
`map-degree-prefix-compose`, `map-degree-prefix-period`, and
`map-degree-observations-split` already prove this geometry. Match the exact
`PT_ROT_INDEX` direction in the native kind-4 certificate, not an imagined shift.

Prove charge constant on a face. The mathematical score function is unchanged;
only the enumeration rotates. Reuse finite integer-sum exchange/reindexing and
the face-cycle bijection (or a two-block sum equality). The actual definition
uses a list, so reference `dscore_cface` is not itself a proof of that list step.
Transport live membership, arity, minimality and positive charge together.

Use `map-discharge-charge-same-face` on two live anchors with equal face
orbits. Rewrite the native total to its finite integer sum and its bounded
entries to `map-discharge-score-position`. Compare the two cycle enumerations
with a matrix indexed by their common arity. An entry is the score of the
row dart if the column dart is equal, and zero otherwise. In each row and
column the inverse of the other cycle gives the unique matching index.
Use `integer-finite-sum-delta` for each line and
`integer-finite-sum-interchange` once. The equal arities give the same
Euler term. This contract supplies positive-charge transport to an anchor
at a bounded face coordinate. The rotation fit consumer additionally
checks the native cut and uses the two observation blocks at that coordinate.

Gate: fitting a rotated box yields a fitting box at a **valid positive-charge**
hub. This supplies rotation success transport, not just coordinate equality.

### R10 Mirror fitting of typed parts

Use the existing M4 mirrored map and its proved minimality/carrier/face laws.
Prove exact fitting transport for `DR_MIRROR`: hats come from the neighboring
sector and fans reverse with constructor-dependent offsets. The operation is
not plain reversal of the five-entry flat list. Follow `part.v:fitp_mirror` and
reuse `map-quiz-*`, degree-sector and face-period results.

Prefer a generic constructor/readback lemma with a part-level induction once.
Do not instantiate all catalog parts to prove mirror geometry. Keep the source
part validity and exact length premises retained by native kinds5/7.

In the native map the edge permutation is preserved and the face permutation
is inverted. Write `a' = F^-1(a)` and `j = n-1-i`. At original sector `i`
of anchor `a`, the native mirror sector `j` of anchor `a'` has the same dart
`x`. The source hat at `j+1` uses `F^-1(x)`. The two hat rays satisfy
`E F^-2 E F^-1(x) = F(E F^2 E(x))` by `E^2=N^3=1` and `F=N^2 E`.
Face orbit invariance therefore gives equal hat degrees. The spoke copies at
`x`. At a tagged spoke of arity `m=5+t`, the ray at exponent `r` copies
the native mirror ray at exponent `m-r`. The fan fields of `DR_MIRROR_ROW`
implement precisely these indices. Use the full face period at the spoke
and the three bounded active constructor cases. The intended fit equation
compares `DR_MIRROR(p)` at `(M,a)` with `p` at `(mirror(M),a')`.
For the direct reuse direction apply the same equation on the mirrored map
and use the map-field involution. Use the mirror length law to cover a rank
mismatch when R11 applies the exact-fit equation.

Gate: actual mirror-fit equivalence for arbitrary valid typed parts, including
all active fan positions. Positive-charge preservation is R11/R12, not assumed.

### R11 Symmetrized rule contribution

This is a separate mathematical obligation, not bookkeeping. In `discharge.c`,
for each base rule p, q is five predecessor rotations of `DR_MIRROR(p)`.
`DR_SYM_ROW` contributes just p when `DR_CMP(p,q)==2`, otherwise q followed by p.
The base catalog has repeated rules, which must remain repeated.

Follow `discharge.v:dscore_mirror`. First prove typed comparison implies fit
containment (`part.v:fitp_cmp`) and the reflected/rotated q fit identity. Derive
the corresponding identity for the contribution of **one base-rule block**.
In the singleton branch use containment plus the involutive mirror/rotation
argument to obtain the reverse implication needed; do not assert p=q as data.
The two-entry branch exchanges the indicators. Short/nonmatching face lengths
give zero exact-fit contributions and must be handled explicitly.

Gate: a reusable block contribution law for the real conditional symmetrizer.
This avoids constructing a fictitious bijection of a list that need not be
literally closed under reflection. If a generic law needs validity/length
premises, discharge them using the proved fixed catalog validity.

### R12 Mirror preserves charge

Fold R11 over the base rule multiset once and obtain the native anchored
outgoing identity. The reference identity is
`outgoing(mirror(M), F_M(x)) = outgoing(M,x)`. Its reflected map uses
`edge' = F N`, while the native mirrored map uses `edge' = E`. Mapping the
reference reflected darts by `F^-1` gives the native selectors. With the R10
anchor convention the native outgoing identity is at `x` on both maps.
The mirrored `F^-2` anchor is `F^2(x)`, so its contribution corresponds to
the original mirror-part fit at `F^3(x)`. This is five original steps from
`F^-2(x)`, exactly the offset in the symmetrized block. Prove the block
identity with these anchors and use the R9 face enumeration interface for
the charge sums.

Gate: `PS_VALID` transports to the mirrored map, so R10 now supplies semantic
mirror-success transport. Share this once globally, not once per Similar node.

### R13 Local and closed reuse

Close kinds3–7 with R9/R12, subset fit monotonicity and existing scope logic.
Kinds3–5 use success of the cited **base** from the local hypothesis list.
Kinds6–7 consume the cited proved claim, empty labels, and base=box; obtain
unconditional success using forced reflexivity before transporting it.
The local step retains the cited base's width. Padded box containment checks
coordinates without asserting that width, while actual fit checks both.

Gate: label and closed reuse are distinct proved rules; the broad-base reuse
fixture still works. Self/future references, open claims reused as closed,
wrong mirror source, wrong rotation and batch scope leakage remain rejected.

### R14 Hubcap and reducibility terminals

Close kind0 using the already proved `HA_CONCLUSION`: actual fit under retained
source exclusions implies nonpositive charge, contradicting `PS_VALID`.
Retain validity and width of the cited hubcap part from assembly alignment.
Close kind2 using checked match occurrence and the corresponding configuration
exclusion. Keep the hub equality, box inclusion and safe-source index explicit.

Gate: each terminal is an ordinary scoped obligation independent of table
history. No new version of the hubcap or occurrence mathematics is needed.

### R15 Exact semantic step

Assemble R8, R13 and R14 by the finite kind distinction in `PS_LOCAL_ROW`.
Prove `PS_STEP(i,P) => PS_PROVED_CLAIM(i,P)` and then the exact equation used by
`presentation_equations`:

```
claim(i,P) = ite(step(i,P), true, claim(i,P))
```

Prepare roundedness once at this boundary. Dispatch through ordinary named
getters in `structural-laws.c`; remove `presentation semantic step` from imports.
Keep `prove_presentation_claims` as the native topological traversal applying
this equation to immediate children. Do not revive `scoped-presentation-induction`
or switch on `MM4CT_PRESENTATION_TABLE` to escape a missing case.

Gate: all nine node kinds are covered; the existing semantic root and checked
initial-degree-root close the actual presentation, with exclusions still explicit.

### R16 Remaining native adapter imports

Some recent fixtures still import elementary list/catalog equations even though
their semantic core is proved. Audit the actual selected profile, not just
`four_color_semantic_bound_law_available`. The recorded families include:

- box subset/disjoint/meet and index-prefix constructors;
- catalog append/source/target/sym constructors;
- box splice, decoded coordinate reads and subset offsets;
- `index-count-normalized`, `orbit-count`, `euler-cardinality`.

For each USED equation, instantiate the existing generic list, bounded-row,
count or map theorem in its exact native shape. One reusable recipe per schema;
no generic evaluator through entire values. Remove genuinely unused optional
imports from the profile instead of proving obsolete benchmark paths. Inspect
`structure-proof.cpp` for the exact equations; report fixtures currently list
registered assumptions, which alone does not establish export liveness.

Gate: every retained fixed provider in the source/presentation/hubcap profile
has an ordinary kernel proof. Different `checker-soundness`/`consumer-transport`
families need separate identification; their reused label does not imply the
same formula. No elementary import is relabeled as an M8/M9 assumption.

### R17 Final bounded integration

Run the real degree-5 presentation and a bounded reference typed/symmetry subtree
with the optimized semantic profile. Include both split orientations, a typed
promotion and fallback, local and closed rotation/mirror reuse, match and hubcap
terminals, uniform degree exclusion, and initial-root closure. Use the existing
reference-input scripts rather than artificial formulas with weaker premises.

Audit the actual exported dependencies and prefix assumptions, and check both C
checkers. Configuration exclusions must either be discharged by the ordinary M6
getters in a bounded integrated case, or remain clearly stated hypotheses of a
generic theorem. Do not claim the full 4CT from that conditional theorem.
No 633-graph/color replay or multi-gigabyte certificate is required here.

Gate: M7 native paths have no remaining M7 admissions, malformed cases still
fail, preparation/application costs are separated, docs/status are updated.
Only then label M7 complete. If a bounded actual integration is too large,
measure the cause and keep that gate open rather than substituting a trivial test.

## Verification and practical commands

Build only the current targets; serialize linking and proof execution:

```sh
make -j2 definitions/build-four-color-finitary-challenge prover/prove-four-color-finitary check-solution build/four-color/independent-check
python3 tools/proof-dev.py latest four-color-finitary
python3 tools/proof-dev.py report build/proof-dev/m711-degree-root-verify
python3 tools/proof-plan.py prover/four-color/m7-remaining-plan.json --source-only
python3 tools/proof-search.py --card presentation-asymmetric-split --kind theorem
```

For each new registered challenge, use `tools/proof-dev.py four-color-finitary
CHALLENGE --fragment finitary --mode verify --profile`, optionally with
`--state STATE.umd` from the same comparison baseline. Use managed outputs.
Discover the current state rather than depending on a historical snapshot path.
`check-solution` is automatic; the alternative C checker requires `challenge.umd`
in its working directory and the `.ump` on stdin. Retain artifacts only until
that replay/inspection finishes, record a compact result, then unpin/prune.

Native binaries: `build/four-color/guarded-bound-certificate`,
`build/four-color/hubcap-assembly-certificate`,
`build/four-color/presentation-certificate`. Inspect Makefile target names before
building. `experiment/bound-options.py:signed_environment(integrated=True)` is
the reproducible optimized profile; not every standalone switch currently uses
it. R2 fixes source routing. The standalone argument parsers are order-sensitive;
follow their usage instead of appending switches arbitrarily.

Relevant tests: `test-four-color-source-bound.py`, `test-four-color-hubcap.py`,
`test-four-color-hubcap-assembly.py`, `test-four-color-presentation-scope.py`,
`test-four-color-presentation-root.py`, and typed presentation tests found by
`rg --files tests`. Some currently assert OLD admission totals and small memory
caps; update to semantic provider/liveness assertions and measured bounded
budgets after replacement, while preserving every negative test.

`presentation-replay.py` has `--sample`, `--fan-line`, `--first-similar`,
`--scoped`, `--signed-bounds`, and `--whole-presentation --degree 5`. Start with
small scopes. `uniform-replay.py` also runs diagram color certificates: it is
not the small uniform-bound smoke test. Do not launch it accidentally.

Resource observations: recent ordinary native HA preparation needs about
1.6 GiB RSS; the four-case degree-cap test about 1.65 GiB RSS. They passed with
local virtual-address caps of 2 and 2.5 GiB respectively. A virtual-address OOM
is not evidence of a mathematical failure. Do not silently weaken checks or
raise all repository budgets. Keep disk below 5 GB and at most one deliberately
retained continuation. No background expensive jobs.

## Reference and friction notes

Use the supplied local `build/four-color/reference/part.v`, `present.v`,
`discharge.v`, `hubcap.v`, `unavoidability.v`. Find lemmas by name, not historical
line offsets. The main remaining arguments are `fitp_split`, `fitp_mirror`,
`dscore_cface`, `dscore_mirror`, `succeed_by_split`, `succeed_by_similarity`.
Do not copy the reference's proof-program architecture when native uM already
composes semantic facts directly.

Observed implementation friction is mainly preparation-order naming aliases:
bare unary symbols versus diagonal application, natural successor versus
ordinal successor, and named rows versus specialized context compositions.
Fix exact endpoints at a shared boundary, keep definitions folded, and add the
warm-order regression. Do not resolve them by broad unfolding. Predicate
roundedness and object evaluation are distinct; slot pointers cannot survive
kernel allocations. Load reusable dependencies before local fold scopes.

After each package update the short next-obligation entry in M7-Current.md,
record fresh/continuation/reuse and both-C evidence, and measure generated calls,
exported steps/bytes, time, and relevant memory/slots. Inclusive background
costs overlap: do not sum every cold theorem to estimate one shared certificate.
The M7.4 converse and pentagonal preparation must be reused, not regenerated
for each case. Stop bounded optimization after the consumer is efficient enough
and continue the unfinished mathematical path.
