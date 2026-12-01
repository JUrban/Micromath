# M8: finitary four-color theorem, from ordinary axioms

## Objective and status

**M8 implementation and local release verification are complete.** Both C
checkers accepted the finitary mathematics, conditional assembly, live source
and degree-5 exclusion. The clean rebuild and bounded checkpoint tests passed.
See [M8-Current.md](M8-Current.md) for the evidence and
[ServerRun.md](ServerRun.md) for the production command. Verification of the
unconditional theorem requires the full server replay against the clean challenge.

The target is the existing definition `require_combinatorial_four_color`:

```
all M. mapEligible(M) => exists c. mapColoring(M,c)
```

Here maps have finite darts and edge/node/face permutations. Eligibility is
Euler planarity, bridgelessness, plainness and precubicity. The coloring is
constant on face orbits and different across edges. This is the combinatorial
face-coloring formulation; it does not yet assert the continuous planar-drawing
theorem. M9 supplies that bridge. Do not silently change the target or introduce
the drawing bridge as an assumption.

The challenge must contain **only the finitary axioms and definitions**. The
proof must include all used library preparation, the computational certificates,
and final assembly. A theorem-loaded snapshot is not the base for final checking.
No universe, fixed admission, configuration exclusion, degree exclusion, or
positive-charge assertion may be added to that base.

Read root `AGENTS.md`, [ProofDevelopment](../ProofDevelopment.md),
[Current.md](Current.md), and [M7-Current.md](M7-Current.md).
The task DAG is [m8-plan.json](m8-plan.json). Proposed theorem identifiers below
are contracts, not claims that getters already exist. Search before creating them.

## Audited starting point

M7's ordinary native providers cover the signed source, hubcap and presentation
paths. The recorded whole degree-5, Similar, typed promotion/fallback, uniform
and scoped fixtures passed both C checkers with zero registered/used/exported
M7 imports. Their configuration exclusions and scoped forcing remain explicit
hypotheses. That is the intended M7 endpoint, not an unconditional 4CT proof.

Existing reusable consumers:

- `presentation-degree-root`: exclusions imply no positive-charge hub at the
  supplied degree. Direct semantic steps consume their child theorems.
- `uniform-charge-range`: source exclusions imply the outside-5..11 bound.
- M6's `ExclusionCatalog` and occurrence/candidate interfaces: the actual
  structural and coloring certificates establish configuration exclusions.
- `minimal-counterexample-reduction`: no minimal map implies the combinatorial
  theorem. M5 also supplies nonempty connectedness and cubicity of minimal maps.
- `assembly.cpp`: already assembles a combinatorial result when `geometric=false`.
  It does not introduce assumptions itself.

The audited M7 server path had the following gaps:

- `experiment/final-assembly.h` admits positive charge and calls
  `declare_assembly_laws(..., true)`; it selects the geometric `four-color` target.
- `experiment/assembly-laws.h` admits four interval/elimination laws and the
  geometric bridge. Minimality already comes from an ordinary getter.
- `experiment/flip-certificate.cpp`, in its final-assembly initialization,
  explicitly calls `axioms_declare_universes("1")`.
- Its snapshot is written after experimental preparation, before recording.
  Replacing an admission by an ordinary theorem *before that snapshot* would
  still leave an unproved theorem in the checker's base. Move proof preparation
  into the recording; do not merely empty the sidecar inventory.
- Existing checkpoints are tied to the old prefix, symbols and theorem slots.
  Reuse untrusted, hash-checked inputs, not old proof/state prefixes.

## Mathematical argument

Assume a minimal eligible counterexample M. M5 gives a nonempty connected cubic
map. Let D be its darts, and E, N, F its edge, node and face orbit families.
Use finite enumerations, not a set of all finite maps or an infinite sequence.

1. For any integer-valued outgoing transfer t on D,
   `sum[d in D] (t(edge(d)) - t(d)) = 0`, since edge is a permutation of D.
   This argument is independent of the discharging rule catalog.
2. Face orbits partition D. Sum the actual face charges once per face, using
   `map-discharge-charge-same-face` to remove representative dependence.
   The score contribution is the dart sum from (1).
3. Plainness gives `|D| = 2|E|`; cubicity gives `|D| = 3|N|`;
   planarity and connectedness give `|N| + |E| + |F| = |D| + 2`.
   The total charge is therefore `60|F| - 10|D| = 120`.
4. A finite integer sum equal to 120 has a positive entry. Choose a dart of
   that nonempty face: it has positive `mapDischargeCharge`.
5. The computed degrees 5..11 and the uniform outside bound exclude every
   positive-charge dart. Contradiction. M5's minimality reduction finishes.

All integer arithmetic should use the existing library and normal numerals.
There is no need to evaluate the discharging rules on the arbitrary map.
Do not sum one full face charge per dart: that weights faces by their arities
and destroys the Euler identity. The intermediate sum is over faces once each.

## M8.1 — Pin the clean target and recording boundary

Register a definitions-only finitary challenge for the existing combinatorial
symbol. A name such as `four-color-combinatorial` avoids confusion with the
existing geometric `four-color`. Put it in the finitary builder, with no prover
dependency. Check its printed statement and axiom fragment.

Design the exporter to **load this supplied challenge**, attach definitions by
stable identifiers and validated bodies, then start recording before any
mathematical proof construction. Later graph/data definitions may be recorded.
Do not reconstruct an incompatible prefix and silently substitute it.

Gate: independent construction is reproducible; base theorem inventory consists
of the exact declared finitary axiom prefix followed by permitted definitions.
Checking this inventory uses actual theorem bodies, not printer `axiom` labels
or names. Inspect initialization helpers for proof-producing side effects.
If recording some startup proofs is necessary, record them after the clean base.

## M8.2 — Prove the four small assembly interfaces

Use ordinary getters and exact native shapes from `assembly-laws.h`:

```
true = excludedDegreeInterval(X,X)
(interval(X,Y) && excluded(Y)) => interval(X,natSucc(Y))
(outside(X,Y) && interval(X,Y)) => allDegreesExcluded
(minimalPositiveCharge && allDegreesExcluded) => noMinimalMap
```

Retain the existing `toNat` interpretation of endpoints and quantified degrees;
the extension must work even when Y is not already a natural. Check the normalized
degree argument in `PR_EXCLUDED_ARITY`. Use quantified elimination/introduction,
natural successor membership and Boolean composition. No concrete degree walk
or proof-program induction belongs in these four global lemmas.

Gate: fresh/continuation/reuse proofs; exact adapters accepted by `assembly.cpp`.
No extra assertion about any actual degree is available yet.

## M8.3 — Finite sum reindexing and partition interface

Start from `integer-finite-sum-{congruence,interchange,delta,add,scale,monotone}`
in arithmetic, and `finite-list-enumeration` / `finite-choice-enumeration` in
lists/cardinals. Reuse M7's finite double-sum argument in
`discharge-face-charge.inc`; do not create another sum evaluator.

Prove missing reusable contracts for a finite set with an injective enumeration:
sum invariant under a carrier bijection, and a sum over a finite disjoint
partition equals the sum over its members. One route is the delta/interchange
argument already used in M7; prefer it to bespoke permutation induction.
Keep general arithmetic/function facts in their existing library modules.

Specify paired data layouts and bound-function context masks before coding.
Expose semantic equations; enumerations are witnesses, not execution traces.
Prove any enumeration change once, not once per graph, face or rule.

Gate: arbitrary finite sets and bijections; empty and singleton carriers covered;
no assumptions about a particular discharging catalog. Document any necessary
new abstraction and its shared preparation/application cost.

## M8.4 — Transfer conservation and face total

Apply M8.3 to `t(edge(d))-t(d)` on the finite dart carrier. Keep t arbitrary
(or `toInt`-totalized), so no rule-fit reasoning occurs here. Specialize once to
`mapDischargeOutgoing` and the existing definition of `mapDischargeScore`.

Use the face partition and M7's score/charge laws to identify the sum of actual
`mapDischargeCharge` values with `60|F| - 10|D|`. The cycle enumeration visits
each face dart exactly once; use existing orbit cardinality and iterate laws.
Avoid a second low-level proof of same-face charge invariance.

Gate: a semantic conservation/face-total theorem usable on any map satisfying
its stated finite/permutation hypotheses. No source bounds, configurations,
presentation tables or coloring computations in its dependencies.

## M8.5 — Euler total and positive-charge existence

Reuse M5 `map-minimal-connected`, `map-minimal-cubic`, ordinary map orbit
partition/cardinality laws, and the definition of Euler planarity. Establish
the three cardinality equalities in the argument above and simplify in integers.
Do not confuse M7's local source-diagram `euler-cardinality` adapter with this
global minimal-map theorem.

Use finite-sum monotonicity to contradict the assumption that every entry is
nonpositive. Obtain a live representative dart and close exactly
`true = require_minimal_positive_charge(s) X Y`, including the quantified map.
No separate hypothesis that the minimal map exists is needed: the theorem is
universally conditional on minimality. Nonempty connectedness comes from M5.

Gate: an ordinary getter replacing `Euler-positive-charge`, checked fresh from
finitary axioms and on saved-result reuse with both C checkers. Count preparation
once; this proof must not be repeated for the seven degrees or 633 diagrams.

## M8.6 — Admission-free native provider closure

Audit the **whole selected production profile**, not only M7. Route all M1–M8
schemas through their ordinary providers. Graph shape specializations, color
block sizes, Catalan covers, palette cases, source formats and reflections must
produce proofs on demand. A missing provider fails with its schema name.

Make the production finitary path fail on *any* admission callback; retain old
experimental paths only as explicit separate modes if still needed. Do not
silently omit a schema that a consumer will need later. Record the requested
provider inventory and distinguish proved prerequisites from remaining explicit
hypotheses. A dry inventory can check coverage of layouts without color replay.

Gate: representative structural, coloring, reflection, source, typed/symmetry
and presentation fixtures run on the same strict profile. M7's zero-import
reports alone do not certify every coloring specialization in the full batch.

## M8.7 — Record preparation and compose actual exclusions

Wire M8.1's clean-base recording into the existing bounded-window exporter.
Prepare global mathematics once, with named getters and valid cache lifetimes.
Keep the current efficient generated algorithms and balanced/shared recipes.
Do not run general unfolding at each native application.

For each required configuration, compose structural validity, seed soundness,
semantic Kempe goodness, SAT refutation and M6 into its actual exclusion. Add
that fact to `ExclusionCatalog`. Derive reflected entries through the proved
reflection transport. Supply exclusions to the source and presentation consumers;
do not accept them by name, by a Boolean host assertion, or from the input cache.

Audit every theorem retained across graph retirement: named global lemmas,
exclusions and stage results survive; temporary coloring/UP proofs are released.
Report mathematical preparation separately from per-configuration computation.

Gate: a bounded real configuration exclusion, including its coloring proof,
checks from the clean finitary base in both C checkers. The same test with one
required exclusion missing must fail to close its consumer.

## M8.8 — Combinatorial final assembly

Replace the five finitary admissions (four from M8.2, one from M8.5), call the
proved minimality reduction, and invoke `assemble_four_color(..., false)`.
Use ordinary definitions of the seven degree conclusions and outside interval
`[5,12)`. Feed actual native results, discharging all configuration hypotheses.

Require the final theorem to be exactly `true = challenge X Y`, where challenge
is the independently built combinatorial symbol. Do not call the geometric
getter or load a universe as a side effect. Preserve the final-step emission
needed when the result was previously cached.

Gate locally: check the complete **conditional** seven-input assembly theorem
from clean axioms, plus real bounded source/degree/exclusion compositions.
Its uncomputed degree inputs remain explicit hypotheses. It is not a miniature
unconditional 4CT proof, and must not be advertised as one. The server alone
discharges every concrete input and obtains the unconditional conclusion.

## M8.9 — Checkpoint and stream integrity

Reuse the current proof windows and bounded cross-window fact sharing. Add a
checkpoint for shared mathematical preparation if it is expensive to repeat.
Every saved state must have the complete proof prefix that establishes it from
the clean challenge. Restoring generation state must not make its theorems
trusted inputs to the final checkers.

Both C checkers start from the same clean challenge and replay all saved chunks
then the resumed suffix. Joining chunks preserves framing, theorem references
and definitions; never concatenate independent `.ump` streams naively. Persist
challenge hash, fragment/target, input hashes, stage, offsets, chunk hashes,
state binding and compatible build/profile metadata. Reject old admitted-prefix
checkpoints and incompatible resumed states. A compatible new binary may reuse
inputs; state compatibility needs explicit validation, not a path match.

Gate: bounded interrupted/resumed and uninterrupted runs both check. Test a
missing/reordered/truncated chunk, changed base and stale state. After resuming,
verify the full reconstructed stream, not just its suffix against a state dump.
Expose generated/exported steps, uncompressed stream bytes, compressed stored
bytes, peak memory and slots separately. Keep full export memory bounded.

## M8.10 — Local release gate and server runbook

Local gate (no full catalog run):

1. Fresh/reuse checks for new M8 mathematical getters, both C checkers.
2. Definitions-only clean-base audit and statement/fragment verification.
3. The bounded production consumers from M8.6–8, with empty admission inventory.
4. Conditional final assembly, malformed inputs and checkpoint tests.
5. Fresh-checkout build/preflight: no dependencies on an untracked local theory
   dump, stale binaries, or private scratch files. Inventory externally supplied
   reference data and prepared inputs with hashes and relocation instructions.
6. Explicit dry inventory for all 633 configurations and seven presentations,
   without executing full color proofs. Unsupported layouts are reported early.

Update `server-run.py`, `server-preflight.py`, `full-replay.py` and the runbook.
Give one documented finitary production command, a resume command, input-cache
reuse instructions, and commands for both standalone C checkers. Keep the
existing concise error reports. Proposed interface: `--target combinatorial`
plus an explicit clean `--challenge FILE`.
Preserve experimental/geometric behavior only under explicit separate selection.
Do not tell the user to run today's admitted `prove` path for this result.

The server sequence, once implemented, is:

1. User commits/pushes the branch; server pulls and rebuilds required targets.
2. Build clean finitary axioms and the definitions-only combinatorial challenge.
3. Preflight all cached untrusted inputs; reuse them without regenerating the
   expensive enumeration. Reject missing inputs before beginning proof work.
4. Generate shared mathematics, then all configuration exclusions, reflections,
   uniform bound, degree roots 5..11 and final combinatorial assembly.
5. Stream the complete proof from the clean base through `check-solution` and
   `build/four-color/independent-check`, retaining resumable compressed chunks.
6. Report success only when both exit successfully with `challenge proven`.
   Save base/proof hashes, counts and stage costs; optionally join chunks into
   one proof using the existing checkpoint export tool.

Use realistic server limits; the old completed run was about 46.5 GB
**uncompressed** and had an admitted prefix. It is a historical size reference,
not a validated estimate for this new pipeline. Mathematical preparation should
be shared once; compare per-graph generated/exported costs against the existing
algorithm before full replay. Do not promise a 20 GB result without measurement.

## Efficiency and stopping rules

M8.3–5 are the main mathematical work. M8.6–9 are essential integration work,
not consequences of a helper theorem passing. Keep one final assembly consumer
under development throughout. Never replace missing inputs by assertions to
make an end-to-end fixture appear complete.

No new traversal of recorded color/presentation computations is needed. The
only new inductions should be reusable mathematics about finite sums/partitions
where the library lacks it. Ordinary hypotheses are composed directly by the
existing native algorithms. Preserve the target of non-color computation below
one tenth of coloring, reporting shared mathematics separately and honestly.

Use managed `proof-dev.py` for library proofs. Bounded native runners remove
their large temporary certificates and retain small reports. Keep the workspace
under 5 GB. Do not run full presentations 6..11 or the full coloring catalog here.
Maintain `M8-Current.md` after implementation starts with exact next consumer,
checked report, reproduction command and any unresolved interface gap.
