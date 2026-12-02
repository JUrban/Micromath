# Completing the mathematical four-color proof

This is the active development plan after the full computational replay reported
on 2026-11-26. [MathematicalDebt.md](MathematicalDebt.md) records its evidence and
the 613 distinct fixed admitted equations. The computational result is relative
to those equations; none becomes mathematically established just by replaying it.
This plan supersedes the execution order in [AdmissionPlan.md](AdmissionPlan.md)
and [EndToEndPlan.md](EndToEndPlan.md), while retaining their consumer contracts.

The geometric objective is `challenge.fourcolor.four-color.v2`: every finite
graph admitting the defined continuous planar drawing has chromatic number
at most four.
First finish the combinatorial theorem from **finitary axioms**. Keep the
geometric transport separate; it uses the real/complex and Jordan library and
the universe strength of the existing geometric challenge.

## Strategy and existing results

There are two mathematical branches feeding the final contradiction:

* **Reducibility:** interpret the checked coloring certificates; show that an
  occurrence in a minimal counterexample would allow a smaller map's coloring
  to extend back, contradicting minimality.
* **Unavoidability:** interpret the checked discharging presentations; Euler's
  formula gives a positive-charge hub, while the checked exclusions and bounds
  rule out every possible degree.

These meet at “there is no minimal eligible counterexample.” Natural-number
minimality gives colorability of every eligible map. A further reduction and
geometric transport give the public graph theorem. The final assembly is small;
the substantial mathematics is in its premises.

Do not restart the already established infrastructure:

* [StructuralCompletion.md](StructuralCompletion.md): recursion splitting,
  summary/query laws, sorted views, finite reindexing and set-coded tree
  interpretation are proved. Only its two global soundness interfaces remain.
* [Closure.md](Closure.md): abstract matching-cover closure and extension implies
  goodness are proved. The missing work is interpreting the compiled data and
  proving that the actual exterior supplies a Kempe-closed family.
* [MatchingSplit.md](MatchingSplit.md), [MatchingRestrictions.md](MatchingRestrictions.md)
  and [MatchingEvenness.md](MatchingEvenness.md): involution, invariant selections,
  restrictions, evenness and first-chord splitting are available. Restricted
  carriers still retain their original labels.
* The ordinary list, function, cardinality, natural recursion and finite-sum
  libraries supply the general tools. Keep improvements in their mathematical
  homes instead of duplicating them inside the four-color project.

The dependency outline for the finitary work is also recorded in
[mathematical-plan.json](mathematical-plan.json). It intentionally contains
contract obligations, not invented theorem registrations or proof-status claims.
The [M3–M7 work packages](MathematicalStages.md) give concrete consumer
obligations, prerequisites, effort ranges and the points where estimates need
to be revisited after auditing the harder map interfaces.

## M0: Freeze and audit the mathematical contracts

1. Reconcile the server's 613 unique equations with the local schema constructors,
   recording exact endpoints, definition dependencies, consumers and the ordinary
   theorem getter that will replace each admission. Separate duplicate aliases
   and unused preparation from actual proof dependencies; do not infer usage
   from the inventory alone.
2. Write argument cards for the difficult interfaces first: exterior closure,
   contraction, presentation soundness and drawing transport. Compare their
   hypotheses with the reference. In particular, check ring simplicity,
   quasicubicity, connectedness, sparse contraction and the four-edge triad
   condition. Prove consequences of minimality; do not quietly add them to its
   definition. This is an early correctness audit, not a requirement to finish
   those proofs before the smaller families.
3. Introduce replacements through ordinary theorem getters and exact endpoint
   validation. A missing theorem keeps the ordinary integration unavailable.
   Keep the experimental path explicit while it still has admissions. Preserve
   the optimized consumer's equation whenever sound; report and repair a false
   or underspecified contract rather than proving a different, weaker result.

**Gate:** an exact obligation ledger and a consumer path for replacing one
family. The 613 count is a starting inventory, not a target number of new lemmas.

## M1: Prove the shared program equations

Completed, 2026-11-26: identity, bounded state shift and cons are proved from
finitary axioms. Both full-exporter admissions are removed. Fresh/continuation/
reuse, constructor coverage and shared/reloaded prefix checks pass; see
[ProgramLaws.md](ProgramLaws.md). The following lists the completed obligations.

1. Prove the cons equation of `colorProgramRun` from its defined recursion:
   running on `cons(a,l)` emits the head and runs the advanced program on the
   tail. Preserve whole-list normalization for malformed arguments.
2. Prove the identity-program equation `run(l,identity) = toList(l)` by the
   existing list induction/recursion interface. These replace the two formerly admitted
   interfaces at indices 1 and 2 of `four_color_flip_interfaces` in
   `definitions/four-color/flips.c`; the empty equation is already derived.
3. Replace those two admissions in the flip compiler and check all constructor
   branches, not just states occurring in cf219. Name and retain these two
   universal facts; concrete state specialization remains the existing compiler.

**Gate:** no transducer-induction admission; unchanged concrete proof shapes.
This is the first implementation milestone after M0, with a small, direct
consumer and no dependency on planar graph theory.

## M2: Interpret colors, traces and extension witnesses

Completed, 2026-11-26: all **251** interface admissions replaced by ordinary
finitary proofs and loaded by the experimental exporter. See
[InterpreterLaws.md](InterpreterLaws.md) for exact contracts and measurements.
Seeds prove interior/compatibility soundness, extension and semantic goodness;
Kempe and observation consumers retain that same predicate. The efficient
seed-disjunction equation is proved once, not used as the semantic definition.
All 24 palette observation exclusions now follow from supported words, pointwise
palette identification, trace covariance and backwards goodness. Their
nonempty-boundary carrier corrects the old false empty-boundary contract.
The core admission count is 152, sparse prefix 162; the full projected count is
360 (not regenerated). No per-coloring semantic reconstruction was introduced.

The completed work was:

1. Connect packed colors and traces to the semantic definitions: clamping,
   palette action, cyclic differences, active-port ranks, flip validity and
   normalization. Prove tables and direction/palette specializations once from
   shared laws. An active-port index is not an original word index.
2. Prove observation and witness-decoding equations against those meanings.
   Cover seed evaluation, bit/ordinal conversion and reconstruction, keeping
   the existing balanced/block representation and direct SAT-facing equations.
3. Prove that a checked interior assignment gives the defined extension at its
   boundary. Use the existing extension-to-goodness theorem. Justify palette
   normalization and the lexicographic reduction used by the SAT encoding.

**Gate:** the observation/seed and extension interfaces have ordinary proofs,
including their guarded forms consumed by SAT. No per-coloring semantic proof
is rebuilt: the computation still instantiates shared equations. The current
229 observation/seed and 22 extension equations are interface counts, not a
promise that every one is an elementary table fact.

## M3: Connect compiled covers to matching semantics

**Interface redesign implemented:** follow
[SemanticInterfaceReview.md](SemanticInterfaceReview.md). Target semantic
matching coverage and predecessor goodness directly. Preserve the shared
Boolean cover algebra and finite-state flip recipes, but avoid proving their
meaning through an unnecessary choice-based enumeration of all matchings.
The compiler now produces semantic matching coverage once per shared cover,
and predecessor goodness uses the semantic mask action. Raw Boolean folds
remain unrounded; prove their rounded quantified interpretation globally.
The steps below are the remaining mathematical obligations.

1. Prove order-preserving relabeling for interval matchings. Use it on the
   already proved first-chord restrictions to obtain genuine initial-segment
   subproblems, with empty intervals included.
2. Prove the Catalan constructor interpretation and its coverage: every legal
   matching decomposes through a constructor, and each constructor gives a
   legal matching. Connect the recursive chord/selection code to invariant
   matching selections. Prove uniqueness only where the compiler uses it.
3. Interpret the coverage polynomial/cover certificate as `matchingCover` and
   the flip code as the semantic trace flip. Apply `diagram-cover-good` to
   derive the sufficient-flips interface. Do not repeat the already proved
   quantified goodness argument for every compiled rule.

**Gate:** sufficient-flip compilation is based on ordinary theorems. Together
with M1–M2, the existing coloring/SAT certificate establishes its defined
reducibility conclusion without the original core 405 admissions (the current
cf001+cf004 integration retains ten later mathematical assumptions). This is still distinct
from excluding an occurrence in a minimal planar map.

## M4: Establish finite-map and patch interfaces

The M4 gates are closed. The final reduction combines the checked
selection, rerooting, paired deletion, perimeter geometry and coloring
restriction. Reproduction and the saved checkpoint are recorded in
[Current.md](Current.md).

Implementation order (stable task IDs are preserved):

1. **M4.2 → M4.10 → M4.11 → M4.12a:** develop finite orbit/component laws,
   then prove `structure-soundness` directly from the
   checked cycle, rank, Euler, ring and incidence witnesses, and prove
   `encoding-soundness` from finite graph relabeling and edge exhaustion.
   These branches need orbit/finite-function theory, not deletion or gluing.
2. **M4.3 → M4.4 → M4.12b:** relate clamped colorings to finite functions and
   prove relabeling and mirror/reroot transport. Derive reflected configuration
   exclusion by transporting an
   occurrence and minimality through the actual checked mirror convention.
   This closes the M4.12 aggregate gate.
3. **M4.9:** prove coloring restriction/gluing from the explicit semantic
   patch premises, independently of constructing a patch from an occurrence.
4. **M4.5 → M4.6 → M4.7 → M4.8a → M4.8b:** prove coupled deletion,
   orbit/Euler accounting, conditional perimeter/color transport, finite
   separation and perimeter selection. This closes the M4.8 aggregate gate.
   Do not import the continuous Jordan theorem or require universes.

[M4.1's audit](MapAudit.md) fixes the consumer hypotheses and removes those
unnecessary dependencies. It also separates finite Euler separation from its
perimeter-selection consequence (M4.8a/b), and compact encoding soundness from
reflection (M4.12a/b). A semantic patch relation supplies gluing premises;
extracting that patch from an occurrence remains M5/M6 work. No recursive
execution predicate is needed around the individual map rules.

**Gate:** structural witnesses and reflection imply their exact semantic
conclusions. Avoid reproving concrete table lookups or translating all graphs
into a second data representation. The general surgery facts will also feed
Kempe closure, contraction and discharging.

## M5: Prove minimal-map structure and exterior Kempe closure

Execution order and exact contracts: [M5-Sol.md](M5-Sol.md). The 2026-11-28
audit separates generic perimeter closure from occurrence extraction. Small-ring
Birkhoff results use Kempe closure, so they cannot be prerequisites of the
general closure theorem. M4 already supplies the selected perimeter reduction.

1. Use least natural dart count to obtain a minimal eligible counterexample
   from any eligible noncolorable map. Prove connectedness and cubicity without
   strengthening eligibility.
2. Define the semantic finite family of traces realized by colorings of a
   general planar plain quasicubic-perimeter map. Prove palette/rotation
   transport and `kempeClosed` by map-size induction through M4's reductions.
   Use direct matching insertion and adjacent-port smoothing, not a chromogram
   program and interpreter. For each trace and direction, one matching must
   support **every** compatible selection.
3. Prove the needed Birkhoff/small-ring consequences. Compose the small finite
   boundary checks from semantic extension/closure lemmas; do not port a
   coloring-tree evaluator merely to prove it sound. Establish explicit
   cut/sew maps and derive the required face-degree/separation consequences.
4. Extract a disk/remainder patch from an occurrence, proving preembedding
   injectivity and the required geometry. Specialize general closure to this
   exterior, preserving the exact seam orientation. Connect it directly to
   goodness and coloring gluing, keeping M6's initial-trace premise explicit.

**Gate:** the ordinary exterior family can be passed directly to the already
proved abstract goodness theorem. This is a major mathematical milestone;
enumerating boundary cases cannot replace it.

## M6: Turn reducibility into configuration exclusion

1. Under the checked occurrence and contraction premises, construct the reduced
   finite map and prove it is eligible and strictly smaller. Handle empty or
   degenerate remnants explicitly. Use the sparse and triad certificates where
   required; do not assume that every edge contraction preserves eligibility.
2. Obtain a reduced-map coloring by minimality. Prove its boundary satisfies
   the exact contracted-coloring premise of the computed certificate. Transfer
   it to the exterior family from M5.
3. Apply goodness to obtain an extending trace, then glue the interior and
   exterior colorings. Contradict noncolorability. Package the result in the
   existing configuration-exclusion interface, including its boundary/candidate,
   sparse-color and occurrence adapters.

**Gate:** a complete per-configuration exclusion from ordinary finitary axioms,
using the existing computational witness. Start with a small instance and a
contraction-sensitive fixture, then a bounded representative of the large path.
Do not stop at an abstract “good boundary” result and call it exclusion.

## M7: Prove discharging and presentation soundness

**Interface redesign implemented:** the outer generator now composes actual
semantic child claims through fixed step/root rules, retaining scope and source
safety guards. No proof-table induction is used by the integrated default.
Prove these local rules rather than reintroducing a validator-soundness theorem.
[Measured gate](SemanticInterfaceReview.md#implemented-redesign-and-measured-gate).

1. Prove the local rule and occurrence semantics. A certified occurrence forces
   the semantic configuration; a proved exclusion rules it out. Justify degree
   constraints, rotations and source-score identities with reusable map laws.
2. Prove semantic inference rules for bound and presentation constructors.
   Compose child theorems directly where feasible; reserve induction for
   mathematical data or a demonstrably useful compact evaluator. Preserve branch assumptions,
   label scopes and recursive references; a referenced result must be available
   with the required hypothesis. Use the existing native equations at leaves.
3. Connect the resulting bounds to actual discharge at a hub. Discharge the
   uniform-bound and degree-root semantic interfaces, retaining configuration
   exclusions as explicit premises until M6 supplies them.

**Gate:** each checked presentation implies its `PS_CONCLUSION`/`PR_CONCLUSION`
and each degree root excludes the specified positive-charge hub. This work can
follow M4 before M6 is finished: conditional soundness is useful and legitimate.
No repeat of the host search or new catalog enumeration is required.

## M8: Close the finitary theorem

Implementation order, exact native interfaces, the clean challenge boundary,
bounded local tests and server release gates are in [M8-Sol.md](M8-Sol.md)
and [m8-plan.json](m8-plan.json). The endpoint is the existing combinatorial
map-coloring definition from finitary axioms alone. Local server-readiness is
distinct from completing its full checked server replay. No full catalog run
is authorized locally for this stage.

1. Prove cancellation of all discharge transfers in the finite total. Combine
   Euler's formula with the minimal-map structure to prove positive total
   charge, then existence of a positive-charge hub. Establish the exact
   `Euler-positive-charge` interface, not a special result for one table.
2. Prove the interval assembly laws: empty interval, one-degree extension,
   inside/outside coverage and positive-hub elimination. These are small logical
   wrappers and may be implemented earlier; they are not the difficult part of
   this phase. Feed them the existing roots for degrees 5..11 and the uniform
   outside bound, now backed by M6–M7.
3. Conclude no minimal eligible counterexample and apply the minimality result
   to prove the defined combinatorial theorem. Export it as a separately usable
   ordinary finitary theorem.

**Gate:** no fixed admissions in the combinatorial dependency closure. A
conditional assembly with assumed configuration exclusions or charge laws does
not meet this gate.

## M9: Prove the drawing-to-map and coloring bridge

Follow the [M9 implementation and server handoff](M9-Sol.md). Construct the
rotation map on the original vertex-edge incidences. Grow each 2-connected
block from a drawn cycle by adding paths from the original drawing. Each
path splits one Jordan face by the crosscut theorem. This gives Euler's
formula for the block. Splice maps at cut vertices and assemble components.
Coning the faces and dualizing
then gives the precise map eligibility required by M8, including for drawings
with bridges or vertices of degree greater than four.

The [three-arm obstruction, crosscut and general ear insertion](M9-Current.md#crosscut-and-ear-insertion)
are checked. The [remaining local work](M9-Sol.md#4-retire-the-polygonal-access-experiment)
starts with cleanup, then uses the insertion invariant to construct the map
and transport its coloring.

**Local gate:** prove the entire implication from the closed combinatorial
theorem to the public chromatic-number bound on one universe.
**Release gate:** replay one certificate from the clean geometric challenge
through both C checkers, with the combinatorial antecedent discharged in the
same recording. The handoff separates the locally checkable bridge from the
server-only catalog and gives the checkpoint and evidence requirements.

## Verification and integration policy

At every family milestone:

1. Prove each exact interface through a getter and verify fresh construction,
   continuation and saved-result reuse. Test unused constructor branches too.
   Confirm that its admission disappears from the experimental inventory.
2. Compare the same bounded computational inputs before and after replacement.
   Report shared mathematical preparation separately from per-instance work:
   generated calls, exported steps/bytes, generation time, slots and memory.
   The intended extra cost is a shared background proof, not repeated semantic
   unfolding at every coloring, lookup or presentation node.
3. Preserve direct compiled theorem shapes and caches. Prove a general principle
   once, specialize it once per palette/program shape, then reuse across graphs.
   Retain useful named mathematics and release temporary applications.

For ordinary finitary development, use the existing runner with a registered
challenge, for example:

```sh
python3 tools/proof-dev.py four-color-finitary CHALLENGE \
  --fragment finitary --mode verify --profile
python3 tools/proof-plan.py prover/four-color/mathematical-plan.json
```

Use small constructor/integration tests routinely. Full 633-graph and complete
degree replays belong at major integration gates on the server, with reusable
prepared inputs, streaming/checkpointing and both checkers. Keep local generated
artifacts within the repository's 5 GB limit. Do not rerun a 46+ GB certificate
after every library lemma.

Finally, produce a proof beginning at ordinary axioms, with the mathematical
background included in its checked dependencies. A dump containing proved facts
does not by itself certify their derivation to an independent checker. Reuse
the prepared computation inputs; arrange recording/remapping or regenerate the
compiled proof as necessary. Old checkpoints against the admitted prefix are
regression evidence, not automatically a prefix of the new ordinary proof.

## Reference map and next action

Use the pinned source identified by `data/reference.sha256`, available under
`build/four-color/reference`, as an argument guide:

| Obligation | Reference starting points |
| --- | --- |
| Coloring, minimality, mirror transport | `coloring.v` |
| Exterior closure and trace transformations | `kempe.v`, especially `Kempe_map` |
| Patch/map structure and interior extension | `cfmap.v`, `cfcolor.v` |
| Contraction correctness and sparsity | `cfcontract.v`, `cfctr_correct`, `sparse_cfctr` |
| Local bounds and presentation soundness | `discharge.v`, `hubcap.v`, `present.v` |
| Final reducibility/unavoidability composition | `reducibility.v`, `unavoidability.v`, `combinatorial4ct.v` |

Follow the arguments, not the reference's entire implementation or data layout.
Our existing definitions and optimized consumer interfaces determine which
lemmas are actually needed. General matching/finite-map facts are reusable;
per-configuration source facts should continue to come from certificates.

**M4.10 is complete:** dense and indexed structural witnesses imply raw map
validity and Euler planarity; all finishing results pass fresh/continuation/reuse
and both checkers. See [StructuralSemantics.md](StructuralSemantics.md).

**Next stretch:** M4.11, structural witnesses imply the patch interface.
M1–M3 are independently checked and integrated, including sufficient-flip
rules. M4.1's hypothesis audit is complete; M4.2's 38
[orbit/component laws](Orbits.md) are independently checked under finitary axioms.
See [Current.md](Current.md) for checked costs/reproduction and
[MapAudit.md](MapAudit.md) for the exact next consumers. M0's full admission
ledger remains a separate obligation. The effort ranges are planning judgments,
not promises of one-turn completion.
