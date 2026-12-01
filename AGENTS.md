# Writing and improving Micromath proofs

These instructions apply throughout this repository. The objective is a useful,
systematic mathematical library whose proofs are accepted by the existing kernel
and independent checker, with economical proof generation and certificates.

## Documentation map

Use this file for repository-wide rules and the following guides for details:

- [Proof development](prover/ProofDevelopment.md): helper discovery, theorem
  shapes, typed views, binder/fold APIs, diagnostics, scratch lifetimes, incremental
  builds, profiling, comparison, and fresh/continuation/reuse verification.
- [Tool reference](tools/README.md): commands, report fields, and tooling tests.
- [Jordan landing page](prover/jordan/README.md): build and inspect statements;
  [current plan](prover/jordan/Plan.md): obligations and development gates;
  [interfaces](prover/jordan/Interfaces.md): reusable lemmas and representation
  pitfalls; [research](prover/jordan/Research.md): mathematical proof strategy;
  [history](prover/jordan/History.md): completed trials and measured costs.
- [Jordan statement modules](definitions/jordan/README.md): adding challenge
  builders while preserving definition/prover separation and local rebuilds.

For Jordan work, start with [the continuation record](prover/jordan/Current.md),
then read the current plan and relevant interfaces before choosing
the next lemma. Keep changing mathematical status in that plan, not in this file.
For another topic, consult its corresponding definitions and prover guides.

## Boundaries

- **Do not modify `kernel.c`, `kernel.h`, or `implementations/`.** Report problems
  found there instead of fixing them as part of proof development.
- **Modify axioms only on explicit user demand.** This includes `axioms.*`,
  `axiom-declarations.*`, and any other code that introduces assumptions. A missing
  proof is not permission to strengthen the theory.
- **Prover-related code is open to improvement.** Refactor helpers, representations,
  caches, recipes, theorem organization, exporters, diagnostics, tests, and tools
  when useful. Do not ask permission for routine improvements within the task.
  Every resulting proof must ultimately pass the kernel and independent check.
  Do not weaken validation to make a proof pass.
- New mathematical definitions and challenges belong in `definitions/`. Keep
  their construction independent of the prover and limited to definitions,
  not new assumptions. Preserve the requested statement; do not quietly weaken
  a challenge to accommodate an incomplete proof.
- Never use `_set_thm`, metadata names, host-language assertions, or unchecked
  symbol identification to discharge a proof obligation. Metadata retrieves
  actual kernel theorems; it is not evidence by itself.
- Leave `Mathematics.md` to the user unless explicitly asked to edit it. Report
  mathematical or documentation changes that should be reflected there.
- Preserve unrelated work in the shared workspace. Do not stage, commit, or
  revert other changes as part of proof development unless requested.

## Start from the mathematics and existing library

Before a substantial proof, write down the argument and the interfaces of its
intermediate lemmas. Check the necessary hypotheses, totalization conventions,
binder depths, endpoint cases, and required axiom fragment. Use the weakest
suitable fragment; do not import universes for a finitary argument.

For a substantial multi-lemma result, keep one integration proof under development.
Write the complete argument and exact consumer contracts before adding more
local lemmas. Wire the final builder through ordinary theorem getters; a missing
dependency must keep it unavailable or make construction fail, never become a
placeholder fact. Conditional assembly lemmas are useful for checking interfaces,
but their hypotheses must remain explicit and they do not prove the final target.
Use an obligation DAG (see `tools/proof-plan.py` and the Jordan grid plan) to
connect each work item to the target. Keep contract-only tasks, implemented
builders, and independently checked results distinct. Choose milestones that
close a consumer's obligation, not an arbitrary count of new helper lemmas.

Search before adding a lemma or helper:

```sh
python3 tools/proof-search.py finite minimum --family topology --kind theorem
python3 tools/proof-search.py --card finite-sequence-minimum --kind theorem
python3 tools/proof-search.py --show finite-sequence-minimum --kind theorem
python3 tools/proof-search.py --show topology_finite_label_value
python3 tools/proof-search.py --uses finite-sequence-minimum --kind theorem
```

The source index identifies statements, callbacks, helper visibility, and direct
named prerequisites. It is not a complete C analysis or proof-status database.
Use `rg` and inspect the implementation when needed. A registered callback is not
a checked theorem, and an unsuccessful search does not establish absence.

Put reusable facts in their mathematical home: integer algebra in arithmetic,
function-graph facts in the function library, general topology outside Jordan
geometry. Avoid duplicate theories or parallel obsolete proof paths. Keep public
interfaces small, module-local helpers `static`, and shared private helpers in
the appropriate internal header. Prefer independently compiled topic modules
when an active file becomes a rebuild bottleneck.

Use the existing on-demand getters: `definition_require` for definitions and
`lemma_require` for named theorems. Reuse an existing result from the loaded
state or this run, and build it when absent. Preserve exact statement validation
and stable metadata identifiers; do not bypass the getter by rebuilding a whole
theory. See [the lemma-store contract](prover/core/lemma-store.h).

## Build the proof at the right level

- **Prefer semantic proof composition to recording a computation trace.**
  Generated steps should apply mathematical lemmas whose conclusions already
  express the intended semantic facts. Do not introduce an interpreter/state
  trace and a separate inductive soundness proof merely because it can be
  proved once globally. Separate computation from semantics only when doing
  so demonstrably reduces kernel-step cost; document the comparison and the
  semantic boundary. Generic folds with reusable mathematical laws are fine,
  but do not hide a bespoke execution trace behind such a name. Audit existing
  interfaces for this issue before investing in their soundness proofs.
- Use established algebraic and structural laws before unfolding definitions.
  Prove characterizations, closure, validity, context propagation, and congruence
  laws once, then reuse them. Do not re-establish an operation's valid output
  separately in every associativity or distributivity proof.
- Look for mathematical detours. Reuse image laws for preimages through inverse
  relations, duality for min/max, and existing induction or finite-order lemmas
  instead of repeating their underlying arguments.
- Make definitions and theorem shapes convenient for repeated applications.
  Prefer unconditional equalities with existing `toNat`/`toInt`/`toRat`/etc.
  totalizations when they express the intended result. Do not silently erase
  genuine domain or roundedness hypotheses.
- Package recurring multi-step arguments as named lemmas or shared proof recipes.
  Prepare templates in the shape consumers need, so applications avoid repeated
  packing, unpacking, implication conversion, and normalization.
- When quantifying a block of objects with the same quantifier, consider a paired
  argument rather than nested identical quantifiers. Choose and document an
  argument layout that simplifies the actual consumers; share tuple construction
  and projection facts where worthwhile.
- Control case splitting. Prove a lemma with one case split and reuse it for
  another variable instead of duplicating all combinations of signs or cases.

## Economical equality and term handling

Prefer direct kernel equality reasoning for unconditional rewrites. Distinguish
it from the object-language equality predicate and from conditional equality.
The kernel theorem `{out,f,x,y}` means `out = f x y`; `{a,b,X,Y}` is an equation
between symbols, whereas `true = eq(a,b)` is a proposition requiring the proved
introduction/elimination laws to connect it to that equation.

Use the representation supported by the surrounding proof pipeline. For
conditional rewriting, propagate consistently through either the prepared ite
machinery or equality congruence; avoid repeated conversions between them.
Use roundedness evidence from structure and cached laws rather than deriving it
anew. Neither arbitrary propositions nor arbitrary objects are automatically
equal to their rounded interpretations.

Share terms through the definition/prover infrastructure. When two expression
views already use the same kernel node, do not rebuild the surrounding expression
merely to propagate a change of view. When they are distinct nodes, any conversion
must have a kernel proof; a host-side claim that they are equal does not suffice.
Respect the unary convention and existing constructors instead of introducing
redundant application nodes.

Match lazily and keep named operations folded. Inspect a mismatch's endpoints,
orientation, guard, and binder depth before invoking definitional conversion.
Do not solve mismatches by indiscriminately unfolding large definitions or
increasing search budgets. A small, reusable conversion theorem is often the
right interface. Factor shared Boolean conditions before expensive Boolean
reasoning and reuse common Boolean schemas.
For suspected runaway unfolding, use the optional scoped kernel-call/unfold
budgets documented in `prover/ProofDevelopment.md`. Diagnose exhaustion before
raising limits; account for lazy prerequisite preparation in fresh runs.

For numeral calculations, use the normal-form arithmetic library. When converting
a structured encoding such as a universe count, rearrange the expression directly
into numeral form instead of evaluating every intermediate prefix number.

## Context, C, and theorem lifetimes

Read [prover/ProofDevelopment.md](prover/ProofDevelopment.md) for concrete API
contracts, theorem views, folding, diagnostics, and scratch handling.

- Distinguish object evaluation (`fol_value`) from rounded proposition evaluation
  (`fol_evaluate`), and object from predicate congruence.
- Prove and cache context laws for defined constants, including inside recursive
  constructions. Avoid repeatedly expanding their full bodies during transport.
  Use binder-aware folds and congruence with the correct argument masks.
- Load prerequisites before opening local fold scopes where possible; close
  scopes in reverse order. Correctness must not depend on whether a previous
  theorem happened to prepare a context law or a named constructor.
- Lifting free data and rebasing a binder body are different operations. Preserve
  the bound argument when using `ctxKeep`. Do not infer pair eta:
  `pair(p0(z),p1(z)) = z` is not valid for an arbitrary object.
- Copy `ThmBody` before kernel calls that may reallocate theorem storage. Never
  retain a `get_thm()` pointer across such calls.
- Use scratch scopes and scratch-return helpers for temporary derivations.
  Scratch marks are lifetime markers, not slot indices. Retain named, useful
  mathematical facts; release temporary applications and intermediate equalities
  when no longer needed. Caches must respect theorem-slot lifetimes and reuse.
- Prefer deliberate reuse of a known theorem over broad caches of arbitrary
  results. Keep temporary caches bounded; measure memory and theorem slots as
  well as steps when processing large proofs.
- Respect C evaluation order and expression lifetimes. Sequence side-effecting
  construction calls explicitly when order affects correctness or dump layout.
  Never let pointers to block-lifetime expression compound literals escape their
  block. Do not edit source files while those files are being compiled.

## Development and verification loop

Use the existing runner and fresh output directories:

```sh
# Fast checked development from an existing theory:
python3 tools/proof-dev.py topology CHALLENGE --state theory.umd --profile --output build/before
# Repeat from the SAME initial theory after an optimization:
python3 tools/proof-dev.py topology CHALLENGE --state theory.umd --profile --output build/after
python3 tools/proof-dev.py compare build/before build/after
# Milestone verification, including fresh construction and saved-result reuse:
python3 tools/proof-dev.py topology CHALLENGE --state theory.umd --mode verify --profile
```

Replace the family and challenge as appropriate. `quick` still independently
checks the certificate. `verify` tests continuation, fresh construction, and
reuse of the saved result. Fresh checking is essential: continuation can hide
missing dependencies or initialization-order bugs. Ensure the fresh base has
the intended axiom strength; `--base` selects it explicitly when necessary.

Use `--debug --profile` and bounded diagnostics to investigate failures. Build
only the needed targets while iterating; use broader tests when shared changes
justify them. `--no-build` is appropriate only when the binaries are known to be
current. Restore optimized compilation for performance measurements. Preserve
logs and reports rather than relying on remembered console output.

For a milestone, check the relevant dependency chain and each new result as
appropriate. Add targeted regressions for infrastructure bugs, lifetime errors,
or preparation-order failures. A passing final challenge does not automatically
test every unused library theorem. State exactly which checks ran.

## Measure and report honestly

Keep the entire workspace below **5 GB**, as requested by the user. Check disk
usage before a substantial verification batch and prune reproducible generated
artifacts before approaching that limit. Keep the current continuation state,
necessary checkpoints, and small reports/logs; do not keep every intermediate
dump, certificate, or old trial state. Run `proof-dev.py` in its default managed
output tree (`build/proof-dev`), including when giving a descriptive `--output`.
The runner automatically retains two successful checkpoints and one failed run
per family; only five recent runs plus the retained failure keep detailed
profiles and compressed logs. Older reports become compact cost/check summaries.
Use `proof-dev.py latest FAMILY` to locate the current checkpoint; historical
report paths may have been retired. `proof-dev.py prune` also applies this policy
on demand. Active runs and their inputs are protected by locks.

Use `--keep-artifacts` (or a `.keep-artifacts` marker in a run) only for a concrete
inspection/export or comparison-baseline need. Remove the marker afterward.
Do not accumulate pins. Custom outputs outside the managed tree need explicit
cleanup. Never prune sources, user-supplied examples, or external checkouts as
routine cleanup. See [retention details](tools/README.md).

Keep the working context small. Start from a compact theorem card and follow
its source links only as needed; do not repeatedly read whole proof modules.
Use `proof-dev.py report DIR` for results. Keep full logs/profile tables only
within the bounded recent-run retention window. The runner prints compact checked results by default; `--verbose` restores
command-by-command output. On failure, start from the bounded diagnostic excerpt.

Maintain one short continuation record per active project: the exact next
consumer obligation, reusable interfaces, latest checked report/state, one
reproduction command, and unresolved representation issues. Link to plans and
reports rather than copying their history. Update it at a milestone or before
handoff. Choose local goals that close a mathematical interface; helper counts
are not a completion criterion.

Token counters are external telemetry, not kernel cost. If a local goal exposes
a cumulative counter, record its scope/source and a start/end pair spanning the
work, including failed attempts and tooling. Use `proof-dev.py tokens` after the
milestone; see [the tool reference](tools/README.md#compact-workflow-and-token-measurements).
Never infer token usage from files, elapsed time, kernel calls, or a paused/stale
goal counter. Missing telemetry means unmeasured. Do not create or change a goal
unless requested by the user.

Bound optimization detours: profile first, address an expensive or repeatedly
used operation, compare the same inputs, and stop once the targeted issue is
resolved. Keep a candidate only for measured benefit or a stated reusable
interface benefit. Then return to the consumer obligation; avoid polishing every
small helper before advancing the mathematics.

At each substantial milestone, record generated kernel calls, exported steps,
certificate bytes, and generation time. For resource-sensitive changes also
measure theorem slots and memory. Compare the same initial state, challenge,
options, and build configuration; heed the comparison tool's warnings.

Keep these distinctions explicit:

- **Generated calls** are work performed during proof construction.
- **Exported steps/bytes** describe the certificate after dependency pruning.
- **Named preparation** counts work owned by other named builders, including
  shared recipe derivation; **target** excludes nested named builds; **outside**
  covers work outside named builders. These partition generated calls.
- **Inclusive costs overlap.** Sum own/exclusive costs, not inclusive costs.
  Unnamed lazy preparation remains attributed to its enclosing builder. The
  target count is not a hypothetical cost with every prerequisite preloaded.
- There is no general per-lemma exported cost: dependencies can be shared and
  unused work can disappear during export.

Investigate large generated/exported gaps. Avoid work that export will discard
when practical, but do not call a cache an improvement merely because it reduces
discarded calls while making generation slower. Include the preparation cost of
new reusable lemmas and show their application cost separately. A useful general
abstraction can justify some added cost; explain and measure the tradeoff.

For organizational or instrumentation-only changes, compare challenge and proof
hashes where byte identity is expected. Run the independent checker regardless.
Keep current plans short, mark unfinished obligations explicitly, and put detailed
measurements in run reports and history documents. Do not label a mathematical
project complete while its central obligations remain unproved.

After a proof milestone, note which tools helped and any concrete workflow
friction encountered. Improve recurring bottlenecks and missing diagnostics;
prefer testing the workflow on real proofs over speculative tooling expansion.
