# Developing checked library proofs

This guide describes the prover, not additional trusted rules. Definitions are
built by `definitions/`; all theorem helpers must produce ordinary kernel steps.
The independent checker remains the acceptance boundary.

## Keep an integration proof and explicit obligations

For an existing project, start from its short continuation record, then run
`proof-plan.py PLAN --focus OBLIGATION --contract --source-only`. This reads the
local dependency closure and exact linked contract without a build. Use
`proof-dev.py inspect FAMILY CHALLENGE` to find a theorem's source and recent
attempts without remembering report directories. It includes the newest
failure/retry and largest own-call costs; use `report DIR --costs 5` for another
run. For one named helper use `inspect FAMILY CHALLENGE --report DIR --mode fresh
--lemma KEY`: this reports its own calls and build/load/reuse counts rather than
mistaking the whole prerequisite chain for the helper's cost. Avoid reading
large report JSON files into the working context. Historical checks never certify changed source. Use
`proof-search.py --card NAME --kind theorem --family FAMILY` for prerequisite
interfaces; follow source links only as needed. After a failure, use
`proof-dev.py retry DIR --show` to inspect the retained-input reproduction, then
retry without `--show`. Keep old status narratives in a separate history file so
resuming work does not require reconstructing the current task from them.

Before a multi-lemma development, write the complete argument and the exact
interfaces between its parts. Include how each hypothesis is obtained, witness
and tuple layouts, degenerate cases, and the final consumer. An informal label
such as "coverage" is not an interface. Distinguish supporting mathematical
contracts from statements already encoded as challenges.

Keep the final proof builder wired through ordinary named theorem getters.
When a dependency is unavailable, leave the target unavailable; never insert
placeholder theorems or assume the desired mathematical fact. A conditional
assembly theorem can test the final consumer before the missing theorem exists,
provided its premise remains explicit. Check that consumer independently.

The Jordan example has a complete [argument](jordan/GridArgument.md), an
[integration spine](jordan/grid-integration.c), and a small obligation DAG:

```sh
make -j2 prover/prove-topology
python3 tools/proof-plan.py prover/jordan/grid-plan.json
python3 tools/proof-plan.py prover/jordan/grid-plan.json --report build/my-checked-run
```

The ledger contains a target and nodes with a contract link, dependencies, and
an optional theorem name. It rejects cycles, orphan obligations, missing contract
links, unknown theorem names, and manually supplied proof statuses. Availability
comes from the current prover's `--list`, which can differ from a source callback
index when an integration builder is gated on missing dependencies. Rebuild before
using that status. Reports add historical check observations, with a warning when
their prover binary differs; the ledger is never proof input and does not check
certificates itself.

Choose the next milestone by a consumer obligation, not a helper count. For grid
Jordan, the completed assembly used common boundary labels and global
reachability to prove one exact upper-bound theorem, with the case connecting
the exterior to those labels explicit. New local lemmas must
advance one of those contracts. Completion means independently checking the
unchanged target, not filling the ledger with implemented callbacks.

## Find an existing theorem or helper

The source index requires no build and reads the current files on every run:

```sh
python3 tools/proof-search.py finite minimum --family topology --kind theorem
python3 tools/proof-search.py --show finite-sequence-minimum --kind theorem
python3 tools/proof-search.py --show topology_finite_label_value
python3 tools/proof-search.py --uses finite-sequence-minimum --kind theorem
```

Results link challenge statements to registered proof callbacks, and helpers to
implementations and header declarations. Helper visibility distinguishes public
headers, internal headers, module-local functions, and external functions without
header declarations (`unpublished`). Use `--visibility internal`, `--family`,
`--kind`, or `--limit 0` to narrow or expand a search; `--json` supports other tools.
`--show` displays bounded source excerpts and direct named prerequisites.

This is a source-navigation aid, not a C compiler or proof verifier. It recognizes
our registration and proof macros, direct dispatch callbacks, and literal or
local string-array prerequisite names. It does not infer arbitrary computed
names or a complete transitive dependency graph. “Callback registered” does not
mean the theorem was checked; “no direct callback found” does not prove it is
unavailable. Use `rg` for conventions outside the index and the independent
checker for acceptance. Incomplete source constructs are skipped with warnings,
so other entries remain searchable while editing.

Jordan statement builders compile in separate [topic modules](../definitions/jordan/README.md).
Their central catalogue preserves challenge order without recompiling all bodies
when one statement changes.

## A short development loop

```sh
# Fast checked continuation from an existing theory:
python3 tools/proof-dev.py cardinals sequence-changes-zero --state path/to/theory.umd
# Before declaring a milestone done:
python3 tools/proof-dev.py cardinals sequence-changes-zero --mode verify
# A bounded diagnostic run with the selected proof family at -O0:
python3 tools/proof-dev.py cardinals sequence-changes-zero --debug --profile
```

Run from any directory. User-supplied paths are relative to the calling directory;
commands execute at the repository root. `--output` must name a new directory.
`--timeout` bounds each command and kills its process group on timeout. A failed
run retains logs and a `status: failed` report. `--no-build` uses existing binaries
and makes no claim about their compiler flags. Debug mode uses `-O0 -g3` for
the selected proof family's units; the kernel and
general proving libraries remain at `-O2 -g`. Make tracks compiler, preprocessor,
and compilation flags. An unchanged run does not compile or relink; switching
back to normal mode rebuilds only that family's objects and affected programs.
The first build after introducing flag tracking rebuilds older objects once.

The equivalent direct build is:

```sh
make -j2 PROOF_DEBUG=topology prover/prove-topology
```

Plain `make` restores optimized mode. `PROOF_DEBUG` accepts the same family names as this runner; multiple
space-separated families are supported. `CFLAGS` still controls base compilation
and `PROOF_DEBUG_CFLAGS` controls selected debug objects. The stamp mechanism
tracks object compilation options, not linker-only flag changes. Unchanged
stamps retain their timestamps; `make -n` cannot predict that comparison and may
show compilations that an actual build will skip.

`quick` still independently checks the certificate and saves the result. It
skips only the extra fresh/reuse runs. `verify` performs all three. Later
challenges in one invocation extend the previous result. For mixed families,
start a new invocation using the preceding report's `final_state`.

Reports contain input and binary SHA-256 hashes, exact commands, logs, wall and
child CPU time per command, generated/exported steps, and certificate bytes.
Build reports also record base and proof-family compiler flags, even when
compilation was skipped. Continuation cost includes any missing prerequisites:
it is not automatically an exclusive mathematical cost. Fresh cost includes library preparation.
Compare runs with the same input state and options. Use `--profile` to identify
where preparation and applications occur, and report that attribution explicitly.
No run status substitutes for checking a whole mathematical dependency chain.

With `--profile`, each result also contains a `profile` array in `report.json`:
name, call count, inclusive and exclusive generated steps, and kernel operation
counts. The runner verifies that exclusive costs sum to the generated total.
Inclusive costs overlap and recursive scopes can count an operation more than
once; never sum them or interpret them as exported proof costs. Named phase
scopes around prerequisite preparation and mathematical applications make that
distinction reviewable without repeatedly parsing raw logs.

## Compare runs and attribute prerequisite costs

```sh
python3 tools/proof-dev.py topology some-challenge --state theory.umd --profile --output build/before
# Edit the proof, then repeat from the same theory.umd:
python3 tools/proof-dev.py topology some-challenge --state theory.umd --profile --output build/after
python3 tools/proof-dev.py compare build/before build/after
python3 tools/proof-dev.py compare build/before build/after --json
```

Comparison matches challenge names and continuation/fresh/reuse modes. It reports
exported steps, generated calls, certificate bytes, prover CPU/wall time, changes
in named-lemma costs, and the largest profile-phase changes. `--limit N` controls
the number of changed rows displayed; `--limit 0` shows all. JSON retains all rows.
It warns about different input hashes, proof options, unsuccessful verification,
unknown or different compiler flags, and missing runs. Changed program hashes
are expected when comparing implementations. Timing is a single observation,
including export and optional state saving but excluding build and checking;
comparisons do not control machine differences or CPU load. Older schema-1
reports remain readable, with warnings for unrecorded options.

With `--profile`, the runner also records `named_costs`:

- **preparation**: generated calls owned by other named lemma builders, including
  shared library recipe derivation before its statement is registered;
- **target**: calls owned by the selected challenge builder, excluding nested
  named builds;
- **outside**: calls outside any named build, including final proof emission and
  any setup or definition construction performed before entering a getter.

These three counts partition generated calls exactly. Each lemma records its
stable metadata key, build count, successful retrievals from state, successful
reuse in this run, inclusive cost, and own cost excluding nested named builds.
The runner prints the largest preparation costs; `report.json` retains all rows.
Retrieval counts are accesses, not distinct proofs or an inventory of unused
input theorems; discovery probes through `lemma_find` count when successful.
The same key can be both built and subsequently reused. Inclusive costs overlap
and must not be summed; own costs can be summed.

This is a boundary-based accounting, not an automatic classification of every
helper as mathematics or preparation. Unnamed lazy helper preparation stays with
its enclosing builder, and context/definition setup before a nested getter stays
with the caller. Use ordinary profile phases to inspect that remaining work.
In particular, the target count is not a prediction of running the challenge
with every prerequisite already loaded. There is no per-lemma exported-step
claim: export shares dependencies and prunes unused steps across these boundaries.
Instrumentation is disabled without `--profile` and neither generates nor retains
kernel theorems. The input/proof hashes let you check that profiling preserved the
certificate.

## Definition expressions in C

The expression macros in `definitions/number-expressions.h` use compound
literals with block lifetime. Do not assign a pointer to a macro expression
inside an `if` block and use it after leaving the block. Evaluate `E(...)` in
the same block, or construct the expression in the enclosing scope. Compiler
`-Wdangling-pointer` warnings can expose this; a small definition builder can
otherwise crash before proof diagnostics are involved.

## Theorem shapes

The kernel stores `{out,f,x,y}`, meaning `out = f x y`. In prover code the most
common views are:

| View | Stored shape | Use |
|---|---|---|
| Kernel equation | `{left,right,X,Y}` | Direct equality rewriting |
| Closed proposition | `{true,formula,X,Y}` | Introduce a proven fact under a guard |
| Guarded proposition | `{true,Impl,guard,claim}` | Explicit assumptions |
| Guarded equality | `{true,Impl,guard,eq(a,b)}` | Rewrite with a conditional equality |

`eq(a,b)` is a Boolean-valued symbol, not a kernel equation. `eq_introduce` and
`eq_eliminate` connect the two using proved equality laws. `proof_equation(t)`
converts an application-shaped theorem to equation form. For example:

```c
Theorem fact = proof_equation(eq_reflexive(a));
Theorem guarded = logic_from_truth(condition, fact);
```

`logic_from_truth` expects a closed proposition, not `{true,Eq,a,b}`.
`logic_apply` expects matching guards and exactly matching antecedents.
`logic_rewrite` expects a kernel equation whose left endpoint is the claim.
It does not search for a subterm. `logic_eq_rewrite` consumes a guarded equality.

New code can use the optional checked views in `logic/proof-view.h`:

```c
ProofEquation equation = proof_equation_view(proof_refl(a));
ProofGuardedEquality under = proof_guarded_from_equation(condition, equation);
ProofFact fact = proof_fact_from_application(eq_reflexive(a));
ProofGuarded result = proof_guarded_from_fact(condition, fact);
```

Views are small C structs with distinct types, preventing accidental interchange
at typed helper boundaries. Constructors validate shape; they do not normalize,
search, reserve slots, or grant proof authority. C can still bypass them, so they
are development aids, not a new trust boundary. `.theorem` interoperates with
existing APIs. Views retain no theorem beyond its original scratch lifetime.

## Matching and failure diagnostics

`fol_align_conclusion(proof, target)` and `fol_align_guard(proof, target)`
validate a guarded theorem and return it unchanged when its node already matches.
Otherwise they derive a kernel equation using `fol_equal`, respecting active
folds and budgets, and rewrite just that argument. They do not weaken guards or
search for arbitrary Boolean equivalences. Use `logic_weaken` explicitly when
that is the mathematical step you intend.

`fol_rewrite(proof, equation)` and `fol_rewrite_reverse(proof, equation)` align
the conclusion to the appropriate endpoint of `{left,right,X,Y}` before the
ordinary guarded rewrite. They accept kernel equations, not guarded object `eq`
facts. Intermediate conversions are scratch-scoped; matching nodes add no
alignment steps. `topology_matched` delegates to the shared conclusion helper.
For case splits, align each branch's conclusion and, only if definitionally
equal, its guard explicitly before `logic_or_cases`. An arbitrary pair
reconstruction is still invalid; these APIs must not hide missing hypotheses.

For new application interfaces, prefer `fol_align_conclusion_bounded`,
`fol_apply_bounded` and `fol_eq_rewrite_bounded`. They use only `fol_match_with`,
with 256 matching visits by default (`NULL` options), and never retry via
`fol_equal`. Supply `FolMatchOptions` for explicit opaque boundaries or another
visit allowance. Application/rewrite requires identical guards; weaken them
explicitly beforehand. A mismatch stops with the endpoints and allowance. This
bounds matching visits, not generated kernel calls or lazy prerequisite cost.
Exact alignment returns the existing theorem without scratch work. The older
alignment APIs remain available for deliberate broader conversion.

`topology/coordinate-view.h` provides lazy mathematical views for next-coordinate
facts and coordinate walks. For example:

```c
NextCoordinateView interval = topology_next_coordinate_view(span, grid, adjacent);
Theorem member = topology_next_member(&interval, COORDINATE_LOWER);
Theorem order = topology_next_strict(&interval);
```

The views hide conjunction layouts, share intermediate extractions, and cache
requested fields. Walk getters provide natural length, normalized endpoint
values, and indexed adjacency; specialization installs its own local folds.
They are for use inside the usual prepared topology prover. Keep a view within
one scratch lifetime and one definition state: it owns no reserved theorem slots
and cannot survive a scratch reset. Do not request fields speculatively. Test the
field meanings, zero-work repeated access and rejection cases with
`make check-coordinate-views`.

A structural match is not mathematical equality. When a shape differs, first
check whether you selected the wrong premise, orientation, or binder depth.
Only then use `fol_equal(left,right)` for a supported definitional conversion.
Chain that kernel equation explicitly. Do not respond to every mismatch by
fully unfolding the definitions or increasing the search budget.

Guarded application/rewrite, implication composition, and failed FOL matching print bounded diagnostic
terms with raw IDs, escaped names, and a structural difference path such as
`root.x.y`. FOL failures also show up to 16 active fold IDs and binder masks.
The differing subterms are printed separately with bounded depth and size, so
the significant difference is visible even when the outer terms are truncated.
The path is the first difference in the bounded structural walk, not proof of
inequality or necessarily the semantic cause. Output has fixed depth/node/name
limits and does not traverse or print the entire developed theory.
For a failed raw kernel substitution in a recorder-linked executable, set
`MICROMATH_FAILED_RULE_INPUTS=1` to print its four input theorem bodies. On Linux
this also prints at most 20 native stack frames; use `addr2line` with the binary
and reported offsets when symbol names are absent. This diagnostic only runs on
failure, changes no proof operations, and is useful when debugger attachment is
unavailable. It does not diagnose calls that bypass the recorder wrappers.
Named builders also appear in profile diagnostics (at most twelve outer/inner
entries), even when no manual phase scope is active. Start there to locate the
consumer before inspecting low-level substitutions. For a reproducible failure,
use the runner's printed `proof-dev.py retry DIR` command; checked cross-family
prerequisites can be supplied with `--prepare FAMILY:CHALLENGE`. See
[preparation and retry commands](../tools/README.md#preparing-and-retrying-one-proof).
With `--profile`, diagnostics also show up to 16 active proof scopes and their
inclusive kernel-call counts so far. Deep stacks retain the outermost and
innermost eight scopes; names are escaped and bounded. This is a read-only
snapshot, not a completed cost report. Use `proof_profile_enter/leave` or
`PROFILE_STATIC_PROOF` for meaningful mathematical phase names. The profiler
supports 4,096 distinct labels; a capacity error reports rows, depth and the
label being entered instead of a generic failure.

Use optional local budgets when investigating unexpected expansion:

```sh
MICROMATH_FOL_STEP_LIMIT=100000 MICROMATH_FOL_UNFOLD_LIMIT=10000 \
  python3 tools/proof-dev.py topology grid-vertex-neighbors --state theory.umd --profile
```

Each public `fol_equal`, `fol_match`, `fol_compose`, `fol_value`, `fol_evaluate`,
and `fol_evaluate_using` call gets its own inclusive scope. Limits are decimal
nonnegative integers; zero or unset disables a limit. The step limit requires
active proof recording. Nested work and lazy prerequisite construction count,
so a sensible continuation limit may be too small for a fresh foundation build.
Limits are read once per prover process and recorded in the runner's
`proof_options`. No limits apply by default.

For another local operation, use `TheoryBudget` from `core/theory.h`:

```c
TheoryBudget budget;
theory_budget_begin(&budget, "local coordinate conversion", left, right,
                    100000, 10000);
Theorem result = fol_equal(left, right);
theory_budget_end(&budget);
```

Close scopes in LIFO order. The completed scope retains its `steps` and
`unfolds` counters. Unfoldings mean uncached recursive definition substitutions
and explicit `proof_expand_once` requests, including anonymous definitions;
they are not distinct symbols or all possible FOL search visits. This count
works without recording; kernel calls come from the export wrapper. Matching's
existing search fuel remains a separate bound.

Exhaustion terminates generation, printing the scope label, counts, bounded
terms, the last eight unfolded symbols, and active profile scopes when enabled.
It does not return a theorem, retry without a limit, or roll back the process.
A kernel-call limit is detected after the first successful call exceeding it;
an unfolding limit stops before expanding the excess definition. Partial proof
files from a failed run are not completed certificates. Inspect the missing fold
or conversion before raising a limit. Successful guarded runs produce the same
kernel certificate as unguarded runs.

Typical causes:

- **Wrong theorem shape:** use the explicit equation/application conversion.
- **Projection aliases:** bare `p0` and an explicit `p0 X X` may have different
  nodes. Use a proved conversion; do not equate IDs by fiat.
- **Named versus expanded rounding:** `fol_evaluate` may return inline `ite`
  rounding. Bridge it with `ite_round_definition(value)` rather than assume the
  named `roundBool` node matches. Rounding cannot be removed for arbitrary values.
- **Unexpected expansion:** inspect fold scopes. A named operation appearing in
  a definition is not necessarily registered as folded for the current proof.
- **Binder mismatch:** check the rebased body, not just the apparent printed name.

## Context and folding

`fol_value(x,body)` proves object evaluation `let(x,body) = value`.
`fol_evaluate(x,body)` proves rounded proposition evaluation. Choose deliberately.
`fol_object_congruence` transports equality through an object body;
`fol_predicate_congruence` uses the predicate's rounded interpretation.

Under another binder, free object data is lifted. A predicate body that itself
binds an argument must instead be rebased while preserving that argument; see
`ctx_comp(body, ctx_keep(context.Tail))` in `sets/parity.inc`'s selected-prefix
step. Replacing this with an ordinary lift changes its meaning.

Use `fol_fold_begin` for ordinary defined operations and
`fol_fold_binder_begin` with the correct argument mask for binder operations.
These registrations cause context laws to be proved and cached; they are not
assumptions. Load dependencies before opening local scopes, and close scopes in
reverse order. `fol_prove_unary` proves an arity law when required.

For temporary template vocabulary (rather than context transport), use
`ProofConstructorScope` with `proof_constructors_begin/end`. It restores only
constructor registrations added in that scope and does not release theorems.
Scopes nest in LIFO order, with or without recipe sharing; preexisting registrations
survive. Compilers that fold anonymous branch bodies must use this boundary:
an anonymous body can coincide with a later recipe's formal tuple selector,
so leaving it registered can change that recipe's substitution endpoints.
The structural compiler and its semantic edge queries exercise this case;
`test-proof-recipes` checks nested restoration and replay afterward.

`fol_operators_begin/end` also preserves the declared template constructors when
recipe sharing is disabled, using a temporary constructor scope. Thus raw tests
can disable sharing without implicitly requesting full definition expansion.
Arity laws still require proofs; prepare constant laws for fixed numeral data
before specializing a theorem containing them.

When a raw-representation recipe must be derived beneath its named interface,
`fol_unfold_begin` temporarily permits expansion of that one operator. End it
with `fol_fold_end` to restore the enclosing fold. Use a narrow scope and an
explicit checked bridge back to the named interface; do not disable unrelated
folds. `graph_value_derive` is an example: first-use image-graph lemmas must not
accidentally evaluate their raw graph back into a folded `functionGraph`.
Test first use before priming those raw recipes, as well as saved-state reuse.

For defined operations involving binders/choice, use the binder-aware
`fol_ite_argument` rather than expecting the primitive structural
`ite_congruence` fallback to handle every definition. Keep complex operations
folded when transporting through them. Reuse their proved context laws.

## Scratch space and reusable facts

Copy `ThmBody` values before kernel calls that might reallocate storage. Do not
retain `get_thm()` pointers across those calls. Scratch marks are lifetime
markers, not theorem-slot indices. Return a temporary with the scratch-return
helper; reserve/retain only results that need to survive the scope.

Released scratch slots are immediately available for reuse, including gaps in
loaded snapshots; resetting a scope does not merely mark facts for export
pruning. Use an inner scope when a large helper has finished, returning just its
needed results with `theory_scratch_return[_many]`. A saved dump clears unreserved
facts and trims trailing empty slots. Reusing an interior hole does not itself
shrink the dump's last occupied slot; no slot renumbering is necessary.
Definitions are separate persistent objects: ordinary scratch reset does not
collect their defining equations. Do not confuse retained term definitions with
temporary derivations or with files left from earlier runs. File retention is
described in [the tool guide](../tools/README.md).

At audited proof boundaries, `theory_collect_definitions` can reclaim unused
definitions. Register every symbol held only in C with `theory_roots`; retained
kernel theorems already protect their terms. The opt-in
`theory_collect_temporary_definitions` additionally reclaims constant/unary
metadata when those laws have no owner outside the unreachable definition.
Retain borrowed arity theorems across this boundary, and remove dead entries
from host-side syntax indexes afterward. Imported definitions and externally
retained laws remain protected. Rebuilding a collected body creates a fresh
symbol with a recorded kernel definition, never an unchecked restoration.
Do not enable this globally without auditing every active client's symbol
ownership. The 4CT standalone evaluator provides a tested example.

Name reusable mathematical lemmas in the lemma store; use bounded caches and
recipes for temporary applications. Do not retain every intermediate equality.
Saved-theory tests must verify both loading a lemma and deriving it when absent.
Do not use `_set_thm` to assert a proof obligation.

## Mathematical organization and cost

Write the full mathematical argument before implementing a long chain of local
lemmas. Specify the exact interfaces needed downstream, including normalization,
rounding, and index endpoints. Record genuinely unfinished obligations in the
current plan; never disguise them as axioms or treat placeholders as proved.

Prefer existing structural laws to elementwise reproving. For example,
`set_select_insert` follows from indexed-union insertion and conditional
singletons. Factor a shared Boolean condition before sending a large expression
to `boolean_equation`; supply the actual opaque atoms. Retrieve a reusable
Boolean schema once when it will be instantiated repeatedly.

Maintain one current plan, short landing pages, and machine-readable run results.
Archive history rather than duplicate it in current documents. Report certificate
validity separately from performance thresholds and full-suite coverage.

## Remaining tooling work

The typed views remain opt-in. Older topology implementation includes still form
a large translation unit; the active Jordan modules now compile independently
using the private interface below. Further separation can follow actual work
on those older areas, without another all-at-once refactor.


## Separate compilation of topology proofs

`prover/topology/internal.h` declares the private shared proof helpers and the
current definition state. `support.c` implements the elementary matching,
rewriting, and theorem-instantiation helpers. The loader scopes and restores
the current state across nested theorem requests, as before.

The active finite-chain/crossing/parity modules in `prover/jordan/` are `.c`
files, each with a private theorem implementation and a small derivation lookup.
The loader calls those lookups; adding a theorem to an existing module does not
require changing the loader. Keep module-local helpers `static`. Shared helpers
use a `topology_` prefix and belong in the private header, not the public theory
API. The older `.inc` modules still share the aggregate compilation unit and can
be separated incrementally along the same boundary.

When adding a new compiled topology module, list it in `PROOF_UNITS_topology` in
`tools/build-flags.mk`; this controls both linking and family debug flags. Add
its derivation lookup to the loader and private header if it supplies challenges.
Then use fresh/continuation/reuse verification and compare the certificate with
the preceding implementation when making a purely organizational change.


### Structural bridge interface lessons

The walk/edge-family bridge is an example of mixing representations without
rebuilding their foundations; see [Jordan edge interfaces](jordan/EdgeSets.md).
Two interface details from its fresh regressions are worth preserving:

- Load cardinal/recursion prerequisites **before** a consumer installs fold
  scopes. A theorem which succeeds from a developed state can otherwise fail
  when its prerequisite must actually be constructed.
- `proof_as_application` requires the exact application endpoint. Its diagnostic
  now prints the expected/actual terms and their first structural mismatch.
  If an opened definition uses an expanded view and a loaded theorem uses a
  named constructor, prove the small endpoint conversion explicitly before
  applying it. Do not rely on preparation order to choose that view for you.

For set-derived operators, use object/context congruence where direct ite
congruence is unavailable. A named operation is not automatically an atomic
function with a direct ite law. `fol_evaluate` already handles the raw rounded
form returned by select membership; adding a conversion for a different
roundBool view can create an unnecessary mismatch.


### Groups of named expression operators

`FolOperator` in `prover/logic/fol.h` groups the operation, binder mask, and
optional arity preparation. For example:

```c
FolOperator ops[] = {{range, 0, 1}, {walkEdges, 2, -1}, {star, 0, -1}};
FolFold folds[3];
fol_operators_begin(folds, 3, ops);
/* Local proof: named bodies survive evaluation. */
fol_operators_end(folds, 3);
```

The helper validates descriptors, proves the requested unary/constant laws,
then registers constructors and opens the folds. Arity `-1` requests no extra
preparation, `0` proves constant independence, `1` proves unary independence,
and `2` needs no restriction. Binder masks are the existing two-bit convention.
These are proof-side requests, not trusted declarations: an incorrect unary
claim fails its proof. Context laws are still proved and cached on demand.
The descriptor array is not retained. The fold storage must remain live until
end; normal nesting rules apply. Mathematical dependencies still belong before
the group, not inside it. The bridge's PathScopes now uses this interface.

`fol_as_application_bounded(equation,f,x,y,options)` is the exact application
boundary for a kernel equation whose right side may use an expanded view.
It matches that endpoint with `f(x,y)` using the bounded matcher and then calls
`proof_as_application`. It preserves the left endpoint, never weakens guards,
and never falls back to broad normalization. The universe-next helper uses it
for its named/expanded `funImage` condition. Nonconvertible endpoints fail.
Tests exercise grouped unary/binder evaluation, scope restoration, and rejection
of invalid arity, invalid masks and unrelated application endpoints.
