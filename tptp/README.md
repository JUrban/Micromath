# TPTP challenges and first-order proofs

Translate a Vampire refutation through Isinglass into a Micromath proof:

```sh
make build-axioms tptp/build-challenge tptp/prove-ir check-solution
mkdir -p build/tptp
./build-axioms --fragment quantifiers build/tptp/axioms.umd
input=tptp/examples/local/equality.p
./tptp/build-challenge build/tptp/axioms.umd "$input" build/tptp/challenge.umd
/vampire/build/vampire --proof tptp \
    --newcnf off --avatar on --include tptp/examples -t 15 "$input" \
    > build/tptp/proof.tstp
swipl -q -s tptp/export-ir.pl -- /isinglass \
    < build/tptp/proof.tstp > build/tptp/proof.mir
./tptp/prove-ir build/tptp/challenge.umd build/tptp/proof.mir build/tptp/solution.ump
./check-solution build/tptp/challenge.umd build/tptp/solution.ump
```

The final command prints `challenge proven`. Change the two external paths to
match your Vampire and [Isinglass](https://github.com/MichaelRawson/isinglass)
installations. The adapter needs SWI-Prolog. The C translator and the standalone
checker do not need either external prover. All commands should succeed before
continuing to the next one.

`tptp/prove-ir` accepts the **original challenge dump**, performs preprocessing,
and exports a complete certificate checked against that dump. It does not take
the intermediate `prepared.umd` below. Preparation and replay costs are
reported separately; replay includes newly built helper lemmas, whose cost is
also reported. `--costs` adds the generated kernel-step count for each IR step
and separates shared library construction from problem-specific symbol laws,
model construction, formula transformation, and CNF extraction. Its
`Problem work excluding library` total includes all problem-specific preparation
and replay. Recipe builds are counted exclusively, so nested builds are not
charged twice.
The certificate count measures the final exported proof after sharing and
removing unused derivations.

The translator handles untyped CNF resolution, factoring, equality rewriting,
and an initial FOF path: quantified input formulas, universal elimination,
Boolean clausification, negated conjectures, and choice-defined Skolem constants
and functions. For example, set `input=tptp/examples/local/skolem-pair.p` above
for a two-parameter Skolem function. Adjacent identical quantifiers use one
balanced tuple binder, as in the challenge encoding.

It interprets Isinglass proof terms; Vampire inference labels grant no
assumptions. The bundled Dreadbury (`PUZ001+1`) and Pelletier 52 (`SYN075+1`)
FOF proofs now pass end to end. Replay supports partial applications of packed
quantifier blocks, successive dependent Skolems, negative-universal Skolem
definitions, and first-class universally closed clauses. Equality rewriting
through a choice-defined function uses a proved and cached congruence lemma.
Rewrite motives may also contain Boolean connectives and quantifiers. Global
equalities use kernel congruence under binders; locally assumed equalities use
derived quantifier extensionality. Both paths share repeated motive subtrees.
Ordinary function/predicate definitions reuse existing term nodes where their
variable layouts match, and remain folded otherwise. Support and instance
caches avoid repeating variable-independence checks.
AVATAR replay supports ground and universally quantified components, mixed
first-order clauses with split assumptions, and Isinglass's propositional
refutation terms. Typed proofs and unimplemented IR shapes still fail
explicitly. Passing this corpus does not establish coverage of every possible
Vampire/Isinglass FOF proof. See [IR.md](IR.md) and the
[proof-form coverage audit](Coverage.md) for the supported forms and remaining restrictions.

```sh
make check-tptp-ir
```

This test uses saved `.mir` fixtures, so it needs no Vampire or Prolog installation.
It independently checks CNF, FOF, ordinary-definition, and AVATAR certificates,
including sharing tests, and rejects altered inputs. It is also part of
`make check`. The fixtures came from the tool revisions recorded
under the compatibility probe below; the original problem files remain the
source of the challenges.

For changes to the translator, see the
[implementation boundaries and ownership contracts](IR.md#implementation-boundaries).
The [translator quality audit](audit-translator-quality-2026-11-09.json)
records the phase, ownership and preprocessing-interface cleanup, validated
with `make check` and independent checking of all 11,146 saved translations.
The subsequent [replay structure audit](audit-replay-structure-2026-11-09.json)
records the explicit replay context, responsibility-based modules, immutable
caller options, and raw/optimized cost comparisons on expensive proofs.

The default replay uses the same signed meet representation as SAT/LRAT:
`M = and(M,A)` for a positive fact and `M = diff(M,A)` for a negative one,
where `diff(M,A) = M && !A`. Fully applied clause calls are refuted directly
through their balanced disjunction trees. They do not construct an implication
chain and convert it back at every step. Equality transport also consumes meet
facts, with reusable congruence lemmas prepared in that form.

For AVATAR, each split atom denotes the **closed** component, for example
`s(Y) = all(x. P(x,Y))`. The same node is used by the propositional proof.
First-order reasoning instantiates its clause only when needed. On the
clause-assumption path, under split assumptions `s1,...,sk`, the stored judgement uses
`M = C && s1 && ... && sk`; this is ordinary assumption handling, and does not
change `toU` or the projected source functions. A contradiction
under these assumptions gives a propositional conflict under C. In particular,
`all(x. !P(x))` and `!all(x. P(x))` are not identified.

Assumption sets and their projection/subset proofs are shared. Mixed clauses
retain only their ordinary literals under the corresponding assumption set;
all-split clauses remain propositional. The original full clause is recovered
on demand if a proof uses it as a first-class continuation. The translator
reports component-definition, first-order/bridge, and propositional replay
costs separately. These AVATAR subtotals are part of the overall replay count;
input import and non-AVATAR preprocessing steps account for the rest.

Try `local/avatar.p`, `local/avatar-nonground.p`, or `local/avatar-pair.p` in
the command above. The last example has a two-variable, two-literal component
and a first-order inference combining two split assumptions. Saved AVATAR
proofs of Dreadbury, in both CNF and FOF, are also tested.

The default `--avatar=auto` plans each first-order conflict before generating
proofs. The current interpretation is independent of the challenge guard;
stronger guards no longer enable unconditional unit-equality transport. The
planner therefore selects ordinary clause assumptions and avoids extra-model
preparation. Explicitly forced modes remain available for comparison.

`--avatar=clause` forces ordinary clause assumptions; `--avatar=guard` forces
the stronger-guard path at every eligible conflict. These switches are useful
for comparison. `--costs` reports the selected route and actual entry,
discharge, and total proof steps separately for each conflict.

The planner in `avatar-plan.c` is a heuristic, not an optimality guarantee.
It counts distinct rewrite transports and their dependent term nodes, direct
imports, split literals, component closures, and object applications in the
input formulas. In particular, it accounts for additional source-preprocessing
work; a replay-only saving need not be a full-pipeline saving. Its estimates
are scheduling information only: both routes generate ordinary checked kernel
proofs. It neither tries both proofs nor discards a speculative proof trace.

Both routes share a proof-local transport DAG. Keys include the equality's
complete statement, model and context, motive, and actual free-variable
bindings; reused hypothesis names or theorem slots cannot cause a false hit.
Unaffected subexpressions stay folded. Entries are released at the end of the
Isinglass step. Component bridges are kept in meet form, with their reverse
direction prepared once, instead of repeatedly converting implications.

`tptp/prove-ir --extra-assumptions` enables a persistent parameterized
interpretation. Model data is `((objects, extraAssump), functions)`. From the
start, the guard is the full negated challenge at these object/function data,
conjoined with `roundBool(extraAssump)`. This is the proof antecedent only.
Projected symbols ignore the extra slot and do not have a challenge-dependent
fallback; function outputs are explicitly projected through `toU`.

For controlled comparisons, the option also accepts a mode:

* `--extra-assumptions=passive`: keep the extra parameter free throughout
  replay, use the original conditional AVATAR reasoning, and specialize it only
  after the final contradiction. Split atoms use that same parameterized model.
* `--extra-assumptions=baseline`: fix split atoms at `extraAssump = true` and
  prove agreement with the current model, but do not restrict conflict models.
  This is a diagnostic mode isolating agreement from conflict restriction.
* `--extra-assumptions=restricted` (also plain `--extra-assumptions`): use
  baseline split atoms and restrict the extra parameter at conflict entry.

The mode is chosen before building the model; individual rewrites never switch
representations. Historical measurements with the earlier guard-dependent
interpretation were:

| Replay mode | Quantified AVATAR fixture | FOF Dreadbury with AVATAR |
|---|---:|---:|
| Original model | 11,993 | 51,116 |
| Passive extra parameter | 11,999 | 51,394 |
| Baseline atoms, no conflict restrictions | 18,232 | 58,728 |
| Restricted conflicts | 31,674 | 62,433 |

These counts include helpers built during replay, but exclude preparation.
These historical counts include the former parameter-body representation
proofs. Current replay uses direct, shared model-agreement proofs instead.

In restricted mode, there are only two places where the extra slot is specialized:

* At an AVATAR split boundary, closed split atoms are defined at the baseline
  `extraAssump = true`. Their equivalence to the current component is proved
  once. A first-order conflict is replayed with `extraAssump = m && e`, where
  `m` is the conjunction of its signed split assumptions and `e` remains free.
  Required input facts are instantiated at entry to that conflict.
* After deriving a contradiction, `e = true` discharges the conflict to a
  clause over the baseline split atoms. The final contradiction similarly
  specializes the remaining extra slot to prove the original challenge.

The model update is a shared defined operation

```
U(e,Y) = ((p0(p0(Y)),e),p1(Y))
```

with prepared, kernel-proved projection and overwrite laws, including
`U(a,U(b,Y)) = U(a,Y)`. A formula keeps its original-Y template; a branch
uses one immutable substitution `Y := U(m && e,Y)`. Compilation, imported
facts, and operator expansion use the same memoized substitution DAG. Object
arguments are substituted simultaneously, so their data is not updated twice.
Function input/output laws and component bridges are instantiated on demand.
There is no subsequent proof to align independently rebuilt branch formulas.

`model-substitution.c` retains both term and theorem instances until the
branch ends. The growing hash tables key terms by (source, object arguments)
and theorems by their full statement, not by reusable theorem-slot numbers.
Closed-literal independence proofs are also shared across branches.
Repeated requests generate zero kernel steps. Named conjunction masks are
expanded once before use; a normal-form check prevents silently changing an
already cached interpretation. The baseline substitution is shared across
components and conflicts. Once a contradiction has been specialized back to
that baseline, the existing signed Boolean lemma discharges it directly.

In the earlier guard-dependent implementation, conflict-entry work for the
quantified fixture fell from 5,195 to 3,229
steps and discharge from 1,824 to 559. For Dreadbury these fell from 2,682 to
1,527 and from 1,453 to 386. `--costs` also reports the checked substitutions
inside replay; that counter overlaps entry and ordinary proof work and must
not be added to them. Initial component representation is still structural,
not constant-cost; only reuse of an existing instance is free.

Ordinary rewrites and clause applications do not specialize the extra slot or
change the projected symbols. Unit equalities remain conditional on their
actual antecedent, including units known under the full model guard. The
common-fallback shortcut to exact equality is unavailable with this
interpretation. Conditional congruence lemmas and the proof-local transport DAG
still share repeated work. No axioms are added.

At a split definition, shared operator-agreement lemmas compare the baseline
and current component directly. Projected functions ignore the extra slot,
so no abstraction of the challenge into a parameterized context body is
needed. `--conditional-rewrites` remains a diagnostic switch; both paths now
use conditional rewriting for ordinary projected objects.

Dependency imports touch only referenced facts, with repeated references
deduplicated, rather than copying the whole proof table for each conflict.

The replay interpretation does not contain the source guard. Its context laws
therefore do not reopen unused source formulas. Standalone reusable
`tptp/preprocess` retains the older guard-dependent interpretation because it
also exports unconditional positive-unit facts.

`Equality rewriting` reports native rewrites, equality-cache reuse, fallback
lemma preparation and unit-equality discharge in either mode. `Model boundaries`
reports persistent conflict entry and contradiction discharge separately.
These are subtotals of replay, not additional steps. Component-definition
costs are included in the existing AVATAR definition counter. `Parameter
transport` reports the older parameter-body path (zero in current replay).
Tests increase component count and body size to check reuse of model-agreement
lemmas. `Model agreement` counts comparison lemmas and applications; component
transport no longer builds those lemmas. Increasing the rewrite count does
not increase the number of model entries; the tests check that invariant.

Run the quick comparison with `python3 tptp/test-extra-model.py`. For increasing
rewrite depths/counts, distinct equality chains, and saved CNF/FOF/AVATAR proofs:

```sh
python3 tptp/test-extra-model.py --stress --fixtures --report build/tptp/extra-model.json
```

Add `--isolate-boundaries` to also measure passive and baseline-only models.
Every mode's certificates are checked independently. Repeated forward/backward
chains also measure generation reuse, but certificate pruning can eliminate
their intermediate rewrites; use the distinct-equality cases to compare
certificate sizes.

The implication replay backend has been removed. To record current measurements:

```sh
python3 tptp/test-ir.py --report build/tptp/replay.json
python3 tptp/test-avatar.py --report build/tptp/avatar.json
```

The following historical comparison motivated removing that backend. Counts include replay's newly prepared lemmas. Each certificate
was checked independently against the same original challenge. The common
preprocessing cost is unchanged.

| CNF problem | Implication replay | Signed replay | Reduction | Exported steps, before → after | Bytes, before → after |
| --- | ---: | ---: | ---: | ---: | ---: |
| resolution | 3,531 | 2,390 | 32.3% | 43,060 → 42,785 | 403,883 → 401,242 |
| factoring | 4,700 | 2,324 | 50.6% | 42,062 → 40,774 | 388,883 → 376,669 |
| equality | 7,894 | 5,593 | 29.1% | 16,121 → 15,078 | 147,795 → 138,078 |
| PUZ001-1 | 25,395 | 11,168 | 56.0% | 138,277 → 134,514 | 1,331,788 → 1,292,669 |
| SYN075-1 | 43,805 | 18,822 | 57.0% | 177,847 → 167,545 | 1,736,394 → 1,630,164 |
| BOO003-4 | 17,663 | 11,119 | 37.0% | 139,220 → 133,391 | 1,338,813 → 1,279,155 |

Preparation is 122,441 / 125,447 / 33,959 / 382,174 / 840,080 / 677,033
steps respectively. This dominates the complete proof on these examples, so
certificate reductions are smaller than replay reductions. `--costs` reports
per-IR-step generation, and the final replay line separately identifies the
new helper-lemma cost. The current JSON report also records replay excluding those
helper builds.

The new FOF regression results (kernel steps) are:

| Problem | Preparation | Replay | New replay lemmas (included) | Exported | Bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| `local/fof.p` | 83,243 | 8,095 | 1,637 | 33,037 | 304,679 |
| `local/quantifiers.p` | 143,154 | 12,265 | 3,095 | 49,585 | 459,452 |
| `local/skolem-function.p` | 134,786 | 10,713 | 2,497 | 48,706 | 451,661 |
| `local/skolem-pair.p` | 189,515 | 15,819 | 2,497 | 66,243 | 623,923 |
| `local/boolean-fof.p` | 92,886 | 39,671 | 6,238 | 45,522 | 428,749 |
| `PUZ001+1` | 482,195 | 117,058 | 9,153 | 186,499 | 1,826,066 |
| `SYN075+1` | 658,495 | 432,609 | 27,962 | 274,234 | 2,732,855 |
| `definitions.mir` | 122,441 | 18,633 | 3,761 | 42,177 | 395,467 |

Every exported certificate is checked against its original challenge.
The tests also check five alternate proof shapes and reject 29 corrupted
proofs, including changed quantifier instances, conjecture links, Skolem
claims, self-references, missing parameters, and redefinitions. The ordinary-
definition fixture is also checked end to end. Additional definition tests cover
variable-layout reuse, unused parameters, quantified bodies and congruence,
plus 13 rejected mutations. Doubling-term stress tests at depths 16/64/256
keep repeated-use cost fixed at 71 kernel steps. The C cache test performs
10,000 hits without revisiting support or structural matches. See
[IR.md](IR.md#ordinary-definitions-and-variable-layouts) for the representation.

## Building a challenge

Build a Micromath challenge from an untyped CNF or FOF problem:

```sh
make build-axioms tptp/build-challenge print-dump
mkdir -p build/tptp
./build-axioms --fragment quantifiers build/tptp/axioms.umd
./tptp/build-challenge build/tptp/axioms.umd \
    tptp/examples/Problems/SYN/SYN075+1.p build/tptp/challenge.umd
./print-dump --math build/tptp/challenge.umd
```

The quantifier fragment suffices; no set theory is loaded. A larger axiom or
theory dump also works, provided it has no existing challenge or TPTP encoding.
The builder appends only definitions, using the shared `definitions/` library;
problem assumptions become the antecedent of the challenge, not kernel axioms.
CNF clauses are universally closed FOF formulas. [Encoding.md](Encoding.md)
describes the domain guards, packed quantifiers, and interpretation data.

The CLI accepts `--include DIR` for the TPTP include root (default: `$TPTP` if
set, otherwise `tptp/examples`). Included paths are first tried relative to
their containing file. Input selection lists are supported. Any input/output
path may be `-`, with at most one input on stdin. `-h` and `--help` show usage.

```sh
make check-tptp
```

This runs the encoder regression tests without Vampire, Isinglass, a prover,
or the rest of the mathematical library. It is also part of `make check`.
The tests check the axiom prefix, definition-only additions, all bundled
CNF/FOF examples, malformed inputs, and finite evaluations of generated terms
with alternation, shadowing, and fixed function data under quantifiers.

## Preparing the interpretation for proofs

```sh
make tptp/preprocess
./tptp/preprocess build/tptp/challenge.umd \
    build/tptp/prepared.umd build/tptp/preparation.ump
make check-tptp-preprocess
```

This prover-side stage extracts each premise as `C = C && statement`, where
`C` is the negation of the challenge. It then packs the constant
and function interpretation into one argument `D`, defines `toU(value,D)` and
the guarded projected source symbols, and proves that projecting twice has no
effect. Each non-nullary projected symbol also gets a theorem saying that
reprojecting its argument tuple changes nothing. The source challenge and its
two-data-argument encoding remain unchanged.

`prepared.umd` is a resumable prover checkpoint. `preparation.ump` records all
kernel steps, preserving slots so the regression checker can independently
verify **every retained checkpoint fact** against the original challenge.
It is a preparation certificate, not a solution to the original challenge;
`check-solution` is therefore not the checker for this intermediate output.
No additional axioms are admitted. The stage also derives an unguarded version
of each input formula and distinct-object premise: quantifiers range over all
objects, source symbols become their projected variants, and bare variables in
equalities retain `toU`. Each formula has a saved exact kernel equation
`(C -> original) = (C -> transformed)`, used to rewrite its extracted fact.
The conditions are not silently discarded: `C` includes domain nonemptiness,
typing premises, input axioms, and the negated conjecture when present.

Add `--costs` to show individual statement costs. Totals distinguish reusable
library preparation, problem-symbol lemmas, model preparation, formula
transformation, and CNF preparation. The CNF line also counts clauses and
unconditional positive units. Predicate-parameter quantifier lemmas and source-symbol
congruence/context laws are shared; repeated formula trees share their proofs.
Nested quantifiers use private subformula definitions with balanced free-variable
interfaces and prepared context lemmas, keeping the body folded during transport.

For CNF inputs, the stage additionally instantiates the unrestricted universal
block with `X`. It saves `true = assumption -> clause(X,Y)`, where `assumption`
depends only on `Y` and is the **full negated challenge**, including all premises.
A single positive literal also gets `true = clause(X,Y)`: outside that guard,
the projected model collapses to `true`. Positive equality units additionally
get native kernel equalities for rewriting. The resulting clause definitions
and theorem keys are described in [Encoding.md](Encoding.md#cnf-facts-for-resolution).

The packed data has mixed context behavior. Its explicit rebasing operation
is described in [Encoding.md](Encoding.md#packed-model-data-in-the-prover).
Use `print-dump --smt` to inspect these definitions without suggesting a
standard binder interpretation for that argument.

The independent compatibility probe below also explores inputs beyond the
currently supported translation.

## Vampire–Isinglass compatibility probe

Run from the repository root:

```sh
python3 tptp/check-examples.py
```

The defaults use `/vampire/build/vampire`, `/isinglass`, and `swipl` on PATH.
Override them with `--vampire PATH`, `--isinglass DIR`, and `--swipl PATH`.
Python only orchestrates external processes; the proof engine is C.
This optional external-tool probe is independent of `make check`.

The runner saves Vampire's unmodified TSTP output, Isinglass's reconstructed IR,
diagnostics, commands, versions, and timings under `build/tptp/`. The summary is
`build/tptp/report.json`. Each external tool has a 15-second timeout, adjustable
with `--timeout SECONDS`. Files in the output directory are overwritten on rerun;
use `--output DIR` to preserve different runs.

Exit status is 0 when all selected refutations reconstruct without unresolved
steps and negative controls have their expected statuses, 1 for incomplete or
failed examples, and 2 for setup errors. **The updated bundled-corpus run returns
0**: every refutation reconstructs, and all three model-status controls have
their expected status. The runner also tests that an empty
input and a fabricated inference using `unknown_rule` cannot count as successful
reconstruction.

To inspect additional downloaded problems:

```sh
python3 tptp/check-examples.py --include /path/to/TPTP \
    /path/to/TPTP/Problems/SYN/SYN075-1.p
```

Selected files need the usual `% Status : ...` header. Preserve any referenced
`Axioms/` files beneath the include root. Without positional files, the runner
uses the bundled corpus. AVATAR is disabled except for the local AVATAR example;
all runs use `--proof tptp --newcnf off`. Vampire 5.1.1 includes input names
without the removed `--output_axiom_names` option.

## Compatibility results

Retested after the update with Vampire 5.1.1 (Debug build, commit
`51a5aff57`), Isinglass commit `97d8df85fcc233441ea69edb661f9f7168700c8a`,
and SWI-Prolog 10.0.2. The report is `build/tptp/vampire-update/report.json`.

| Input | Purpose | Result | IR steps / unresolved |
| --- | --- | --- | ---: |
| `local/resolution.p` | CNF instantiation and resolution | Reconstructed | 5 / 0 |
| `local/equality.p` | Repeated function rewriting | Reconstructed | 6 / 0 |
| `local/factoring.p` | Identifying clause variables | Reconstructed | 6 / 0 |
| `local/fof.p` | 83,243 | 8,095 | 1,637 | 33,037 | 304,679 |
| `local/quantifiers.p` | 143,154 | 12,265 | 3,095 | 49,585 | 459,452 |
| `local/skolem-function.p` | 134,786 | 10,713 | 2,497 | 48,706 | 451,661 |
| `local/avatar.p` | AVATAR splitting | Reconstructed | 18 / 0 |
| `local/typed.p` | Small TFF smoke test | Reconstructed | 9 / 0 |
| `local/countersatisfiable.p` | Invalid FOF conjecture | CounterSatisfiable | — |
| `Problems/PUZ/PUZ001+1.p` | Dreadbury Mansion, FOF | Reconstructed | 52 / 0 |
| `Problems/MGT/MGT031-1.p` | Satisfiable CNF control | Satisfiable | — |
| `Problems/SYN/SYN075-1.p` | Pelletier 52, CNF | Reconstructed | 25 / 0 |
| `Problems/SYN/SYN075+1.p` | Pelletier 52, FOF | Reconstructed | 37 / 0 |
| `Problems/BOO/BOO003-4.p` | Unit equality with included axioms | Reconstructed | 15 / 0 |
| `Problems/PUZ/PUZ001-1.p` | Dreadbury Mansion, CNF | Reconstructed | 21 / 0 |
| `Problems/MGT/MGT019+2.p` | Invalid FOF conjecture | CounterSatisfiable | — |

“Reconstructed” means that Isinglass produced IR without `todo` or unknown
justifications and its checker accepted it. This is a compatibility result,
not a Micromath certificate or an independent validation of the source problem.
In particular, Isinglass's checker alone accepts unresolved `todo` steps;
`inspect-proof.pl` checks for these explicitly. Negative controls only test
Vampire's reported status; this runner does not verify models.

The earlier Vampire 5.0.0 / Isinglass `244e22b` run failed on adjacent `~?` in
negated existentials and on a different Skolem-introduction arrangement.
Vampire now prints `~ ?`, and the updated tools reconstruct the affected
quantifier and Skolem examples without pending steps. The original output is
passed directly to Isinglass, without a whitespace repair. The local FOF and
Skolem examples, plus Dreadbury and Pelletier 52, now also replay in Micromath.

The saved CNF `.mir` regression fixtures were generated before this update,
with Vampire commit `9032c0726` and Isinglass
`244e22b064509fef119eb83d5feb9a1d09f3b7be`. They remain useful for testing the
versioned replay format independently of external-tool changes. The FOF fixtures
use Vampire `51a5aff57` and Isinglass `97d8df85fcc233441ea69edb661f9f7168700c8a`.

## Corpus sources and axiom dependencies

The `local/` examples were written for this integration. Their small size
makes individual inference failures easy to isolate. Typed input is only a
smoke test beyond the initial FOF/CNF scope.

`PUZ001+1.p` was copied unchanged from
`/vampire/checks/Problems/PUZ/PUZ001+1.p`, retaining its TPTP v7.3.0 header.
`MGT031-1.p` was transcribed from the
[official TPTP viewer](https://tptp.org/cgi-bin/SeeTPTP?Category=Problems&Domain=MGT&File=MGT031-1.p)
(v9.3.1), preserving all 15 clauses, with an abridged header and changed layout.

The remaining five benchmarks were downloaded by the user from TPTP v9.3.1.
`SYN075-1.p` was supplied directly; `SYN075+1.p`, `BOO003-4.p`, `PUZ001-1.p`,
and `MGT019+2.p` were extracted unchanged from their individual `.tgz` archives.
All five are now included in the default test run.

The only external axiom dependency in the corpus is:

```text
Problems/BOO/BOO003-4.p -> Axioms/BOO004-0.ax
```

That file contains eight Boolean algebra equations and was already included in
`BOO003-4.tgz`. It is installed at `examples/Axioms/BOO004-0.ax` and has no further
includes. All other bundled problems are self-contained. No additional axiom
downloads are needed.

Individual files are available through the
[TPTP problem browser](https://www.tptp.org/cgi-bin/SeeTPTP?Category=Problems).
Only those files and their recursively referenced `include` files are needed;
there is no need to download the full corpus. Keep benchmark sources separate
from generated `.tstp`, `.ir`, and `.mir` files, which normally belong under
`build/`. The small versioned regression fixtures in `examples/ir/` are retained
deliberately so replay tests are independent of external-tool changes.

## Resource limits and the full-library audit

For the complete local CNF/FOF catalog, the resumable CASC campaign driver is:

```sh
python3 tptp/full-campaign.py \
  --output build/tptp/full-casc-2026-11-09 --jobs 56
# After an interrupted run, repeat the same options with --resume.
```

It includes every CNF/FOF entry with SPC metadata, without a rating, status or
source-size filter. On the current installation this is 17,603 problems:
8,344 CNF and 9,259 FOF. Satisfiable and Unknown/Open entries are included, but
only Vampire refutations proceed to translation and certificate checking.

Each problem gets its own single-CPU affinity and Vampire runs with
`--mode casc --cores 1 --proof tptp`. CASC chooses its own clausification and
AVATAR strategies. **Only an Isinglass export/check failure on a CASC refutation**
triggers a basic retry (`--mode vampire --newcnf off --avatar off --cores 1`).
Vampire search failures and Micromath failures do not trigger that retry.
Both attempt outcomes and artifacts are preserved.

Defaults are 60 seconds of Vampire search, 60 seconds for Isinglass, and
120 seconds each for source import, raw replay and independent checking.
There are at most 56 concurrent problems. Each Vampire process has a 1 GiB
address-space cap; the CASC parent plus its one worker reserve at most 2 GiB
per job. Other stages have a 2 GiB cap. The driver checks the worst-case
reservation against a 120 GiB campaign budget; the default 56 jobs reserve
112 GiB. Commands run at nice level 10. Individual output files are capped at
2 GiB, and the driver stops scheduling work if less than 100 GiB of disk remains.
These are measured resource cutoffs, not evidence of a mathematical failure.

The output directory freezes executables, Isinglass sources and their hashes.
Each completed stage and case has an atomic JSON checkpoint. `events.jsonl`
records completed cases; `summary.json` updates every 30 seconds, and
`report.json` contains all results when the campaign completes or stops.
Use `--resume` with the original options to reuse those checkpoints. A lock
prevents two drivers from writing the same campaign.

Successful raw certificates and challenge dumps are removed **after independent
checking**, with their hashes, byte sizes and kernel-step counts recorded.
Vampire proofs, Isinglass IR, commands and diagnostics remain; failed artifacts
are retained. Pass `--keep-certificates` to retain successful dumps too.
Large successful proofs can be regenerated and optimized separately using the
frozen tools. The campaign does not change the running translator when it finds
a new failure, so the coverage denominator remains reproducible.

### Rechecking Micromath failures

The completed 2026-11-09 campaign tested 17,603 problems. Vampire found 11,495
refutations; Isinglass translated 11,146 of them; Micromath independently checked
10,408 certificates. The remaining 738 Micromath cases comprised 73 input-import
failures, 662 replay failures, and three replay timeouts. The 349 refutations
without an Isinglass translation are a separate upstream gap.

Micromath repairs from the subsequent investigation include:

- Preserve repeated source labels as distinct premises, with occurrence-suffixed
  stable keys. Replay finds the matching checked premise rather than assuming
  labels are globally unique. Unique-label encodings retain their existing keys.
- Fill unused abbreviation-layout slots with a closed Boolean value. Dead slots
  and nullary aliases must not introduce a free variable into a closed AVATAR
  guard.
- Compare Skolem choice bodies extensionally, align quantified predicate
  arguments, and try both orientations of object equalities. Normalize quantifier
  duality and expose nested Boolean structure before associative alignment.
  These paths construct checked equality proofs; they do not equate unmatched
  atoms or change the generic Boolean prover.
- Preserve exact signed-clause polarity and annotated continuation types;
  rebuild clause trees when their instantiated statements change; align expanded
  congruence conclusions before refolding operators.
- Resolve double-quoted objects in their own signature namespace. A fresh symbol
  with no defining IR record can receive an arbitrary interpretation; symbols
  with a later definition still obey the forward-reference/freshness checks.
- Give late library definitions unique display labels when a source already
  uses the proposed label. Stable recipe keys continue to identify definitions.
- Normalize model-context expressions with an explicit heap stack. This removes
  a separate hard-coded 512-frame limit encountered by LCL686+1.010. The
  regression suite checks a 1,280-level context spine and replays its kernel
  proof; completed subexpressions still share their checked normalizations.

Forty failures reported as `preprocessing definition metadata` were allocation
failures under the original 2 GiB address-space cap. Their source challenges
contain roughly 540,000 statements; they succeed with more memory. Two NUM
proofs exceeded the default 4,096 proof-form nesting cap and succeed at 16,384.
Neither category is evidence of an invalid proof step. The defaults are
unchanged; the repair audit explicitly increases these resource allowances.

Saved translations can be rechecked without repeating Vampire or Isinglass:

```sh
python3 tptp/replay-campaign.py --all-translated \
  --output build/tptp/recheck --jobs 16 --memory-mib 6144 --proof-depth 16384
```

Omit `--all-translated` to select the original Micromath failures, or pass
`--names FILE` containing one problem name per line. The script freezes the
current three executables, records their hashes and resource settings, imports
each original problem, replays its saved selected Isinglass translation with
`--raw`, and independently checks every successful certificate. Jobs have
single-CPU affinity; the default 16 jobs reserve at most 96 GiB. Its default
per-stage timeout is 120 seconds, stack allowance 64 MiB, and per-file output
limit 2 GiB. Use a new output directory for each run.

At the end of the correctness-repair audit, the translator independently checked **11,144 of the 11,146 saved
translations**, recovering **736 of the original 738 Micromath failures**.
The complete pass uses 120 seconds per stage; successful extended reruns use
300 seconds for LCL686+1.010 and 600 seconds for HWV083-1, with the same frozen
binaries. All 10,408 previously successful problems still check.

| Problem | Raw kernel steps | Replay time | Peak replay RSS |
|---|---:|---:|---:|
| ALG196+1 | 15,447,260 | 9.3 s | 606 MiB |
| LCL686+1.010 | 59,924,754 | 160.0 s | 1,634 MiB |
| HWV083-1 | 43,736,199 | 139.6 s | 935 MiB |

In that audit LCL686+1.015 and LCL686+1.020 remained unverified: both exceeded 600 seconds
while preparing the conjecture, before replay. Stack samples locate repeated
context/binder matching inside nested-quantifier guard elimination. Raising the
budget alone has not resolved this cost. LCL686+1.010 also needs substantial
optimization: record `f26` accounts for 49,703,627 of its generated steps.
The above counts are raw generated steps, not optimized proof sizes. Across the
10,408 previously successful cases, generated steps increase by 3.2% overall;
correctness repair has not eliminated all alignment overhead.

`make -j8 check` passes, including raw and optimized regression certificates,
malformed-IR rejection, repeated-label disambiguation, distinct objects,
unconstrained fresh symbols, nested Boolean association, and deep model-context
normalization. The complete counts, executable hashes, resource settings,
per-failure recovery records, and remaining cases are recorded in
[audit-full-campaign-fixes-2026-11-09.json](audit-full-campaign-fixes-2026-11-09.json).

### Performance investigation: symbol lookup and nested contexts

These measurements use saved CASC refutations, single-threaded `--raw` replay,
and independent kernel checking. The general proof cache remains disabled by
default. Vampire and Isinglass are unchanged.

The initial investigation removed linear signature scans from symbol lookup,
made optional definitional alignment expose heads lazily, and shared context-head
syntax reductions within each equality plan. Equality planning and construction
now use heap continuation stacks instead of a 1,024-frame strategy cutoff. The
quantified-body planner also honors the configured work allowance, avoiding a
separate 32,768-visit cutoff that restarted expensive extensional comparisons.
The core default allowance is unchanged. A 16,384-level shared binder DAG is
independently checked with fewer than 50,000 generated steps.

Controlled lookup-only comparisons reduce HWV083 from 133.0 to 23.8 seconds and
SWV418-1.820 from 42.3 to 16.3 seconds, with byte-identical certificates. Another
4,543 index-only corpus comparisons preserve certificate hashes. A subsequent
intermediate combined version checked 11,145 of 11,146 translations; its remaining
case, LCL686+1.020, exhausted memory. That limitation is overcome below.

#### Focused preparation optimization

LCL686+1.015 was selected before further broad testing. After the matching fixes
it still required 40,832,945 steps, including 28,935,191 in preparation. Its child
agreement proofs were cheap; repeatedly transporting their entire quantified
bodies through surrounding contexts was expensive.

Preparation now introduces private definitions for quantified subformulas. Each
definition takes only a balanced tuple of distinct free-variable values and the
interpretation model. Checked context lemmas transport this small interface;
the child body stays folded. Captures distinguish binder levels and individual
leaves of packed variable tuples, including shadowing and unused tuple slots.
These are ordinary definitions and proved lemmas, not additional axioms or a
general proof cache.

Private definitions are expanded once when connecting to the original statement
and ordinary replay representation. That conversion shares definition expansion
and exact model normalization, so a growing tower of model substitutions is not
copied into every child. Canonical model syntax is shared by depth; closure
operator lookup is indexed and capture lookup uses binary search. Ordinary
single-level clauses retain their simpler preparation path.

| Problem | Preparation before | Preparation after | Total before | Total after |
|---|---:|---:|---:|---:|
| LCL686+1.005 | 1,663,994 | 678,259 | 2,504,998 | 1,518,136 |
| LCL686+1.010 | 8,800,502 | 1,596,860 | 14,937,510 | 7,732,666 |
| LCL686+1.015 | 28,935,191 | 3,004,183 | 40,832,945 | 14,903,447 |
| LCL686+1.020 | 73,323,680 | 5,026,995 | 96,567,672 | 28,273,910 |

For the focused .015 problem, preparation falls 89.6% and total steps 63.5%.
Generation takes 48.1 seconds versus 94.8 seconds in the earlier comparison;
peak resident memory falls from 1.51 to 0.73 GiB. The .020 problem takes 144.0
seconds versus 297.9 seconds, with peak resident memory falling from 5.65 to
1.52 GiB. Timings are from different parallel batches, so proof counts are the
more reproducible comparison. Both runs allow one CPU per problem. The .020
comparison retains a 12 GiB address-space cap; the other cases use 6 GiB.
The final full-corpus run also checks .020 with the ordinary 6 GiB cap.

All twelve expensive controls independently check. Additional results include
LCL680+1.005 at 5,503,865 steps, LCL656+1.020 at 31,168,924, and LCL664+1.010 at
19,884,411. HWV083 remains essentially unchanged at 43,739,539 steps. Retesting
also exposed a capacity-dependent Boolean expansion fallback: when the bounded
recipe table filled, concrete negation simplification could invalidate its atom
list. The TPTP exporter now retains that rule's formal template independently
of the bounded table.

The focused problem's **optimized certificate falls from 20,258,179 to
2,226,102 steps (89.0%)**. Both optimized certificates were independently checked;
the generation timings above use `--raw`.

`make -j8 check` passes. New regressions cover tuple captures, shadowing, reuse
of a previously proved leaf quantifier, and raw replay at nesting depths 8, 16,
and 32 (151,225, 316,007, and 851,185 preparation steps). The full saved-corpus
retest independently checks **all 11,146 translations**, with 16 single-core jobs,
6 GiB per job and 300 seconds per stage. Across the 11,145 cases shared with the
intermediate run, raw steps fall by 215,080,011 (5.09%); that comparison includes
the configured body-planning change as well as closure transport. Some medium
LCL cases grow modestly: the largest absolute increase is 403,130 steps (5.75%)
on LCL644+1.020. Results are in `build/tptp/closure-validation-2026-11-09`.

At that checkpoint, the remaining .015 cost was primarily replay: 11,899,264 steps, including
9,902,043 in `f33`. Optional structural attempts discard another 2,042,545 steps
within the replay total. A separately checked optimized export retained 2,226,102
steps from the 14,903,447 generated. The replay follow-up below reduces this
redundancy. Final conversion of closure interfaces also remains
superlinear on deep model paths; this change does not establish linear cost for
the whole translator. A separate pre-existing limitation remains in standalone
full-guard checkpoint preprocessing: an alternating synthetic input can exhaust
context matching, although raw refutation replay passes the depth-32 regression.

The earlier profiles and experiments are in
[audit-performance-2026-11-09.json](audit-performance-2026-11-09.json); focused
comparisons, certificate hashes, rejected experiments and retesting are in
[audit-closure-transport-2026-11-09.json](audit-closure-transport-2026-11-09.json).

### Replay environment exposure follow-up (2026-11-09)

Nested context matching exposed an environment one innermost reduction at a
time, rebuilding each surrounding composition after every reduction. A stack
of length `n` could therefore require quadratic proof work. The matcher now
finishes the environment's head reduction and lifts the combined equality
once. It stops at an actual pair, leaving both fields opaque, and only does
this when a projection or lift cannot proceed. Existing transport laws still
run first; no pair-eta identity is assumed.

One exact comparison owns separate memos for single head reductions and
exposed environment heads. Planned equality branches share those checked
reductions too. This is specific context-processing reuse, independent of the
general proof cache. Syntax planning mirrors the proof strategy and retains
its explicit work budget. The extensional fallback remains available.

| Problem | Replay before | Replay after | Total before | Total after |
|---|---:|---:|---:|---:|
| LCL686+1.005 | 839,877 | 758,970 | 1,518,136 | 1,365,089 |
| LCL686+1.010 | 6,135,806 | 1,830,489 | 7,732,666 | 3,072,990 |
| LCL686+1.015 | 11,899,264 | 2,895,368 | 14,903,447 | 4,805,769 |
| LCL686+1.020 | 23,246,915 | 4,144,497 | 28,273,910 | 6,833,328 |

For .015, replay drops 75.7%, and raw generation takes 4.1 seconds in the
focused run (4.7 seconds in the parallel controls), versus 48.1 seconds before.
Peak memory in the controls falls from 745 to 117 MiB. The .020 control falls
from 144.0 to 8.4 seconds. Timings are batch-dependent; instruction counts are
the reproducible comparison. Every problem uses one CPU.

The optional structural shortcut now succeeds on `f33`: that record falls
from 9,902,043 to 983,092 steps and avoids the long supplied IR derivation.
Discarded structural attempts across .015 fall from 2,042,545 to 1,514 steps.
Its independently checked optimized export shrinks from 2,226,102 to
**1,611,617 steps**. Generated work is still about three times the retained
export, so further redundancy remains.

All twelve expensive controls independently check. The regression suite passes,
and a new independently replayed environment test has linear proof growth at
lengths 32, 64, 128 and 256, both with and without prepared recipe lemmas.
The old implementation fails that regression's cost bound at length 64.
The full saved-corpus rerun independently checks **all 11,146 translations**
with 16 single-core jobs, 6 GiB per job and 300 seconds per stage. Aggregate raw
steps fall from 4,042,125,082 to 3,920,513,114 (3.01%). Some cases grow
slightly; the largest absolute increase is SYN866-1, up 205,217 steps (1.71%).
Results are in `build/tptp/replay-environment-validation-2026-11-09`.
Details and hashes are in
[audit-replay-environments-2026-11-09.json](audit-replay-environments-2026-11-09.json).

### Avoiding work discarded at export (2026-11-09)

On LCL656+1.020, the 2.3 KiB Isinglass record `f556_D` generated 11,067,640
kernel steps. Four failed Boolean equality searches accounted for 10,647,246
of them. Predicate arguments had different context representations; opening
abbreviations turned the comparison into a search over 207 apparently
independent Boolean atoms. The subsequent structural conversion succeeded.

The TPTP fallback now aligns matching Boolean structure and proves the object
argument equalities before attempting that propositional search. Head-only
`P -> false`, double-negation and `P | false` conversions use fixed laws and
leave their bodies opaque. The implication law retains a formal template even
when the bounded recipe table is full. This changes neither the generic
Boolean prover nor the general proof cache. A broader experiment invoking the
recursive quantified-formula comparator here was rejected because it made
other optional comparisons expensive.

| Problem | Generated before | Generated after | Exported before | Exported after |
|---|---:|---:|---:|---:|
| LCL656+1.020 | 29,034,105 | 7,647,427 | 2,273,803 | 2,261,266 |
| LCL656+1.015 | 18,142,273 | 5,698,096 | 1,633,285 | 1,624,063 |
| ALG196+1 | 15,398,236 | 14,097,747 | 6,308,718 | 5,517,206 |
| NUM375+1.025 | 17,189,083 | 15,916,459 | 7,351,743 | 7,043,424 |
| NUM376+1.025 | 17,092,265 | 15,990,053 | 7,375,880 | 7,109,151 |

`f556_D` now takes 361,882 steps. For the whole .020 problem, duplicate
instructions fall from 23,350,588 to 4,126,424, and unused unique instructions
from 3,409,714 to 1,259,737. Thus most of the improvement avoids work the
exporter already discarded, rather than changing the retained argument.

All 25 expensive/control raw certificates and eight optimized exports pass
independent checking. The repository suite passes. A new regression scales
one continuation conversion across 8, 16, 32 and 64 quantified predicate
components, independently checking every raw instruction. At 64 components,
that conversion falls from 7,175,916 to 576,738 steps. This bounds the observed
regression; it does not establish linear cost for all formula conversions.

The complete saved corpus independently checks **all 11,146 proofs** with
16 single-core jobs and a 6 GiB per-job cap. Aggregate generated steps fall
from 3,920,513,114 to 3,821,875,257 (2.52%).
4,821 cases decrease, 6,209 are unchanged and 116 increase. The
largest absolute increase is SET749+4: 182,608 steps (6.25%).

After that change, HWV059-1 still generated 13,262,935 steps and exported
982,775, mostly because of repeated input preparation; HWV083-1 still generated
43,401,810 and exports 15,330,146, spread across many replay records. The current
LCL656+1.020 also generates about 3.4 times its export.
Measurements, profiles, certificate hashes and full-corpus validation are in
[audit-export-waste-2026-11-09.json](audit-export-waste-2026-11-09.json).

### Sharing typed-universal and variable-tuple conversions (2026-11-09)

HWV059-1 prepares 448 universally quantified input clauses, many sharing the
same 114-variable typing guard and argument tuple. Previously each clause
evaluated its whole guarded implication and rebuilt the tuple's typing proof.
Even after separating out that guard, different predicates repeatedly
converted the same argument tuple at the same witness.

Preparation now uses a checked restricted-universal elimination lemma:
`AllImpl(S,P) -> (round(let(w,S)) -> round(let(w,P)))`. It proves the domain
condition once for each exact selector/witness pair and evaluates the body
separately. A second table owns checked conversions of variable argument
tuples, keyed by the tuple and environment. These conversions are supplied
explicitly to the body evaluator. Only projection/pair layouts qualify;
formula proofs are not generally cached, and the general sharing budget
remains zero by default. Both tables end with input preparation.

| HWV059-1 | Before | After |
|---|---:|---:|
| Preparation | 10,363,034 | 2,267,017 |
| Replay | 2,899,901 | 2,901,766 |
| Total generated | 13,262,935 | 5,168,783 |
| Optimized export | 982,775 | 970,396 |
| Duplicates removed at export | 12,131,356 | 4,049,563 |

Preparation falls 78.1% and total generation 61.0%. Independently checked raw
generation took 6.32 seconds before and 3.57 seconds after on the same pinned
CPU; optimized generation/export took 10.67 and 5.72 seconds. These are single
measurements on a shared server, not isolated timing benchmarks. Both raw and
optimized certificates pass independent kernel checking.

The regression uses 8/32 distinct predicates over shared 16/64-variable tuples
and checks every raw certificate. Quadrupling tuple width now increases the
incremental preparation cost of the extra clauses by 1.81 times, versus 3.11
times before. The old implementation fails its bound. Quantifier tests check
the new lemma with recipes enabled and disabled; evaluator tests cover
duplicate supplied equations, different witnesses, and theorem lifetimes.
The repository suite passes.

The complete saved-corpus rerun independently checks **all 11,146 raw proofs**
using 16 single-core jobs and 6 GiB per job. Aggregate generated steps fall
from 3,821,875,257 to 3,786,834,452 (0.92%): 3,836 cases decrease, 2,971 are
unchanged and 4,339 increase. The largest absolute increase is SYN901-1,
up 200,841 steps (5.42%); SYN886-1 grows 7.60%. The shared preparation design
has overhead where reuse is limited. HWV058-1 and HWV057-1 each shrink over
63%, while HWV083-1 falls from 43,401,810 to 38,096,967 generated steps.

Remaining preparation includes about 609k steps in definition expansion,
457k in clause-body evaluation, and 269k in instantiating agreement proofs.
These profile categories are not all disjoint. Replay still generates 2.90M
steps, so this change does not eliminate all work discarded at export.
Measurements and validation are recorded in
[audit-hwv059-conversions-2026-11-09.json](audit-hwv059-conversions-2026-11-09.json).

The 512-depth IR reader restriction was a C recursion guard, not a limit in
Micromath's kernel or a mathematical limit on clause width. Canonical Isinglass
proofs contain nested continuations whose depth grows with clause width, so the
reader could reject an otherwise shallow clause. The IR reader now uses a heap
stack; its regression test parses 100,000 nested applications. Checked proofs
with 512 and 1,024 literals are included in the external-library audit.

Reconstruction is still resource-bounded. `tptp/prove-ir` accepts positive integer
limits:

| Option | Default | Scope |
|---|---:|---|
| `--match-budget=N` | 4,194,304 | Expected first-order equalities and formula alignment; matching/reduction visits, not kernel steps |
| `--boolean-budget=N` | 1,048,576 | General Boolean proof searches; visits, not kernel steps |
| `--proof-depth=N` | 4,096 | Proof elaboration/replay, type unfolding, source-clause matching and Boolean recursion |

`--raw` streams every executed kernel step directly to the certificate, bypassing
the in-memory derivation history used by the default sliced exporter. It retains
live theorem/expression data and does not reduce proof-search budgets or executed
kernel steps. Raw certificates are larger and require more checker work. Use
`--prover-option=--raw --output-mib=8192` in the audit driver to test this mode
with a larger per-file output allowance (the default allowance is 256 MiB).

These limits control proof search, not what the kernel accepts. The independent
checker still checks every exported inference. Small speculative fast paths
have their own smaller budgets and fall back to general reconstruction. The
AVATAR cost estimator also caps its traversal at 512; that cap affects its
heuristic choice, not whether a proof is accepted. The TPTP **source** importer
and IR reader use explicit heap stacks, with no fixed syntax nesting limit.
Increasing a recursive proof limit can still exhaust the C stack: proof
reconstruction is separate from input parsing and encoding. Wall time, address
space and output size can be capped externally.

The former source nesting limit of 256 has been removed from both formulas and
annotations. Parsing, validation, CNF variable collection, CNF shape checking,
encoding and source-tree cleanup now walk iteratively. Balanced tuple and
conjunction construction retains its logarithmic recursion depth. Binder scope,
adjacent quantifier packing, declaration order and the challenge encoding are
unchanged. Include-file nesting retains its separate limit of 64.

`make check-tptp` exercises 100,000 nested terms, negations, parentheses, CNF
disjunction branches and annotation pairs, and 10,000 alternating and packed
quantifiers, with the importer restricted to a 512 KiB C stack. It also checks
deep malformed input and cleanup of deep formulas discarded by include
selection. A comparison with the previous importer produced byte-identical
challenge dumps for 141 local TPTP problems and 1,000 generated FOF formulas.

Local import measurements on 2026-11-08 (parsing through dump writing and
cleanup, also with a 512 KiB C stack):

| Source shape | Nesting depth | Wall time | Peak RSS |
|---|---:|---:|---:|
| Unary function term | 100,000 | 0.112 s | 38.6 MiB |
| Unary function term | 1,000,000 | 1.359 s | 365.0 MiB |
| Negation chain | 100,000 | 0.104 s | 35.6 MiB |
| Negation chain | 1,000,000 | 1.098 s | 334.5 MiB |
| Alternating quantifiers | 10,000 | 0.060 s | 12.3 MiB |
| Alternating quantifiers | 100,000 | 0.464 s | 91.6 MiB |

These exercise depth scaling, not every source of encoding cost. In particular,
variable-name searches and lifting an outer variable through nested binders can
still add work; removing the syntax guard does not remove reconstruction's
proof-search budgets. Measurements and comparison counts are in
[`audit-source-depth-2026-11-08.json`](audit-source-depth-2026-11-08.json).

For the local installations used in the November 2026 audit:

```sh
python3 tptp/audit-pipeline.py \
  --library-path "$HOME/vampire/z3/build" \
  --output build/tptp/audit/local --count 160
```

The shared Z3 library directory is needed by this Vampire build. To investigate
larger examples, use `--isinglass-timeout 600 --replay-timeout 300
--memory-mib 16384`. For a saved challenge/IR pair, reconstruction alone can be
measured with `/usr/bin/time -v ./tptp/prove-ir challenge.umd proof.mir proof.ump
--costs --match-budget=67108864 --boolean-budget=16777216`.

The audit distinguishes Vampire search, Isinglass export/checking, Micromath
source import, reconstruction, and independent certificate checking. It samples
CNF/FOF problems by language and domain; the result is not a success-rate
estimate for the whole TPTP library. Exact commands, logs and certificates are
retained under the selected output directory. The original audit is summarized
in [audit-2026-11-08.json](audit-2026-11-08.json); fixes and follow-up measurements
are recorded in [audit-fixes-2026-11-08.json](audit-fixes-2026-11-08.json).

The sliced-export rerun independently checks 262 of the 272 exported refutations at the new
default budgets, compared with 172 before these changes. A larger matching
budget raises this to 263. This covers all 149 CNF refutation runs and 114 of
123 FOF refutation runs. The remaining nine runs are bounded observations:

* ALG135+1 / ALG160+1, AVATAR on: larger Boolean searches exhaust 16 GiB of
  address space; see the measurements below.
* SWC032+1, both modes: still exhaust 67,108,864 matching visits after about
  154 seconds, with about 13 MiB RSS. This is a comparison-time bottleneck.
* SWB011+1, both modes: exhaust the 8 GiB address-space cap after 209–215 seconds.
* PRD001+1, AVATAR on: still preparing input formulas at the 600-second cutoff.
* CSR115+40, both modes: still in preparation at the 300-second cutoff.

These cutoffs can conceal further unsupported steps; those nine refutations
have not been certified. No Isinglass correctness defect was observed in the
272 checked exports. All implementation changes described here are in Micromath.

The implementation fixes cover negative-implication continuation types,
definitions used before their defining step, quantified formula alignment,
choice functions with equivalent bodies, anonymous projection operators in
congruence recipes, and repeated names in source quantifier lists. A repeated
binder shadows its earlier occurrence, as in nested quantifiers. Guard
elimination also uses a direct witness proof when its shared schema produces
middle endpoints which cannot be chained by exact symbol identity.

Larger checked examples using sliced export on this machine (single process per proof, with other
benchmark jobs running; times are observations rather than portable limits):

| Example | Isinglass export | Micromath reconstruction | Peak reconstruction RSS | Certificate | Checker |
|---|---:|---:|---:|---:|---:|
| 512-literal clause | 9.90 s | 3.73 s | 363 MiB | 16.1 MiB | 0.17 s |
| 1,024-literal clause | 69.15 s | 20.13 s | 1,092 MiB | 65.6 MiB | 0.57 s |
| 16,384 unused premises plus a contradiction | 0.17 s | 107.94 s | 2,375 MiB | 20.3 MiB | 0.22 s |
| 64-argument predicate | 0.17 s | 0.37 s | 39 MiB | 2.0 MiB | 0.07 s |
| Three universal/existential alternations | 0.17 s | 8.74 s | 70 MiB | 3.0 MiB | 0.07 s |

The 16,384-premise case spends 30,291,162 kernel steps in preparation and only
248 in replay. The 1,024-literal case spends 1,565,046 in preparation and
15,984,176 in replay. These are different bottlenecks: preparing the entire
challenge versus reconstructing a long continuation proof. Increasing limits
does not eliminate either cost. CAT026+1 also checks with a 67,108,864-visit
matching budget, taking about 125 seconds and 635 MiB; the lower budget had
reported a binder mismatch. With a 16,777,216-visit Boolean budget, ALG135+1 and
ALG160+1 progressed further but exhausted a 16 GiB address-space allowance at
about 12 GiB RSS after 74–79 seconds.

### Raw export follow-up

The measurements above used sliced export, not `--raw`. The TPTP driver did not
previously expose the shared raw recorder. It now does, and all 15 saved CNF/FOF
fixtures pass independent checking in both modes with identical preparation and
replay step counts. A full pipeline smoke test also checks a raw certificate.

Raw reruns use the same saved challenges/IR, an 8 GiB address-space cap, a
300-second process timeout and an 8 GiB per-file cap. Up to nine independent jobs
ran concurrently. The comparison uses the earlier sliced measurements, so the
timings are indicative rather than an isolated microbenchmark.

| Example | Sliced / raw reconstruction | Sliced / raw peak RSS | Sliced / raw certificate | Sliced / raw checker |
|---|---:|---:|---:|---:|
| 1,024-literal clause | 20.13 / 11.38 s | 1,092 / 283 MiB | 65.6 / 201.2 MiB | 0.57 / 1.50 s |
| 16,384 unused premises | 107.94 / 100.66 s | 2,375 / 829 MiB | 20.3 / 368.4 MiB | 0.22 / 2.93 s |

ALG135+1 and ALG160+1, AVATAR on, now reach the 16,777,216-visit Boolean
search cutoff instead of exhausting sliced-export memory. They take 49–51
seconds, peak at 6,925–6,993 MiB RSS, and each emit about 2,496 MiB of incomplete
proof. Raw export removes derivation-history storage, but substantial live
prover state remains. These are still uncertified refutations.

Both SWB011+1 modes now reach the 300-second preparation timeout instead of
exhausting export memory, with about 2,877 MiB peak RSS. PRD001+1 (AVATAR on)
and both CSR115+40 modes also remain in preparation at 300 seconds, using about
1,451 MiB and 402–411 MiB respectively. Thus raw export substantially changes
the memory diagnosis, but these reruns do not add any certified corpus cases.
SWC032+1's matching-limited runs were not repeated in this follow-up.
Exact commands, resource measurements and diagnostic tails are recorded in
[audit-raw-2026-11-08.json](audit-raw-2026-11-08.json).

### Input preparation follow-up (intermediate measurements)

The measurements in this section record the selected-conjunction implementation,
superseded by the direct-guard implementation below.

IR replay now prepares a proof-specific interpretation. It scans the saved IR
for input premises and source declarations, closes their definition dependencies
in a descending DAG pass, and includes the required domain/typing premises.
Checked conjunction descent extracts these assumptions from the **unchanged,
balanced user challenge**. A balanced conjunction of the selected assumptions
becomes the working guard. A retained meet lemma lifts the final contradiction
back to the original challenge. This is a proved weakening, not a change to the
trusted statement or a new axiom. `tptp/preprocess` still builds its complete,
reusable state when called without a selection.

Merely skipping unused formulas was insufficient: the old full guard still
occurred inside every projected symbol and quantifier-transport theorem. The
smaller guard avoids proving Boolean/context properties of thousands of unused
formulas throughout reconstruction. For 16,384 unused premises, this reduces
preparation from **30,291,162 to 18,059 kernel steps**. Replay costs 311 steps,
including the checked bridge back to the original guard.

The other changes address separate sources of waste:

* Share the proved identity `ite(round(c),a,b) = ite(c,a,b)` instead of deriving
  it again for each predicate. This also accelerates roundedness proofs.
* Apply conditional formula equalities directly to known input facts. Replay
  does not need separately exported equalities between entire guarded formulas.
* Omit packed-premise copies, unconditional positive-unit proofs and standalone
  quantifier-projection certificates unused by IR replay. Reusable preprocessing
  continues to produce these facts.
* Index active folding scopes by operator and scope address, preserving nested
  shadowing and checked context-law derivation. Recursive matching no longer
  scans every registered source operator at each visit.
* Use indexed display-name collision checks and a hash set for duplicate source
  statement names. These replace quadratic scans in import/preparation.

Exporter provenance confirms the discarded work. In the original large-premise
run, formula/CNF preparation executed 25,656,719 steps; only 1,518 facts from
those phases survived dependency slicing. Model preparation executed 4,357,164
steps and retained 1,558,112 facts, largely because the full guard itself still
needed transport/roundedness proofs. With selection and the smaller guard,
formula/CNF work is 1,024 steps, and model preparation is 4,942 steps. The sliced
certificate shrinks from 20.3 MiB to about 102 KiB; the raw certificate is about
215 KiB. Both independently check.

Measured raw-export comparisons (same saved challenges/IR; concurrent jobs,
8 GiB address-space cap, 300-second timeout):

| Example | Before | After | After peak RSS |
|---|---:|---:|---:|
| 16,384 unused premises | 100.66 s | 0.16 s | 51 MiB |
| SWB011+1, AVATAR off | preparation timeout | 0.22 s | 16 MiB |
| CSR115+40, AVATAR off | preparation timeout | 1.32 s | 132 MiB |
| PRD001+1, AVATAR on | preparation timeout | 32.83 s | 771 MiB |

Both SWB011 and CSR115 AVATAR modes now check. All five previously unfinished
runs are certified, raising the sampled total from 263 to **268/272** with the
extended budgets. ALG135/160 (AVATAR on) still hit the Boolean-search budget;
SWC032 (both modes) still hits the matching budget. These are not certified.
The five separate stress examples also check. Detailed measurements and
provenance are in [audit-preparation-2026-11-08.json](audit-preparation-2026-11-08.json).

Scanning/selecting source data is linear in its representation size. Extracting
`k` required premises from an `N`-premise balanced challenge uses at most
`O(k log N)` descent work, sharing common paths. This is not a linear bound on
arbitrary FOF proof generation: quantifier transport, Boolean search, and
first-order matching remain substantial. PRD001 still spends 45.1 million
kernel steps in preparation. Declaration lookup during formula parsing still
scans the selected signature, and several recursive normalization operations
have no general linear-time guarantee. The complete challenge/metadata remains
resident; this is not a streaming input reader.

Reproduce the input-size experiment without Vampire or Isinglass:

```sh
python3 tptp/benchmark-preparation.py --output build/tptp/preparation-scaling
```

This pads a fixed three-clause refutation with distinct unused predicates and
constants. Increasing padding from 256 to 16,384 statements increases
preparation from 129,154 to 138,774 steps. At 16,384 statements, indexed source
import takes about 0.42 seconds, versus 11 seconds before the two name-index
changes. `--prover PATH` compares a saved executable; `--sliced` measures compact
export. Every successful result is independently checked.

For preparation proof-call profiles, set `MICROMATH_PROFILE=1`. To profile one
IR record, set `MICROMATH_PROFILE_STEP=f76`; optionally add
`MICROMATH_PROFILE_SAMPLE=350000` to inspect the call stack enclosing that
record's 350,000th generated kernel instruction. For sliced
export provenance, set `MICROMATH_EXPORT_PROFILE=1`; TPTP tags are 1=model setup,
2=formulas, 3=CNF, 4=output retractions, 5=global lemma builds, 6=symbol-specific
lemma builds, and 0=foundation/replay outside those scopes. Executed, duplicate,
and retained fact counts distinguish repeated derivations from dead work.

### Direct proofs under the negated challenge

IR replay now keeps `C = !challenge` as the common antecedent (applied to the
packed model data). Balanced conjunction descent proves `C => statement` only
for required input, typing and domain statements. Internally these facts use
the equivalent meet form `C = and(C,statement)`. There is no selected-premise
conjunction, second extraction pass, or subset-guard discharge at the end.
The original balanced challenge is unchanged.

The interpretation itself is independent of C. The retraction selects a domain
member or a choice witness; predicates apply to projected arguments, and
functions additionally project their outputs. Consequently output-retraction
laws follow directly from idempotence. Domain nonemptiness and typing are
consumed individually under C when proving that this interpretation agrees
with the input. This avoids proving roundedness or context transport for the
whole challenge, including unused statements. The standalone reusable
`tptp/preprocess` retains its guarded interpretation and additional facts.

The change also removes the common fallback used by the former exact
unit-equality optimization. Equality rewriting now keeps its antecedent.
The conditional congruence matcher was fixed to unfold both sides through
nested projected operators, including defined abbreviations. Extra-assumption
AVATAR modes use shared model-agreement lemmas instead of factoring the guard
into a parameterized context body. Automatic scheduling no longer claims
savings from unavailable exact-unit discharge.

Raw export, same saved challenge/IR pairs, compared with the intermediate
selected-conjunction implementation:

| Example | Selected conjunction | Direct guard | Direct preparation steps |
|---|---:|---:|---:|
| 16,384 unused premises | 0.16 s | 0.16 s | 16,572 |
| SWB011+1, AVATAR off | 0.22 s | 0.14 s | 155,832 |
| CSR115+40, AVATAR off | 1.32 s | 0.89 s | 230,920 |
| PRD001+1, AVATAR on | 32.83 s | 1.37 s | 1,915,147 |

PRD001's raw certificate shrinks from about 537 MiB to 32.8 MiB, and peak RSS
from 771 MiB to about 76 MiB. The distinct-unused-declaration scaling experiment
now takes 63,593 preparation steps at 256 unused inputs and 68,606 at 16,384;
replay stays at 1,941 steps. A separate regression adds alternating quantified
unused formulas: 256 versus 2,048 inputs takes 64,385 versus 67,001 preparation
steps, with both full challenges independently checked.

There is no general linear bound on selected FOF proof preparation. TOP027+1
regresses from about 1.9 to 7.5 seconds: formula matching grows from 4.6 million
to 19.5 million preparation steps. With `--match-budget=16384`, its checked
proof takes about 0.48 seconds (0.81 s at 65,536; 2.2 s at 262,144). A larger
search budget can delay a cheaper structural fallback; the global default
was not lowered because other problems may need it. The two ALG135/160 AVATAR-on cases still exhaust the
16-million Boolean budget. Both SWC032 modes remain unresolved, reaching the
300-second timeout with the previous extended matching budget.

`make -j8 check` passes, including 96 motive certificates, forced extra-model
AVATAR modes, malformed-proof rejection, and the new unused-quantifier
regression. The corpus result remains 268/272, plus all five stress cases.
Commands, measurements and remaining failures are recorded in
[audit-direct-guard-2026-11-08.json](audit-direct-guard-2026-11-08.json).

### Matching order and reusable reassociation lemmas

The subsequent matching audit resolves all four unfinished cases above:
**272/272 corpus refutations and all five stress examples now kernel-check at
the default budgets**, using `--raw`. Vampire and Isinglass are unchanged.

`fol_equal` first tries a small lazy match, then compares matching Boolean
connectives or quantified bodies at actual witnesses. The extended matching
budget remains available for comparisons without that structural route.
Replay formula alignment follows the same ordering. Previously, a large
speculative match could expand bodies on arbitrary environments even when
their equality needed only genuine bound-variable contexts. TOP027 spent
19.4 million preparation steps in this search. Its preparation now takes
447,691 steps; SYO678 drops from 217.0 million to 3.26 million.

ALG135/160 exposed a different problem: Boolean equality search enumerated
assignments for formulas that primarily differed in conjunction/disjunction
association. `boolean_associative_equal` now proves this with six small,
problem-independent semilattice schemas (left/right descent and reconstruction
for And/Or). It derives leaf inequalities by walking each tree, then rebuilds
the opposite tree and proves equality in both directions. Nested connective
congruence is supported, leaf order is preserved, and work is bounded when
traversing a shared DAG as a tree. Each associative region needs a linear
number of schema instances. The user challenge stays balanced; no global
conversion to a right-associated challenge is performed.

The regression test compares balanced trees with right spines under the raw
kernel recorder. After building the reusable lemmas, it performs no new Boolean
search:

| Leaves | And proof steps | Or proof steps |
|---:|---:|---:|
| 16 | 1,154 | 1,155 |
| 64 | 4,706 | 4,707 |
| 256 | 18,914 | 18,915 |

Observed raw-export results on the same saved challenge/IR pairs:

| Case | Previous result | Current result | Current total steps |
|---|---|---|---:|
| TOP027+1, off | 7.54 s | 0.31 s | 691,241 |
| SYO678-1, off | 76.12 s | 1.39 s | 3,503,093 |
| ALG135+1, on | Boolean budget exhausted at 16 million visits | 0.48 s | 1,266,949 |
| ALG160+1, on | Boolean budget exhausted at 16 million visits | 1.87 s | 5,468,002 |
| SWC032+1, off/on | 300-second timeout | 31.5 s each | 59.5 million each |

The current sweep used four case workers and overlapped the test suite; the
previous sweep used eight workers and increased some budgets. Kernel-step
counts provide the more stable comparison. Across the 273 previously checked
cases, total executed steps fall from 1.353 billion to 345.9 million (74.4%).
All 277 current raw certificates independently check, and `make -j8 check`
passes, including malformed-proof rejection and the new association tests.

There are remaining performance costs and regressions. SWC032 still uses
42.2 million preparation steps and roughly 17.4 million replay steps, with
741–759 MiB peak RSS. NLP143's total grows by 15.1% (its preparation improves,
but replay grows), and NLP204's by 5.8%. General matching and quantified
transport remain expensive; the reassociation bound does not apply to all
proof reconstruction. The 1,024-literal stress proof still needs 16.8 million
steps. Exact commands, binary hashes, per-case results and comparisons are in
[audit-matching-2026-11-08.json](audit-matching-2026-11-08.json).

### Sharing quantified comparisons

The next audit replaces the two recursive implication proofs used to compare
quantified formulas with **one comparison at a common witness**. The witness
is the counterexample to pointwise equality of the rounded bodies. Checked,
shared extensionality lemmas lift that equality through `All` or `Exists`;
rounding lemmas preserve the semantics of arbitrary, possibly unrounded bodies.
No extensionality or pair-eta axiom is added.

A separate three-argument lemma constructs the evaluated equality directly
from the two body evaluations. It avoids re-evaluating both bodies and asking
the matcher to rediscover rounding/distribution identities. Both the core FOL
comparator and TPTP formula alignment use this path. Preparation reuses the
same global extensionality lemmas. Speculative normalization of entire rebased
bodies has been removed.

Matching still starts small. A pure congruence/context traversal that exhausts
its visits can retry with geometric growth, within the configured visit budget.
An actual mismatch stops immediately. Definition unfolding or transport of a
defined operator prevents these retries: unrestricted retries made SWC032
expensive again. Visit budgets are not strict bounds on generated kernel steps.

The new nesting regression compares alternating quantified conjunctions with
opaque predicates equal only on extended pair environments. With shared
recipes and the usual proof cache, generation takes 14,335 steps at depth 64,
33,547 at 128, and 79,920 at 256. Without the selective retry, depth 256 needed
4,110,079 steps. This is a measured scaling regression, not a general linear
complexity guarantee. The tests also cover sharing disabled, unrounded bodies,
callback failure, unequal predicates, and independent raw kernel replay.

The shorter scratch scopes exposed a TPTP normalization-cache lifetime bug.
Cache entries now own copies of their certificates, protecting both temporary
proofs and borrowed library laws. Binder schema instantiation also preserves
named foundation constructors when recipe sharing is disabled.

All **272 corpus refutations plus five stress cases** still kernel-check with
`--raw` at default budgets, and `make -j8 check` passes. Across these 277 cases,
total generation falls from 471,622,083 to 275,636,858 steps (41.6%). Representative
changes relative to the matching audit above:

| Case | Previous generated steps | Current generated steps |
|---|---:|---:|
| SWC032+1, off | 59,515,374 | 5,198,155 |
| NLP143+1, off | 8,688,442 | 6,414,274 |
| NLP204+1, off | 38,233,545 | 27,356,516 |
| LCL652+1.001, on | 24,362,443 | 8,137,943 |
| CAT026+1, on | 17,694,104 | 4,640,746 |

SWC032 preparation falls from 42,161,999 to 2,479,609 steps, and replay from
17,353,375 to 2,718,546. The raw run takes about 2.31 seconds and 104 MiB peak RSS,
versus 31.5 seconds and 741 MiB previously. Its raw certificate shrinks from
728 MiB to 57.8 MiB. Timings overlap other work; kernel-step counts are the
stable comparison.

With optimization enabled, SWC032 retains **1,172,976 steps / 12,094,681 bytes
(11.5 MiB)**, versus 6,561,756 steps / 64.2 MiB before. Generation took 3.45 seconds
and 270 MiB peak RSS; the optimized certificate independently checked in
0.11 seconds. Raw export remains preferable when avoiding proof-history memory.

Remaining costs include NLP204 (27.4 million generated steps), wide-clause
assembly (16.8 million steps at 1,024 literals), and unused construction work:
SWC032's optimizer still removes about 77% of generated steps. Applying the
fully generic projection schema to nested quantifiers still exhausts matching,
so their direct transport path remains. These are Micromath reconstruction
costs; this audit makes no changes to Vampire or Isinglass.

Exact commands, binary hashes, before/after results, scaling measurements and
optimized-certificate measurements are in
[audit-quantifier-sharing-2026-11-08.json](audit-quantifier-sharing-2026-11-08.json).

### NLP204 formula alignment and model contexts

NLP204+1 has a 374,869-byte Isinglass IR and 64 replayed records. Its expensive
part is preprocessing reconstruction, especially flattening and pure-predicate
removal. Ten records (`f74`–`f82` and `f159`) previously generated 24,580,937
kernel steps. This audit addresses Micromath costs; the Vampire proof and
Isinglass IR are unchanged.

Formula alignment now exposes structure before general matching, caches
checked equalities, and aligns associative regions through their leaves.
A checked leaf-comparison callback lets the shared Boolean association lemmas
handle quantified leaves without repeatedly converting suffixes to spines.
Identical subtrees stay opaque. The user challenge remains balanced.

The largest remaining normalization cost was eager traversal of whole witness
contexts. The ordinary model now tries demand-driven exact comparison first,
before normalizing both contexts. Updated AVATAR models still require their
explicit projection reductions first: trying a generic transport law on the
update itself fails. The extra-assumptions regression suite covers this case.

Measurements below use the same saved input, default budgets, and sequential
runs of frozen before/after executables. Every certificate independently checks.

| NLP204+1 measurement | Before | After |
|---|---:|---:|
| Preparation steps | 1,259,766 | 1,259,766 |
| Replay steps | 26,096,750 | 5,592,815 |
| Total generated steps | 27,356,516 | 6,852,581 |
| Raw generation time | 9.95 s | 2.15 s |
| Raw peak RSS | 410 MiB | 104 MiB |
| Raw certificate | 308.3 MiB | 76.7 MiB |
| Optimized certificate steps | 5,529,292 | 2,756,600 |
| Optimized certificate size | 62.6 MiB | 26.8 MiB |

Optimized generation now takes 3.89 seconds and 439 MiB peak RSS; checking
takes 0.25 seconds. Raw export avoids the optimizer's proof-history memory.
The ten expensive records fall to 4,800,218 steps. Export still removes
4,095,981 instructions (60%): 3,841,485 duplicates and 254,496 unused unique
facts. Avoiding those repeated constructions, and the unchanged preparation
cost, remain useful targets.

All **272 corpus refutations plus five stress cases** pass with `--raw` at
default budgets, and `make -j8 check` passes, including the optional AVATAR
model modes. Corpus generation falls from 275,636,858 to 209,492,529 steps
(24%). The matching strategy has a measured tradeoff: LCL652+1.001 with AVATAR
increases from 8,137,943 to 9,042,349 steps (11.1%). Restoring a speculative
quantifier probe helps that case but raises NLP204 to 10.4 million steps;
smaller probes did not improve both. No general linear-complexity claim is made
for callback proofs or fallback matching.

The new Boolean association regression, including distinct checked leaf
equalities, takes 1,410 / 5,730 / 23,010 steps at 16 / 64 / 256 leaves. The TPTP
integration regression uses the reassociated quantified input in an actual
refutation and kernel-checks both clause and guard modes; input alignment
takes 3,488 / 5,480 / 13,448 steps at 8 / 32 / 128 leaves.

Exact commands, hashes, export profiles, experiments and all corpus results:
[audit-nlp204-2026-11-08.json](audit-nlp204-2026-11-08.json).

### Avoiding repeated proof construction

TPTP replay can optionally reuse immutable reflexivity proofs and share applications
and complete lemma instantiations within each input statement or IR inference.
An ordinary memo-table hit can borrow an immutable shared copy instead of
emitting another copy instruction. Repeating a complete instantiation skips
its intermediate substitutions too. All reused statements were established
by kernel rules; the kernel and Isinglass are unchanged.

The instance key includes the source theorem's statement, substitution,
constructor vocabulary generation and normal-form mode. It does not use a
mutable theorem slot as identity. Metadata changes invalidate normal-form
lookups. Instances with supplied facts or earlier batch conclusions still
process those facts before considering exact-result reuse, preserving the
caller's chosen output representation.

`--sharing-budget=N` controls admission. It now defaults to **0**, favoring
the targeted substitution memo described below. The measurements in this
section used **32768**, the initial broad-sharing default. The
global reflexivity cache retains at most N additional identities (besides X
and Y); each statement or
inference separately retains at most N shared proof results and N instance
keys. Entries remain immutable until their scope ends. A full cache continues
serving existing entries and derives other results normally. Zero disables
admission. These are adjustable memory/performance budgets, **not limits on
clause width, formula depth, or accepted proof size**. The default is an
empirical compromise, not a mathematical threshold or claimed optimum.

All 272 corpus refutations and five stress cases independently kernel-check
with `--raw`. Their total generated steps fall from **209,492,529 to
142,559,856 (32%)**, with no case increasing. Representative default results:

| Case | Previous generated steps | Shared generated steps |
|---|---:|---:|
| ALG160+1, AVATAR on | 5,453,946 | 3,380,271 |
| NLP204+1, AVATAR off | 6,852,581 | 5,077,351 |
| SWC032+1, AVATAR off | 3,385,736 | 2,330,080 |
| LCL652+1.001, AVATAR on | 9,042,349 | 6,803,114 |
| SYO525+1.015, AVATAR off | 13,221,401 | 10,486,486 |
| Width 1024 stress | 16,828,744 | 12,164,761 |

Sequential measurements of frozen executables show NLP204's raw certificate
shrinking from 76.7 to 60.3 MiB, generation taking 2.24 to 2.33 seconds, and
peak RSS rising from 104 to 115 MiB. SWC032's raw certificate shrinks from
36.9 to 27.9 MiB, generation takes 1.53 to 1.65 seconds, and RSS rises from
52 to 62 MiB. This reduces certificate traffic without a consistent runtime
gain: hash lookups and retention also cost time and memory. The optimized
NLP204 and SWC032 certificates retain exactly the previous step and byte
counts, because the export optimizer already removed these duplicates.
The width-1024 case has a runtime regression: across three runs of each
version, median raw generation rises from 11.59 to 14.14 seconds despite
28% fewer instructions. LCL652's corresponding medians are 4.15 and 4.21
seconds. Reducing lookup overhead on wide proofs remains an optimization gap.

Raising the budget to 131072 reduces NLP204 to 3,957,733 steps / 48.7 MiB raw
output, at 2.47 seconds / 151 MiB RSS. SWC032 reaches 1,381,088 steps / 17.4 MiB,
at 1.54 seconds / 74 MiB RSS. Larger budgets can be useful for reducing output,
but are not automatically faster. Broadly caching cheap one-instruction
equality and substitution intermediates was also tested and rejected: it
adds lookup overhead and crowds out more valuable results.

Remaining duplicates include work across scope boundaries, work after the
admission budget fills, and low-level operations that do not consult these
caches. Unused unique derivations are a separate remaining cost. `--raw`
still streams instructions without retaining the full proof history.

`make -j8 check` passes. New regressions cover exhausted/zero budgets,
scratch reset and scope ownership, ordinary-cache eviction, mutable source
slots, metadata and vocabulary changes, supplied normalization facts, and
earlier batch conclusions; their raw streams also replay in the kernel.
Exact commands, binary hashes, measurements, export profiles and corpus
results are in [audit-dedup-2026-11-08.json](audit-dedup-2026-11-08.json).

### Sharing bound-environment substitutions

The default now memoizes a specific operation: exposing the next outer
structure of `body ** environment` during first-order comparison. A single
comparison often encounters that same substitution while matching it against
different target expressions. Previously each target could trigger another
derivation of context distribution, associativity, lift and projection laws.
Their checked reduction is now built once and reused within that comparison
attempt. This does not eagerly normalize whole formulas or witness bodies.

The memo grows with the distinct substitutions visited and is released at
the end of the attempt, including on failure. It has no fixed admission
limit. Matching work budgets and explicit unfolding boundaries still apply.
Only scratch results are adopted; mutable cache slots and library-owned
theorems are not taken over. If the final result belongs to this local memo,
one checked copy transfers it to caller scratch before releasing the memo.

This is implemented in the shared first-order comparison code, so other
callers benefit too. TPTP's broad duplicate-proof sharing is now opt-in;
`--sharing-budget=32768` can combine it with the targeted memo. Inactive broad
sharing also avoids constructing whole-instantiation cache keys.

Compared with the implementation before broad sharing, with broad sharing
disabled in both cases:

| Case | Previous generated steps | Targeted generated steps |
|---|---:|---:|
| NLP204+1, AVATAR off | 6,852,581 | 6,080,446 |
| SWC032+1, AVATAR off | 3,385,736 | 2,204,966 |
| LCL652+1.001, AVATAR on | 9,042,349 | 6,419,105 |

SWC032 preparation falls from 2,479,609 to 1,347,222 steps; LCL652 preparation
falls from 3,964,007 to 1,995,372. Across all 272 corpus refutations and five
stress cases, generated work falls from **209,492,529 to 190,541,161 (9%)**;
no case increases. Every raw certificate independently kernel-checks.

Sequential frozen-binary measurements give NLP204 **2.19 to 1.98 seconds**
at unchanged 104 MiB peak RSS, and SWC032 **1.55 to 1.23 seconds** at unchanged
52 MiB. Their optimized certificates retain the previous step/byte counts:
the change avoids construction of duplicates that export already removed.
LCL652 takes 3.55 to 2.77 seconds, with peak RSS approximately 117 MiB.
Broad sharing still produces smaller raw streams on many cases; the targeted
default favors construction time and memory. Wide-clause reconstruction is
essentially unchanged in step count and remains a separate optimization target.
The width-1024 raw run takes 10.70 seconds in the reference, 12.79 with the
previous broad-sharing default, and 10.61 with the targeted default.

A regression with general caches disabled compares the same 12-level
environment substitution against two different targets: sharing reduces
1,400 steps to 745. It checks result lifetime, exhausted work budgets,
fresh unfolding boundaries, and independent raw replay. `make -j8 check`
passes, including the explicit nonzero sharing-budget modes.

Experiments with prepared wrappers around the existing context axioms made
proofs larger and were not retained. Those axioms already provide short
generic lemmas; sharing their repeated concrete environment reductions was
more useful. Exact measurements and all corpus results are recorded in
[audit-context-substitution-2026-11-08.json](audit-context-substitution-2026-11-08.json).

### Reusing structural and quantifier proofs

The next optimization pass keeps broad sharing disabled (`--sharing-budget=0`)
and changes the derivations themselves. The kernel, balanced user challenges,
Vampire proofs and Isinglass IR are unchanged.

* Object and rounded evaluation now visit each distinct body/environment pair
  once within an evaluation. The two bodies of a quantified comparison share
  this scope. Separate tables preserve the distinction between rounded and
  object values; nested public calls keep independent folding policies. These
  disposable proof tables grow with visited substitutions and release their
  reservations on return.
* Boolean alignment uses ordinary congruence when the association tree already
  matches. It still checks every changed leaf, but avoids constructing two
  semilattice proofs of the whole region.
* Quantifier roundedness, universal counterexamples, universal elimination,
  and rebasing at a witness use prepared checked schemas. Their predicate
  arguments remain opaque. Five representative calls fall from 2,774 direct
  steps to 81 warm schema steps with the general proof cache disabled.
* Choice equality reuses its two object evaluations through a checked
  equality-evaluation lemma, avoiding another evaluation and alignment of
  their compound equality.
* The TPTP interpreter indexes live variable/hypothesis bindings and restores
  shadowed entries when scopes close. A pass over many hypothesis references
  no longer scans the complete binding stack for each reference. This changes
  lookup work, not the generated certificate.

Against the preceding targeted-substitution implementation, generated raw
steps are:

| Problem | Before | After |
|---|---:|---:|
| NLP204+1, AVATAR off | 6,080,446 | 4,655,006 |
| SWC032+1, AVATAR off | 2,204,966 | 1,975,179 |
| LCL652+1.001, AVATAR on | 6,419,105 | 5,689,301 |
| ALG160+1, AVATAR on | 5,446,986 | 5,442,573 |
| SYO525+1.015, AVATAR off | 13,158,625 | 13,034,173 |
| 1,024-literal CNF stress case | 16,828,710 | 16,828,710 |

All **277 raw certificates independently kernel-check**. Their combined work
falls from **190,541,161 to 177,380,202 steps**, saving **13,160,959 (6.9%)**;
no case increases. `make -j8 check` passes. A broader arithmetic test exposed
an imported application made before its operator was registered as unary;
evaluation now explicitly proves the bridge to its canonical diagonal alias.
Object, rounded and composition alias regressions cover this case.

These changes also reduce the proofs retained by the export optimizer:

| Problem | Optimized steps before | After | Bytes before | After |
|---|---:|---:|---:|---:|
| NLP204+1, off | 2,756,600 | 2,182,824 | 28,083,948 | 22,330,820 |
| SWC032+1, off | 717,317 | 610,215 | 7,237,959 | 6,166,672 |
| LCL652+1.001, on | 2,082,123 | 1,672,148 | 21,016,313 | 16,901,593 |

Sequential raw measurements give NLP204 1.94 to 1.70 seconds at roughly
104 MiB peak RSS, and LCL652 2.71 to 2.55 seconds with peak RSS falling from
117 to 106 MiB. SWC032 is essentially unchanged in runtime (1.18 versus
1.21 seconds), despite its smaller proof. Width 1024 takes 10.47 versus
10.31 seconds; binding indexing does not remove its proof-construction cost.
All 18 certificates from the before/after raw and optimized measurements
were independently checked. These are single-run measurements, not claimed
statistically significant speedups for the nearly unchanged cases.

The regression for shared evaluation has object-DAG costs of 234, 414 and
594 steps at depths 3, 6 and 9 with general caches disabled. Each layer
references its predecessor twice through distinct parents. Matching Boolean
trees of 16/64/256 leaves now need 131/515/2,051 steps, including the checked
leaf changes and without truth-table search.

There is still substantial removable work. NLP204 executes only 64 Isinglass
records but needs 3,810,349 replay steps. Export profiling identifies
2,226,120 exact duplicate facts and 246,062 unused unique facts across its
whole 4,655,006-step construction. These are remaining opportunities for
specific substitution/transport lemmas, not evidence that all those steps
are necessary. Wide-clause replay still splits and rejoins every literal in
each intermediate clause; incremental clause proofs remain a separate target.
SYO525 has a different scale: its 32,822 replay records average about 362
kernel steps each, so millions of steps there are less surprising.

Generic-pair comparison of quantified bodies and a bounded speculative
body-comparison probe increased work on the important benchmarks and were
not retained. Exact commands, hashes, experiments and validation results are
in [audit-structural-lemmas-2026-11-08.json](audit-structural-lemmas-2026-11-08.json).

### Structural preprocessing consequences (2026-11-09)

The next pass shortens the retained proofs, not just the work discarded by
export. The Vampire proof, Isinglass IR, balanced challenge and kernel are
unchanged. Broad proof sharing remains disabled.

Some Isinglass records expand double-negation removal, predicate weakening,
or negation normal form into a natural-deduction proof of the entire formula.
Micromath now first tries to prove the conclusion directly from the record's
single formula parent. `formula-order.c` plans structural implications without
emitting proof instructions, then builds a checked order proof `A = And(A,B)`.
It handles conjunction/disjunction inclusion, connective variance, double
negation, and monotonicity of both quantifiers. A bounded second attempt uses
checked negation normal form equalities. Unsuccessful attempts fall back to
the existing IR interpreter; neither the record's name nor its claimed
inference rule grants a theorem.

The new quantifier order combinator lifts an **unconditional** body order
through a quantifier while keeping the bodies opaque. It uses universal
conjunction distribution, or existential introduction at the existing choice
with a checked `let` congruence. It does not evaluate the whole formula at
fresh comparison witnesses. Small connective schemas are prepared on distinct
formal parameters, so overlapping or repeated concrete arguments cannot hide
their logical structure during Boolean abstraction.

Each implication pair is planned and proved once per attempt; each signed
formula DAG node is normalized once. These are local, concept-specific tables,
not an elementary-proof cache. Search has a 16,384-pair/node budget and uses
the existing proof-depth limit. Exhaustion only declines the shortcut. The
number of distinct implication pairs can still be quadratic in the two input
sizes; no general linear-time claim is made for arbitrary inclusion searches.

| Problem | Generated steps before | After | Retained steps before | After |
|---|---:|---:|---:|---:|
| NLP204+1, AVATAR off | 4,655,006 | 1,765,520 | 2,182,824 | **729,022** |
| LCL652+1.001, AVATAR on | 5,689,301 | 3,687,459 | 1,672,148 | **1,120,960** |
| SWC032+1, AVATAR off | 1,975,179 | 1,954,223 | 610,215 | 602,134 |

NLP204's retained certificate shrinks **66.6%**, from 22,330,820 to 7,384,847
bytes; LCL652's shrinks **33.0%**, from 16,901,593 to 11,314,690 bytes. NLP204
`f74` falls from 359,110 to **24** generated steps; its `f159` falls from
337,482 to **7,222**. LCL652 `f5` falls from 341,395 to **11,368**, and `f7`
from 556,468 to **1,423**. These were avoidable reconstruction costs, not
evidence of intrinsically long proofs.

All **277 raw certificates independently kernel-check**, and `make -j8 check`
passes. Total generated work falls from **177,380,202 to 159,320,479 steps**
(10.2%). Eight cases increase by only 15–71 steps; declined normalization
attempts and shared-lemma/cache changes can add small costs. The new regression
covers both quantifiers, negative/contravariant cases, overlapping arguments,
bounded failure and scratch cleanup, with recipes disabled and enabled. Shared
formula DAGs at depths 3/6/9/12 require 1,575/3,063/4,518/5,973 steps with the
general proof cache disabled; all emitted instructions independently replay.

Sequential before/after runs measure NLP204 raw generation at 2.08/1.17 seconds
and 104/56 MiB peak RSS, and LCL652 at 2.87/2.05 seconds and 106/61 MiB. Sliced
generation takes 3.95/1.53 seconds for NLP204 and 4.24/2.99 for LCL652. These
are single-run measurements; certificate lengths are the primary result.

The remaining large costs have not been justified as necessary. Input
preparation is unchanged: 844,657 generated steps for NLP204 and 1,898,167 for
LCL652. NLP204 `f82` still needs 323,220 steps: it removes an outer conjunct
and merges an outer binder with an eleven-variable tuple binder, changing the
balanced tuple layout. That requires a binding/tuple transport proof beyond
the new pointwise order rules. Skolem reconstruction, wide-clause assembly
and the large-record-count SYO525 proof also remain separate targets.

Commands, hashes, all corpus outcomes, and 18 independently checked sequential
measurements are in
[audit-structural-consequences-2026-11-09.json](audit-structural-consequences-2026-11-09.json).

### Planned binder alignment and tuple witnesses (2026-11-09)

The next reduction changes Micromath reconstruction, with the kernel,
Isinglass IR and balanced challenges unchanged. Broad elementary-proof sharing
remains at its default `--sharing-budget=0`.

* Expected FOL equalities now plan context reductions and congruences before
  deriving them. A local hash table shares each distinct relation and its
  successful proof. Failed branches can create term definitions, but do not
  construct their speculative equality proofs. Cutoffs and changes in folding
  policy use the ordinary checked matcher; they do not reject larger inputs.
* Quantified comparisons first try exact equality of their bodies. When that
  succeeds, ordinary binder congruence replaces evaluation at a fresh comparison
  witness. Otherwise the existing checked extensionality path remains available.
  Preparation also uses this planner directly, avoiding a redundant small
  speculative comparison first.
* Existential projection/flattening consumes whole balanced tuple blocks. It
  follows a syntactically checked path through conjunctions and existential
  blocks, collects the witnesses, and introduces the target tuple once. Other
  binder layouts still use the general interpreter.
* A closed positive existential block already proved under the common guard
  can supply a consecutive Skolem chain from one tuple witness. Each subsequent
  residual must match exactly. The memo retains the checked body fact and its
  latest spelling, so already replaced constants are not reconstructed again.
  Parameterized and negative Skolem definitions retain their existing path.
* Predicate abbreviation changes can use an optional checked definitional
  alignment instead of interpreting an expanded natural-deduction proof.

These are actual retained-certificate reductions, measured after optimization:

| Problem | Generated before | After | Retained before | After | Retained reduction |
|---|---:|---:|---:|---:|---:|
| NLP204+1, AVATAR off | 1,765,520 | 1,148,708 | 729,022 | **512,413** | **29.7%** |
| LCL652+1.001, AVATAR on | 3,687,459 | 1,609,273 | 1,120,960 | **674,072** | **39.9%** |
| SWC032+1, AVATAR off | 1,954,223 | 1,011,409 | 602,134 | **491,563** | **18.4%** |

The corresponding certificate sizes are 5,145,590, 6,784,712 and 4,942,082
bytes. NLP204 preparation falls from 844,657 to **593,602** generated steps;
LCL652 preparation falls from 1,898,167 to **670,191**. NLP204 `f82` falls from
323,220 to **39,049** steps, and LCL652 `f13` from 362,215 to **44,153**.
NLP204's twelve-member Skolem chain uses one tuple and eleven reused witnesses.

All **277 raw corpus certificates independently kernel-check**, and
`make -j8 check` passes. Total corpus generation falls from 159,320,479 to
**147,060,431** steps, saving **12,260,048** (7.7%). The only generated-work
increase is NLP080-1-off: 599,563 to 605,302 steps (+0.96%); its retained
certificate is unchanged at 293,472 steps and 2,913,980 bytes.

The new raw-replay regression exercises both quantifiers, recipes disabled and
enabled, genuine mismatches, off-pair extensionality, scratch cleanup and shared
formula DAGs. DAG depths 3/6/9/12 require 63/72/81/90 steps without recipes and
53/62/71/80 with recipes, with the general proof cache disabled in this test.
Existing quantified-comparison tests retain linear scaling through depth 256
(55,264 steps). Two additional small refutations cover three-member Skolem
sharing and existential-block flattening; the latter is an actual Vampire /
Isinglass export. Corrupted shared Skolem claims and antecedents are rejected.
The broader tests also independently replay Cantor–Bernstein at **45,436**
retained steps; its profiling sample was moved earlier because the previous
sample index was beyond the shorter generated proof.

All 22 unique sequential before/after certificates also independently check.
LCL652 raw generation takes 2.25/1.10 seconds before/after, with 62/39 MiB
peak RSS; sliced generation takes 3.06/1.49 seconds and 230/125 MiB. NLP204
raw generation takes 0.95/0.88 seconds and 56/30 MiB. These are single-run
measurements; the certificate lengths are the primary result.

These results still do not establish that the remaining long proofs are
necessary. Wide-clause construction and the large-record-count SYO525 case
barely improve. Nested model transport and parameterized Skolem reconstruction
also remain substantial. Alignment planning has a bounded relation search;
there is no claim of linear complexity for arbitrary pairs of formulas.

Exact commands, binary hashes, corpus results and sequential measurements are
recorded in
[audit-binder-planning-2026-11-09.json](audit-binder-planning-2026-11-09.json).

### Persistent clause paths from the basic SAT replayer (2026-11-09)

Ground unit resolution now preserves the clause tree between records, using
the basic SAT backend's checked signed split/join laws and cached argument
packing. The SAT filter backend is not involved. The challenge stays balanced;
deleting a literal preserves the remaining subtrees instead of rebuilding a
new balanced tree and splitting all its leaves on every record.

A syntax pass recognizes a closed unit continuation and checks the unchanged
literal sequence, hypothesis annotations and distinct binder names. The unit
continuation is still replayed normally. Under the negated result clause,
checked split/join steps reconstruct the negated source along just the deleted
leaf's path. Combining it with the source fact proves the result. There are
no new axioms, trusted inferences, or changes to Isinglass or the kernel.

Reference-counted clause nodes retain their checked shapes and SAT argument
packing across consumers. Full ordinary clause applications can consume the
inherited tree directly. Partial/first-class applications obtain a proved
canonical view on demand; other inference shapes use the existing interpreter.
The shortcut currently requires closed clauses and no AVATAR split symbols.

| Stress case | Replay steps before | After | Retained steps before | After |
|---|---:|---:|---:|---:|
| 512 literals | 4,052,985 | **160,094** | 1,348,832 | **246,250** |
| 1,024 literals | 15,985,223 | **330,846** | 4,847,871 | **496,415** |

The 1,024-literal retained certificate shrinks **89.8%**, from 61,601,890 to
**5,226,221 bytes**. Including the unchanged 838,103 preparation steps, raw
generation falls from 16,823,326 to **1,168,949**. Its 1,023 incremental
resolutions visit only **5,120 branches**. Doubling width now approximately
doubles replay work, rather than quadrupling it. The proof work for a deletion
is bounded by the inherited tree depth. Reading the explicit literal and
continuation lists still takes work proportional to their size, with an
additional sort of binder names; the incoming chain itself has quadratic size.

`make -j8 check` passes, including raw and optimized kernel replay of clause
paths with both literal signs, first/last/middle/random deletion, shared
subtree lifetimes, reordered consumers and first-class canonical conversion.
Three altered clause paths are rejected. The width-16/64/256 regression takes
5,166/18,782/77,662 replay steps and checks subquadratic scaling.

All **277 raw corpus certificates independently kernel-check**. Total
generation falls from 147,060,431 to **127,507,688**, saving **19,552,743**
steps. There are 52 decreases and two small increases: PRO017+4 with AVATAR
off/on generates 35/80 more steps. Most of the saving is in the wide-clause
stress tests; both PRO017 optimized certificates have unchanged step and byte
counts. All 16 sequential before/after certificates independently check.
Width-1,024 optimized generation takes 14.54 seconds before and 3.84 seconds
after, with peak RSS falling from 1,056,104 to 344,348 KiB. Raw generation
takes 10.22/3.54 seconds. These timings are single observations after the
corpus and full test jobs finished, not statistical estimates.

SYO525 and its long counter-transition chain are unchanged;
general resolution, quantified clauses and preparation costs remain separate
optimization opportunities.

Commands, binary hashes, corpus outcomes and sequential before/after raw and
optimized measurements are recorded in
[audit-clause-paths-2026-11-09.json](audit-clause-paths-2026-11-09.json).

### AVATAR assumption propagation and conflict discharge (2026-11-09)

ALG160's propositional replay now uses the basic SAT signed unit laws directly.
A recognized unit-by-contradiction continuation consumes the source clause and
existing exclusions without opening and closing a temporary guard. Its clause
shape and packed SAT arguments are retained for reuse. Literal positions,
annotations and continuation binders are checked before selecting this path;
other proof shapes retain the interpreter. Negative hypotheses also pass an
already available assumption directly to an explicitly matching continuation.
These are specific checked proof transformations, with broad sharing still off.

Guard-mode conflict discharge now splits the negated result clause, assembles
its sorted assumption set and contradicts the checked branch result. This
avoids general Boolean equality on the entire conjunction/disjunction. The
components remain opaque. Sorted assumption lookup uses binary search instead
of scanning the guard for every literal. Imported branch facts get their own
clause trees rather than sharing trees from a different model. The existing
double-negation shortcut now falls back to component transport when an explicit
annotation names a different model; this fixes mixed-sign component chains in
forced guard mode.

The challenge, Isinglass, kernel and trust boundary are unchanged. All following
ALG160 measurements use the same AVATAR-on IR and default budgets:

| Metric | Clause before | Clause after | Guard before | Guard after |
|---|---:|---:|---:|---:|
| Preparation | 168,335 | 168,335 | 173,360 | 173,360 |
| Generated replay | 5,022,100 | **1,912,891** | 10,627,203 | **2,865,233** |
| Retained certificate | 1,591,321 | **893,943** | 3,301,269 | **1,420,635** |
| Certificate bytes | 16,027,670 | **9,001,799** | 37,515,313 | **14,381,581** |

Automatic selection uses clause mode for ALG160. Its retained proof shrinks
43.8%, while generated replay shrinks 61.9%. Propositional work falls from
3,833,885 to 996,426 steps across 1,441 records, with 17,024 direct unit
propagations. For example, `s1426` falls from 25,439 to 5,046 steps. Reusing
continuation assumptions reduces `f1193` from 55,421 to 2,361 steps.

There are still opportunities. Four long `$or` expansions, `f661`–`f664`, each
cost about 36,000 steps. In clause mode, first-order/bridge replay accounts for
838,676 steps. Forced guard mode still spends 1,744,604 there, including model
and guard transport. Its propositional work is almost identical to clause mode.
This supports using guards selectively for first-order rewriting rather than
moving every propositional assumption into a guard.

A synthetic wide conflict makes the remaining scaling difference explicit:

| Split assumptions | Clause replay | Forced guard replay |
|---|---:|---:|
| 16 | 7,479 | 46,925 |
| 64 | 24,999 | 222,959 |
| 256 | 95,079 | 1,760,086 |

The guard-mode width-64 case cost 1,151,591 steps before the structural discharge
change. Discharge and member lookup are now structural/linear and logarithmic,
respectively, but nested continuation guards and model transport still have
superlinear aggregate cost. The width-256 profile is dominated by proof
application construction and proposition transport. No general linear-scaling
claim is made for forced guard mode.

`make -j8 check` passes. `test-avatar-propagation.py` checks raw and optimized
certificates for unit chains, mixed-polarity components, wide conflicts, and
reordered/duplicate guard literals in both modes; six altered proofs are
rejected. The separate width-16/64/256 raw certificates also kernel-check.
All **277 raw corpus certificates** independently check. Total generation
falls from 127,507,688 to **122,672,743** steps: 143 cases decrease and six
increase by 9–119 steps. The six increases also independently check after
optimization; retained increases are 80–172 steps. Beyond ALG160, ALG135-on
saves 556,455 generated steps and SYN452-off/on saves 509,762/357,228.

Commands, hashes, mode comparisons and corpus outcomes are recorded in
[audit-avatar-assumptions-2026-11-09.json](audit-avatar-assumptions-2026-11-09.json).

### Prepared transitions, case trees and model assumptions (2026-11-09)

The next pass addresses four targets in sequence. All numbers below compare
against the preceding AVATAR-assumption implementation, using the same IR,
challenge and default budgets. No Isinglass, challenge or kernel changes are
involved, and the general proof-sharing budget remains zero.

1. **Repeated transitions (SYO525).** A binary source clause owns a prepared
   unit rule for each pivot actually used. Its checked previous-unit premise
   is supplied directly during specialization; there is no temporary
   contradiction mask or redundant instantiated source clause. Preparation is
   reserved for source clauses referenced by at least four records. Less-used
   clauses use the ordinary signed-unit path. Unit-premise continuations and
   eta-expanded exclusions also use their existing facts directly.
2. **Disjunction cases (ALG160).** A case tree that immediately refutes its
   leaves with existing complementary facts becomes a signed join tree.
   Branch hypotheses no longer accumulate in nested guards. Explicit types,
   inferred types and binder shadowing are respected. The four large records
   `f661`–`f664` fall from **143,977 to 8,197 generated steps**, a 94.3% cut.
   More general case branches retain the interpreter.
3. **Model assumptions.** Each split component lazily prepares a transport
   rule for each polarity consumed, in the bridge's original model. After
   branch specialization, two explicit kernel substitutions consume the
   assumption mask. This also avoids a general identity instantiation that
   repeatedly traversed the complete model expression. Mixed-polarity
   components are covered by raw and optimized regression certificates.
4. **More unit shapes.** Direct propagation now handles quantified source
   clauses, mixed guarded clauses, independent let premises and exclusion
   proofs independent of the selected hypothesis. A temporary syntax memo
   checks that independence; it stores no theorems. Unsupported let/continuation
   shapes are rejected before generating their premises. Full ground clause
   applications also retain their shapes and signed argument packing.

| Case | Generated replay before | After | Retained before | After |
|---|---:|---:|---:|---:|
| SYO525, AVATAR off | 11,883,188 | **5,165,299** | 5,767,727 | **3,834,865** |
| ALG160, clause mode | 1,912,891 | **1,655,963** | 893,943 | **853,181** |
| ALG160, guard mode | 2,865,233 | **2,228,679** | 1,420,635 | **1,241,365** |
| SYN452, AVATAR off | 1,837,769 | **1,591,306** | 912,914 | **854,149** |
| SYN452, AVATAR on | 1,041,005 | **940,688** | 535,613 | **521,692** |

Preparation is unchanged in these cases. SYO525's retained certificate shrinks
from 68,941,861 to **46,726,275 bytes**. Its 32,822 replay records still need
wide tuple instantiations, but 32,764 binary transitions now apply prepared
rules. Generated work averages about 157 steps per record instead of 362.
This does not establish a lower bound: compressing the source chain or its
state representation could reduce the proof further.

The many-split test now shows approximately linear forced-guard growth over
the measured range:

| Assumptions | Guard replay before | After | Clause replay after |
|---|---:|---:|---:|
| 16 | 46,925 | **42,422** | 7,479 |
| 64 | 222,959 | **149,766** | 24,999 |
| 256 | 1,760,086 | **582,699** | 95,079 |

At width 256, component definitions account for 317,167 steps and model entry
for 123,672, so the remaining cost is substantially outside continuation
nesting. Clause mode still has the smaller constant cost. Stronger guards
remain a selective tool for first-order rewriting, not the default for all
propositional work. The generalized unit path increases direct propagations
in SYN452-off from 2,648 to 3,301, although its many factoring/reordering
records remain. Its `f2`, `f4` and `f5` formula records still cost about
70,000, 62,000 and 42,000 steps respectively.

A new guarded-unit regression exposed a conjunction-helper corner case:
when the first consequent equals the guard, premise normalization could
collapse the requested conjunction target to the guard. `meet_conjoin` now
preserves the exact target by a checked rewrite. Opaque-value unit tests and
the guarded-unit certificate cover this case.

`make -j8 check` passes, including the new `test-replay-lemmas.py`: ten raw or
optimized transition/case/guarded-unit certificates independently check and
12 altered proofs are rejected. The many-split regressions check twenty
certificates and reject six altered proofs. All **277 raw corpus cases**
independently check: **227 decrease and none increase**. Total generation
falls from 122,672,743 to **107,042,734 steps**, including both AVATAR settings
where present. All ten before/after optimized benchmark certificates and six
final raw scaling certificates also independently check.

Commands, hashes, measurements and corpus outcomes are recorded in
[audit-replay-lemmas-2026-11-09.json](audit-replay-lemmas-2026-11-09.json).

### Remaining tuple, model and clause costs (2026-11-09)

This pass keeps the same challenges, Isinglass IR, kernel and default budgets.
The general proof-sharing budget remains zero. Measurements compare against
the preceding prepared-transition implementation.

* **Transition prefixes.** A prepared binary transition keeps a partial lemma
  for its current ground argument prefix. After four uses with that prefix,
  specialize it once and leave the balanced suffix free. Repeat on the suffix
  while at least eight arguments remain. Changing a prefix discards its old
  specialization and descendants; storage per transition is logarithmic in
  arity. Free object parameters are excluded to avoid capture by subsequent
  substitution. SYO525 builds 598 prefix lemmas and uses them 63,683 times.
* **Model agreement.** Object-congruence preparation now computes candidate
  substituted expressions without generating proofs merely to inspect their
  outputs. Temporary DAG maps share the syntax work and repeated congruence
  subproofs within one derivation. Only changing arguments need equality
  transport. Final equalities and operator refolding remain kernel-checked.
* **Model entry.** One branch-support lemma derives the restriction from
  `base & round(restriction & extra)`, consuming its checked rounding fact
  during instantiation. This replaces repeated implication/projection proofs
  at every branch entry.
* **Formula consequences.** Connective monotonicity and disjunction cases
  consume order premises directly. Coincident operands that simplify the
  requested target retain the exact-shape fallback. Three/four-leaf
  association changes use associativity; larger regions retain the existing
  linear semilattice algorithm. Formula conjunction elimination now uses the
  shared two-child descent already used by SAT.
* **Factoring and permutation.** Validate the hypothesis mapping, then reuse
  matching clause subtrees. Derive target exclusions on demand; repeated
  source literals share them. An unchanged view reuses its established fact.
  This handles 537 SYN452-off records, sharing 494 non-leaf branches, and 805
  ALG160 records. Other proof shapes continue through the interpreter.

| Case | Generated replay before | After | Retained before | After |
|---|---:|---:|---:|---:|
| SYO525, AVATAR off | 5,165,299 | **2,376,910** | 3,834,865 | **977,528** |
| ALG160, clause mode | 1,655,963 | **1,518,248** | 853,181 | **833,007** |
| ALG160, guard mode | 2,228,679 | **1,994,389** | 1,241,365 | **1,153,496** |
| SYN452, AVATAR off | 1,591,306 | **1,393,006** | 854,149 | **815,339** |
| SYN452, AVATAR on | 940,688 | **736,829** | 521,692 | **483,975** |

SYO525's retained proof falls **74.5%**, from 46,726,275 to **10,920,037
bytes**. Its source still contains 32,822 records: generation averages about
72 replay steps per record, and the complete retained certificate averages
30 steps per source record. These averages are measurements, not lower bounds.
Preparation at this stage remains 1,080,188 generated steps, including 640,835 in symbol
lemmas and 416,792 in formula preparation. That preparation and the gap between
generated and retained replay are the next substantial SYO525 costs.

The SYN452-off formula records `f2`, `f4`, `f5` decrease from
69,960/62,184/41,822 to **46,166/29,748/9,493** steps. Its remaining replay
is spread across ordinary resolution, instantiation and formula extraction;
the factoring shortcut is not a general resolution optimizer.

| Assumptions | Forced-guard replay before | After | Clause replay after |
|---|---:|---:|---:|
| 16 | 42,422 | **33,077** | 7,479 |
| 64 | 149,766 | **111,573** | 24,999 |
| 256 | 582,699 | **426,746** | 95,079 |

At width 256, component-definition cost falls from 317,167 to **200,930**,
and model-entry cost from 123,672 to **83,956**. Clause mode still costs
considerably less on this propositional stress test. No general linear
complexity claim is made beyond the measured widths.

All **277 raw corpus certificates** independently check. Total generation
falls from **107,042,734 to 100,201,779** steps: 271 cases decrease and six
increase. The increases are 148–4,705 generated steps. Separate optimized
checks of all six show two retained decreases and four retained increases:
MSC011-off/on add 288 each, and SEU127-off/on add 831 each, all below 1%.
The largest generation increase, SEV515-on, includes an additional formula
normalization; its retained proof decreases by 1,382 steps. New lemma startup
costs are not always amortized in short proofs.

`make -j8 check` passes. `test-replay-lemmas.py` independently checks sixteen raw/optimized
certificates and rejects eighteen altered proofs. New cases cover ground
prefix changes, free-parameter capture avoidance, repeated and reordered
mixed-sign literals, shared clause subtrees, and unchanged clause views.
The Boolean tests cover all five four-leaf association shapes in both
directions. All ten main before/after optimized certificates, six raw split
scaling certificates and twelve optimized regression measurements also check.

Commands, source/binary hashes, measurements and per-case outcomes are in
[audit-remaining-costs-2026-11-09.json](audit-remaining-costs-2026-11-09.json).

### Directional SYO525 preparation (2026-11-09)

Input preparation now plans which universal projection lemmas are actually
needed. A single positive universal premise is transported directly from its
known fact under `C = !challenge`. Repeated quantifier arities share a
forward-only projection lemma. If a conjecture or a nested formula also needs
the full equivalence, positive premises reuse that schema instead. Standalone
preprocessing still exports the full equivalences. This is a syntax demand
pass over the shared formula DAG, with no speculative proof generation or
new numerical tuning parameter.

Projected argument agreement and tuple typing are retained on their abstract
argument nodes. Constructing agreement for a tuple no longer first constructs
an unused equality for its unprojected version. These are specific reusable
proofs; the general sharing budget remains zero. Quantifier-presence queries
also share their syntax results over the DAG.

The same SYO525+1.015 challenge and 32,822-record Isinglass refutation give:

| Cost | Before | After |
|---|---:|---:|
| Generated preparation | 1,080,188 | **411,435** |
| Generated replay | 2,376,910 | **2,376,539** |
| Raw certificate | 3,457,098 | **2,787,974** |
| Retained certificate | 977,528 | **645,465** |
| Retained bytes | 10,920,037 | **7,529,094** |

Preparation falls **61.9%** and the retained proof **34.0%**. Preparation's
symbol-lemma cost falls from 640,835 to 19,809 steps; formula work is now
372,167 steps. A trial with smaller transition-prefix specializations reduced
generation slightly but enlarged the retained proof, so it was not kept.

Replay remains the main generation cost. The export profile's foundation/replay
tag executes 2,376,849 instructions, with 1,892,641 duplicates and 413,709 kept
facts. Duplicate substitutions account for 1,461,440 instructions and duplicate
projections for 389,442. These counts describe avoidable generation, not a
lower bound on certificate size. Further transition-instantiation work should
target those particular repeated derivations.

All **277 raw corpus certificates** independently check, and total generation
falls from **100,201,779 to 92,122,366** steps: 272 cases decrease, five are
unchanged, and none increase. `make -j8 check` passes. Twelve before/after
optimized certificates also check: SYO525, PRD001-on, KRS157-off/on, ALG160-on
and NLP204-off. Their retained counts decrease or remain unchanged; NLP204
falls from 508,195 to 498,811, while ALG160 remains 833,007. These optimized
comparisons cover the named cases, not every corpus member.

Commands, hashes, export counts and individual results are recorded in
[audit-syo525-preparation-2026-11-09.json](audit-syo525-preparation-2026-11-09.json).

### Direct CNF premises and scoped instantiation (2026-11-09)

The next pass removes waste in both proof generation and IR preparation.
All changes are in Micromath; the Isinglass exports, balanced challenges,
kernel rules and default budgets are unchanged (`--sharing-budget=0`).

* CNF inputs requested only as clauses are instantiated directly from the
  guarded source premise at projected objects. They no longer introduce a
  transformed universal formula just to eliminate it again. Formula consumers,
  mixed formula/clause consumers and standalone preprocessing keep the closed
  formula path. This cuts SYO678 preparation from 2,219,190 to **293,479** steps
  and SYN762 preparation from 932,241 to **178,978**.
* Repeated clause transitions prepare invariance lemmas for their fixed model
  and ground prefixes. For an eligible subterm `s`, the proved `s = s(Y,Y)`
  supplies arbitrary `s(arguments,Y)` with one checked substitution. Tuple
  projections are retained within the same template's lifetime. Supplied facts
  take precedence; affected regions use ordinary substitution. Template,
  constructor-vocabulary and theory-metadata changes invalidate the plan.
  Borrowed identities and unary laws are not adopted as owned projections.
* Clause applications consume the raw theorem directly instead of converting
  to an equality and back. Ordinary clause views prepare fixed-model plans only
  with at least four dependency consumers; other calls use ordinary raw
  instantiation. Substitution, recursive application and supplied-fact tables
  now use growing hash indexes, preserving first-fact precedence and previous
  conclusions. The old 128-entry application memo cutoff is gone. These are
  instance-local work tables, not a general cross-proof cache.
* IR application typing substitutes an entire quantifier block simultaneously,
  with an indexed parameter map and one DAG walk per block. It no longer scans
  the remaining type once per argument. Identity substitutions return at once;
  small child arrays use the stack, and interning copies names/children only
  for new nodes. This also fixes a Micromath normalization bug: arguments
  `x -> y, y -> x` could previously rewrite the inserted `y` again. The new
  regression uses an inferred continuation, is accepted by the Isinglass
  checker, fails in the old Micromath normalizer and independently checks with
  the new one.

Counts include preparation and replay; exported counts are optimized
certificates, measured separately from `--raw` generation:

| Problem / Vampire AVATAR | Executed before | Executed after | Exported before | Exported after |
|---|---:|---:|---:|---:|
| SYO525+1.015 / off | 2,787,974 | **2,088,772** | 645,465 | **640,878** |
| SYO678-1 / off | 2,422,712 | **493,708** | 1,335,068 | **218,998** |
| SYN762-1 / off | 1,505,222 | **737,363** | 782,218 | **319,623** |
| SYN452+1 / off | 1,659,183 | **1,649,812** | 815,339 | **812,006** |
| NLP204+1 / off | 1,105,535 | **1,102,942** | 498,811 | **498,732** |
| PRD001+1 / on | 2,003,326 | 2,003,707 | 1,106,983 | **1,105,302** |
| ALG160+1 / on | 1,677,505 | 1,677,505 | 833,007 | 833,007 |

Across **277 independently checked raw corpus proofs**, generation falls from
**92,122,366 to 75,040,711** steps (**18.5%**). There are 255 decreases, six
unchanged cases and 16 small increases; the largest increase is SYN452-on,
4,905 steps (0.49%). All ten expensive optimized comparisons independently
check; their retained counts decrease or remain unchanged. `make -j8 check`
passes, including 820 recipe checks with independent raw replay and the new
CNF mixed-consumer and simultaneous-substitution cases. Explicit guard-mode
ALG160 and NLP204 raw proofs also check.

Median measurements over three sequential raw runs on this machine:

| Problem | Wall seconds before / after | CPU seconds before / after | Peak MiB before / after |
|---|---:|---:|---:|
| SYO525+1.015 | 7.508 / **3.883** | 7.24 / **3.68** | 277.4 / **237.0** |
| SYO678-1 | 1.221 / **0.316** | 1.02 / **0.21** | 50.9 / **16.6** |
| SYN762-1 | 0.818 / **0.417** | 0.67 / **0.30** | 35.5 / **24.5** |

The proof reductions alone barely changed SYO525's runtime; sampling located
repeated type substitution in IR normalization, motivating the block operation.
A separate balanced-DAG lookup benchmark isolates the table complexity. Three
instantiations with 512/2,048/8,192/32,768 leaves and equally many supplied facts
take 0.0169/0.0841/1.1776/19.9015 CPU seconds before, versus
0.0013/0.0064/0.0198/0.1353 after. Kernel counts are identical:
1,551/6,159/24,591/98,319. Thus that speedup is lookup work, not fewer proof
instructions. Hash-table bounds are expected/amortized, not worst-case bounds.

There is still avoidable generation. SYO525's foundation/replay export tag now
executes 1,677,785 facts, including **1,198,227 duplicates**, down from 1,892,641.
Duplicate substitutions remain 980,396 and duplicate projections 176,173;
409,119 facts from that tag survive. Its small retained-proof change confirms
that this pass removes work the optimizer was already discarding. Further
factorization of parameter-dependent transition instances remains relevant;
these counts are not a justification that the executed proof must be this long.
PRD001 remains the largest retained certificate in this ten-case comparison,
with 1,105,302 steps, and its preparation still costs 1,388,225 steps.

Commands, binary/source hashes, raw and optimized measurements, lookup scaling,
regression evidence and the full corpus results are recorded in
[audit-instantiation-costs-2026-11-09.json](audit-instantiation-costs-2026-11-09.json).

### Function-model cancellation and tuple-half lemmas (2026-11-09)

The next preparation target was PRD001. Profiling found 775,075 steps in
239 conversions between the generic quantifier lemma's evaluated body and
the actual child equality. Much of this reopened source function definitions
to reconcile model data weakened past a binder and then rebased at a witness.
`fol_fold_function_data_begin` now enables a separately checked cancellation
lemma for this representation. It applies only to operators registered as
consuming their second argument as function data under an actual argument
binder. Ordinary binder folding retains its previous normal form. The lemma
is derived from each operator's definition; it neither assumes pair eta nor
identifies `keep(Id)` with `Id` on arbitrary inputs.

The next replay target was SYO525. A fixed-model template now identifies
subexpressions depending on only one half of its balanced parameter tuple.
For such a subexpression `s`, it proves a factorization of the form
`s(X,Y) = q(p0(X),Y)` (or `p1`). Instances of `q` are indexed by that half's
value, so changes to the other half do not repeat their derivation. The
prepared template owns these proofs and releases them with its scope;
constructor/metadata changes invalidate the plan. Supplied proof facts take
precedence, disabling factorization in affected regions. Model invariance and
nested tuple regions are reused when deriving a new half-instance. The
general sharing budget remains **zero**.

These are complementary optimizations: function-model cancellation accounts
for the preparation reductions, while tuple-half lemmas reduce SYO525 replay
from 1,677,541 to 1,489,667 steps. The existing repeated-prefix specialization
is still useful. Removing it in favor of tuple-half lemmas alone made SYO525
substantially larger, so it remains enabled. Retaining only the last
half-instance also missed recurring values; indexed half-instances avoid
that repeated derivation. Lookup tables grow with distinct values used by
that template and have expected/amortized constant lookup cost.

Same challenges and Isinglass proofs, default budgets and AVATAR planning:

| Problem | Raw generated before / after | Optimized retained before / after |
|---|---:|---:|
| SYO525+1.015-off | 2,088,772 / **1,759,066** | 640,878 / **535,600** |
| PRD001+1-on | 2,003,707 / **1,819,099** | 1,105,302 / **997,451** |
| SYO678-1-off | 493,708 / **437,485** | 218,998 / **172,211** |
| ALG160+1-on | 1,677,505 / **1,635,392** | 833,007 / **813,122** |
| SYN452+1-off | 1,649,812 / **1,610,192** | 812,006 / **787,292** |
| LCL652+1.001-on | 1,567,055 / **1,512,699** | 668,468 / **640,074** |
| SYN762-1-off | 737,363 / **694,943** | 319,623 / **293,309** |
| CAT026+1-on | 1,167,514 / **1,074,808** | 576,356 / **534,177** |
| NLP204+1-off | 1,102,942 / **1,056,287** | 498,732 / **482,260** |
| SWC032+1-off | 994,685 / **957,558** | 490,701 / **475,400** |

All **277 raw corpus proofs** independently check. Total generation falls from
**75,040,711 to 64,736,117** steps (**13.7%**). There are 276 decreases and one
increase: NLP080-on grows by 1,063 steps (0.24%). That increase also occurs
without tuple-half lemmas: the new function-model normal form saves preparation
but costs additional replay. Its optimized proof nevertheless falls from
195,680 to 175,573 steps; both certificates independently check. All ten
expensive optimized comparisons check too. `make -j8 check` passes, including
833 recipe checks with independent raw replay and 169 first-order checks.
New tests exercise alternating half-values, changes to the other half,
supplied facts overriding warmed regions, and the distinction between ordinary
binder folding and function-data cancellation.

Median measurements over three sequential `--raw` runs on this machine:

| Problem | Wall seconds before / after | CPU seconds before / after | Peak MiB before / after |
|---|---:|---:|---:|
| SYO525+1.015-off | 3.393 / **3.146** | 3.38 / **3.14** | 237.4 / 239.1 |
| PRD001+1-on | 1.294 / **1.207** | 1.28 / **1.19** | 61.1 / 61.5 |
| SYO678-1-off | 0.238 / **0.153** | 0.22 / **0.14** | 16.6 / **10.5** |

There is still substantial avoidable generation. SYO525's foundation/replay
export tag executes 1,489,977 facts and retains 376,392, with **1,043,073
duplicates** (771,933 substitutions and 229,485 projections). Repeated
projection transport and remaining transition substitutions are further
targets; these counts do not establish that million-step execution is needed.
PRD001 preparation is still 1,207,274 steps. It is the largest raw corpus
proof and, at 997,451 steps, the largest retained proof among the ten costly
optimized cases compared here. This pass changes Micromath only; it identifies
no new Isinglass correctness gap.

Binary/source hashes, commands, checks, controlled experiments and full corpus
results are in
[audit-function-data-factoring-2026-11-09.json](audit-function-data-factoring-2026-11-09.json).

### Related-template reuse and cancellation from transport (2026-11-09)

The remaining SYO525 duplication was largely a lifetime mismatch. Each
repeated-prefix specialization replaced the transition theorem and discarded
its fixed-model plan. But that plan contains proofs about symbol
subexpressions and tuple projections, independent of which theorem uses them.
Temporary export attribution counted **362,779 duplicate instructions** inside
tuple projection derivation alone. Preserving these plans across related
templates reduced replay from 1,489,667 to **899,813** steps, with exactly the
same retained certificate.

A second layer remained: reusing a half-instance still reconstructed the
checked transport back to the full parameter tuple. The family now retains
these particular applications of its invariance/factorization lemmas,
indexed by the full tuple. Supplied facts are checked before reuse, and
constructor or metadata changes still invalidate the family. The caller
releases it when its transitions are no longer needed. This is specific
subexpression/tuple memoization; the general proof-sharing budget remains
**zero**. Replay falls further to **692,055** steps.

PRD001 had a different source of excess work. Its function-model cancellation
lemma reopened every source operator's definition to establish a binder
property already implied by that operator's context theorem at the identity
environment. Cancellation now combines that existing theorem, context identity
laws, and one shared function-data weakening lemma. It still does not assume
pair eta. Preparation falls from 1,207,274 to **1,102,969** steps; symbol-specific
preparation lemmas alone fall from 297,943 to **191,636**.

| Problem | Raw generated before / after | Optimized retained before / after |
|---|---:|---:|
| SYO525+1.015-off | 1,759,066 / **962,780** | 535,600 / **535,302** |
| PRD001+1-on | 1,819,099 / **1,713,829** | 997,451 / **934,823** |
| NLP204+1-off | 1,056,287 / **1,029,855** | 482,260 / **468,340** |
| SYN762-1-off | 694,943 / 697,361 | 293,309 / **291,689** |

The SYO525 reduction primarily removes work already discarded by export. Its
foundation/replay tag still has 446,904 unique facts and retains 376,392.
Duplicate generation falls from **1,043,073 to 245,461** (**76.5%**), including
substitutions from 771,933 to 183,518 and projections from 229,485 to 20,288.
The remaining 41,655 duplicate reflexivity facts and 70,512 unused unique facts
are also targets; the remaining count is not a demonstrated lower bound.
PRD001's retained-proof reduction additionally removes expanded derivations
that previously survived export.

All **277 raw corpus proofs** and all ten expensive optimized comparisons
independently check. Corpus generation falls from **64,736,117 to 62,042,127**
steps (**4.2%**). There are 268 decreases and nine small increases; the largest
is SYN762, +2,418 steps (0.35%) in each AVATAR configuration. All ten optimized
certificates decrease. `make -j8 check` passes, including **858 recipe checks
with raw replay** and **170 first-order checks**. New regression cases exercise
related templates sharing a family, growth of both instance tables, supplied
facts overriding warmed regions, and cancellation through a choice binder.

Median sequential `--raw` measurements over three runs:

| Problem | Wall seconds before / after | CPU seconds before / after | Peak MiB before / after |
|---|---:|---:|---:|
| SYO525+1.015-off | 3.020 / **2.836** | 3.00 / **2.83** | 239.1 / 239.5 |
| PRD001+1-on | 1.124 / **1.050** | 1.11 / **1.02** | 61.1 / **60.0** |
| SYO678-1-off | 0.139 / 0.136 | 0.12 / 0.12 | 10.5 / 10.5 |

The step reduction is much larger than the elapsed-time reduction: proof
instruction count alone is not a sufficient predictor of replay time. No
Isinglass changes, challenge changes, AVATAR policy changes or enlarged budgets
were needed. Profiling attribution, binary/source hashes, commands, validation
and all corpus results are in
[audit-related-template-reuse-2026-11-09.json](audit-related-template-reuse-2026-11-09.json).

### Exported-proof ranking across the corpus (2026-11-09)

The current binary has now generated and independently checked **optimized**
certificates for all 277 corpus cases: 141 TPTP problems in 272 configurations,
plus five synthetic stress cases. This is a ranking of the measured corpus,
not the complete TPTP library. The largest distinct-problem exports are:

| Problem / AVATAR | Exported kernel steps | Replayed Isinglass records |
|---|---:|---:|
| PRD001+1 / on | 934,823 | 1,454 |
| ALG160+1 / on | 812,823 | 3,312 |
| SYN452+1 / off | 786,217 | 4,256 |
| LCL652+1.001 / on | 638,715 | 231 |
| SYO525+1.015 / off | 535,302 | 32,822 |
| CAT026+1 / on | 531,058 | 195 |
| GRA006+1 / off | 514,247 | 240 |

For each distinct problem, choosing the configuration with the largest
export/record ratio gives these leading cases:

| Problem / AVATAR | Isinglass records | Exported steps | Export / record |
|---|---:|---:|---:|
| CSR115+40 / off | 24 | 273,551 | 11,398 |
| SWC032+1 / off | 46 | 473,185 | 10,287 |
| NLP204+1 / off | 64 | 468,340 | 7,318 |
| SWC207+1 / off | 39 | 251,730 | 6,455 |
| ITP018+1 / off | 13 | 78,292 | 6,023 |

These denominators are the top-level records counted by the replayer, not
primitive proof applications. For example, CSR115's records contain 1,843
proof applications, SWC032's contain 654, and NLP204's contain 1,903. Their
full-export/application ratios are therefore 148, 724 and 246 respectively.
Full exports also include model/input preparation and helper lemmas. The
replay/core category retains 190,563 steps for CSR115, 181,677 for SWC032 and
184,382 for NLP204, so their large costs are not solely fixed preparation.
Application count still omits formula size, argument arity and lambda/context
structure; none of these ratios establishes a necessary proof-length bound.

The next targeted investigations are:

- PRD001 input conversion: 580,184 retained steps in the input-formula category,
  plus wide-clause/AVATAR bridge records `f4698` and `f4951`, generating
  114,683 and 142,427 steps respectively.
- Large structural transformations in CSR115 and SWC032: CSR115 records
  `f10326`, `f10329`, `f10332` generate 110,691 / 70,383 / 56,034 steps;
  SWC032 records `f221`, `f222` generate 116,243 / 98,883. Investigate transport
  of only changed formula branches and reusable quantifier-block lemmas;
  the same approach may help NLP204's repeated Skolem/body transformations.
- Wide CNF input and assumption handling in NLP258-1-on: its input record
  `f96` generates 76,192 steps, and AVATAR bridge `f460` generates 52,439.
  This is a smaller focused case for improvements relevant to ALG160 and
  SYN452, whose replay/core categories retain 731,020 and 642,972 steps.

SYO525 is down to 16.3 exported steps per record, or 5.4 per nested proof
application. Its remaining duplicate generation is still removable, but the
above cases offer stronger targets for reducing retained certificate size.

Full rankings, all checks, category counts, and the source-proof counting
method are recorded in
[audit-export-ranking-2026-11-09.json](audit-export-ranking-2026-11-09.json).

### Specialized structural replay and clause fallbacks (2026-11-09)

The expensive records above contained avoidable work in Micromath replay.
These changes use specialized TPTP algorithms and prepared mathematical laws;
the generic Boolean prover implementation and API are unchanged by this round.
The challenge encoding, Isinglass output, default AVATAR selection, and proof
budgets are unchanged. General proof sharing remains disabled.

- Conjunction extraction now indexes the source DAG and shares each checked
  root-to-subformula projection. Rebuilding a target conjunction no longer
  repeats a full projection chain for every requested statement. This lets
  SWC032's structural planner finish transformations that previously fell back
  to expanded IR interpretation.
- Clause permutations and duplicate contraction are recognized before object
  normalization or Boolean search. A TPTP-specific fallback uses the same DAG
  index and fixed semilattice laws. Only the small laws use Boolean search.
- Implication-chain continuations are matched against disjunctive clauses by
  signed literal sets before constructing or proving the expansion. Accepted
  matches use implication expansion and the structural permutation proof.
  Rejected signatures produce no proof steps.
- Nested assumptions share guard-inclusion proofs using lazy ancestor jumps
  of 1, 2, 4, ... frames. Preparation is bounded by O(depth log depth); an
  uncached inclusion needs O(log depth) compositions. Signed transport then
  carries each fact directly to the requested guard. Short chains below eight
  frames keep direct weakening to avoid setup overhead; this is not a limit.

| Problem / AVATAR | Generated before | Generated after | Exported before | Exported after |
|---|---:|---:|---:|---:|
| CSR115+40 / off | 459,962 | 178,359 | 273,551 | 116,129 |
| SWC032+1 / off | 954,158 | 746,418 | 473,185 | 399,669 |
| PRD001+1 / on | 1,713,829 | 1,607,725 | 934,823 | 867,562 |
| NLP258-1 / on | 326,974 | 188,758 | 182,994 | 91,705 |
| NLP204+1 / off | 1,029,855 | 1,019,490 | 468,340 | 469,095 |

Examples of individual generated-record reductions:

- CSR115 `f10326`: 110,691 → 5,789 steps.
- SWC032 `f221` / `f222`: 116,243 / 98,883 → 2,600 / 4,257.
- PRD001 `f4951`: 142,427 → 66,826.
- NLP258 `f96` / `f460` / `f594`: 76,192 / 52,439 / 22,616 →
  6,010 / 14,215 / 8,132.

All **277 raw and 277 optimized certificates** passed the independent kernel
checker, and `make -j8 check` passed. Generated corpus steps fell from
62,042,127 to 59,673,326; exported steps fell from 29,881,419 to 28,849,902.
Exports decreased in 153 cases, stayed equal in 107, and increased in 17
(largest increase: 1,661 steps in SYN452+1-on). Preparation counts are identical
in every case. NLP204 still needs work on input/Skolem context conversion:
its generated proof shrinks but its exported proof grows by 755 steps.

Dedicated tests verify raw kernel replay, rejection of unequal clauses,
overlapping/duplicate operands, shared DAGs, and linear proof-size growth.
Conjunction extraction at 32 / 64 / 128 / 256 leaves uses
1,293 / 2,621 / 5,309 / 10,685 steps; continuation conversion uses
2,656 / 5,344 / 10,720 / 21,472. Three sequential raw timing runs give median
wall times of 0.318 → 0.277 seconds for CSR115, 0.729 → 0.595 for SWC032,
0.887 → 0.842 for PRD001, and 0.113 → 0.080 for NLP258.

Commands, hashes, every case comparison and check, category counts, and timing
runs are in
[audit-specialized-structural-replay-2026-11-09.json](audit-specialized-structural-replay-2026-11-09.json).

### Balanced challenges and proof association

The user challenge retains balanced trees. Proof alignment can temporarily
reassociate them using proved Boolean equalities; it does not change the
challenge encoding. The controlled benchmark is reproducible without Vampire:

```sh
python3 tptp/benchmark-association.py --output build/tptp/association
python3 tptp/benchmark-association.py --position last --widths 32 128 512 \
  --output build/tptp/association-last
```

It uses the same balanced challenge for both proof presentations and extracts
the first conjunct of a conjunction of universally quantified predicates.
All generated certificates are independently checked. Preparation is identical
between presentations. Counts below separate input alignment from subsequent
proof use:

| Conjuncts | Balanced input alignment | Right-associated input alignment | Balanced subsequent proof | Right-associated subsequent proof |
|---|---:|---:|---:|---:|
| 8 | 286 | 1,278 | 1,665 | 1,578 |
| 32 | 982 | 4,776 | 1,753 | 1,578 |
| 128 | 3,766 | 47,490 | 1,841 | 1,578 |
| 512 | 14,902 | 644,364 | 1,929 | 1,578 |

This experiment supports rearranging once when an external proof needs a
particular association: subsequent use of the right-associated proof is cheap.
It does not justify converting every balanced proof input preemptively, because
the conversion cost dominates the small saving in subsequent use. At 512
conjuncts, preparation takes 15,734,843 steps and both presentations take about
19.5 seconds overall. An earlier fixed 2,048-visit formula comparison caused an
unnecessary fallback on the balanced input; formula alignment now honors
`--match-budget`, reducing its total replay from 1,279,462 to 16,903 steps.
Accessing the last conjunct exposes a separate benefit from balance. Subsequent
proof use takes 1,753/1,841/1,929 steps at widths 32/128/512 with balanced trees,
versus 2,898/7,122/24,018 steps with right-associated trees. At width 512 the
complete runs still take about 19.6–19.8 seconds because preparation dominates.
Thus balance is useful in proof data too, although it is not required for
correctness and is not the dominant end-to-end cost in this experiment.
