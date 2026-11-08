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
change `toU` or the guards in the projected source functions. A contradiction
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
proofs. It keeps ordinary clause assumptions unless the expected saving from
unconditional equality transport pays for both the conflict boundary and the
shared extra-model preparation. The choice stays fixed throughout a conflict.
If no conflict qualifies, the original model is used and no extra-model or
baseline-component preparation is built.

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
conjoined with `roundBool(extraAssump)`. All projected symbols use this guard;
object terms have the common fallback `true` when it fails.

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
representations. A passive parameter alone adds very little replay work:

| Replay mode | Quantified AVATAR fixture | FOF Dreadbury with AVATAR |
|---|---:|---:|
| Original model | 11,993 | 51,116 |
| Passive extra parameter | 11,999 | 51,394 |
| Baseline atoms, no conflict restrictions | 18,232 | 58,728 |
| Restricted conflicts | 31,674 | 62,433 |

These counts include helpers built during replay, but exclude preparation.
The comparison includes the one-time component representation proofs described
below. It is not a measurement of substitution alone.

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

For the quantified fixture, conflict-entry work fell from 5,195 to 3,229
steps and discharge from 1,824 to 559. For Dreadbury these fell from 2,682 to
1,527 and from 1,453 to 386. `--costs` also reports the checked substitutions
inside replay; that counter overlaps entry and ordinary proof work and must
not be added to them. Initial component representation is still structural,
not constant-cost; only reuse of an existing instance is free.

Ordinary rewrites and clause applications do not specialize the extra slot or
change the projected symbols. A unit equality under the model guard becomes
an exact kernel equality because both sides have the same fallback. That
conversion is cached; propagation through the motive uses kernel congruence.
Equalities depending on additional local hypotheses remain conditional, in the
same interpretation. Context transport and first-argument congruence laws are
proved once per operator. No axioms are added.

At a split definition, the extra parameter is factored out into an explicit
context body `P`. The compiler proves both `current = let(roundBool(e),P)`
and `baseline = let(true,P)`. It shares dependency analysis and evaluation
proofs by term node and binder depth. Independent subexpressions are lifted
without unfolding them. A checked invariance equation establishes that the
body is unchanged when the extra data slot is set to `true`; specializing the
first evaluation equation then gives the second.

The general library theorem

```
roundBool(e) => eq(let(roundBool(e),P), let(true,P))
```

is instantiated with `P` opaque. Its cached instantiation costs 15 kernel
steps, regardless of quantifiers, choices, or expression size inside `P`.
The complete bridge, including weakening to the model condition and rewriting
the endpoints, costs 144 steps after preparation. For Dreadbury's three
components, representation construction takes 5,043 steps and the bridges
545 steps including their initial preparation. This replaces recursive
conditional model comparison; it does not eliminate representation costs.

The compiler uses `keep^d(Id)` under `d` existing binders, never assuming
`keep(Id) = Id` or pair eta. General lemmas transport `let` and `ctxLift`
through composition while keeping their bodies opaque. All equations are
kernel-checked; syntactic dependency analysis introduces no assumptions.

For the saved small AVATAR fixtures and Dreadbury, automatic mode chooses
clause assumptions. The two paths have different strengths even after sharing:

| Case | Forced clause replay | Forced guard replay | Automatic choice |
|---|---:|---:|---|
| Quantified AVATAR | 11,993 | 31,674 | clause |
| FOF Dreadbury | 51,116 | 62,433 | clause |
| Depth 64, 33 repeated transports | 9,563 | 6,316 | clause: extra preparation outweighs replay saving |
| Depth 64, 33 varied transports | 51,879 | 13,752 | guard |

For the varied case, preparation plus replay is 435,304 versus 410,994
steps. Certificates are 190,277 versus 190,348 steps: generation speed and
certificate size are separate objectives. The mixed regression fixtures use
both paths in the same proof, in both orders, and check every certificate.

Compared with the preceding code, transport sharing reduced clause replay
on the repeated case from 59,938 to 9,563 and on the varied case from 76,112
to 51,879. Guard replay on the varied case fell from 15,711 to 13,752.
`--conditional-rewrites` disables native equality rewriting for diagnostics;
automatic mode then keeps clause assumptions. Explicitly forced modes remain
available with that option.

Dependency imports touch only referenced facts, with repeated references
deduplicated, rather than copying the whole proof table for each conflict.

Preparation remains a separate optimization target shared by both modes. For
Dreadbury, deriving the persistent `toU` context law costs 108,133 steps
including dependencies: 96,207 are spent deriving the source guard's context
law and its dependencies, mostly the four quantified source statements.
These are problem-specific laws, not shared library construction, and are
included in the problem-work totals above.

`Equality rewriting` reports native rewrites, equality-cache reuse, fallback
lemma preparation and unit-equality discharge in either mode. `Model boundaries`
reports persistent conflict entry and contradiction discharge separately.
These are subtotals of replay, not additional steps. Component-definition
costs are included in the existing AVATAR definition counter. `Parameter
transport` separately reports compiled bodies, analysis cache reuse,
representation steps and bridge steps. Tests increase component count and
body size to check sharing and constant bridge cost. `Model agreement` counts
any remaining recursive comparison lemmas and applications; component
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
`C` is the simplified negation of the challenge. It then packs the constant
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
Nested quantifiers use a direct recursive transport to avoid costly comparisons
of composed context maps.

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
