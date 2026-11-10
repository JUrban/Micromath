# Linear rational arithmetic

`build-lra-challenge` translates an original SMT-LIB QF_LRA statement into a
Micromath challenge. `prove-lra` uses Primo's version-2 linear-combination
witnesses to prove theory clauses, calls CaDiCaL for the Boolean part, and
exports a single proof checked by the ordinary Micromath checker.

Run from the repository root. The prover needs GMP headers and library
(`libgmp-dev` on Debian/Ubuntu), and CaDiCaL with LRAT support. The challenge
builder and checker do not link GMP. For compressed proofs, install `zstd`.

```sh
make build-axioms smt/build-lra-challenge smt/prove-lra print-dump check-solution
mkdir -p build/lra-example

./build-axioms --fragment finitary build/lra-example/axioms.umd
./smt/build-lra-challenge build/lra-example/axioms.umd \
    smt/examples/lra.smt2 build/lra-example/challenge.umd
./print-dump --smt build/lra-example/challenge.umd

./smt/prove-lra build/lra-example/challenge.umd smt/examples/lra.sexp \
    build/lra-example/solution.ump
./check-solution build/lra-example/challenge.umd build/lra-example/solution.ump
```

The result is `challenge proven`. The example has a real-valued `ite`, an
arithmetic equality, and two theory conflicts. Each branch bounds `x+y` by
at most one, while the remaining assertions force it to exceed two.

`prove-lra` finds `sat/cadical/build/cadical`, falling back to `cadical` on
`PATH`. Use `--cadical PATH` to choose another build. It requests textual,
RUP-only LRAT and deletes its temporary CNF/LRAT files after completion.
The certificate producer's CNF is ignored: the prover establishes the
Boolean conversion of the original source itself.
Both LRA and LIA readers scan this ignored section without allocating its
syntax tree. Lexical validation and section presence/duplicate checks remain;
source expressions, declarations and theory witnesses are still retained.
Boolean selection releases excess vector capacity after removing intermediate
Boolean nodes that do not need SAT variables. After LRAT planning, the SAT
backend releases its duplicate literal lists for unused declared clauses;
the source encoding and challenge definitions remain available.

## Reusing a developed theory

Both bare finitary axioms and a saved arithmetic theory work as the builder's
first input. Missing definitions are added; existing definitions are fetched
by their stable metadata identifiers. The prover similarly fetches existing
lemmas and proves missing ones.

The builder loads the rational arithmetic definitions and numeral operations
before creating the problem's variables and clauses, keeping the library
definitions together in the printed challenge.

```sh
./smt/prove-lra build/lra-example/challenge.umd smt/examples/lra.sexp \
    build/lra-example/first.ump --save build/lra-example/theory.umd

./smt/build-lra-challenge build/lra-example/theory.umd \
    smt/examples/lra.smt2 build/lra-example/next-challenge.umd
./smt/prove-lra build/lra-example/next-challenge.umd smt/examples/lra.sexp \
    build/lra-example/next.ump
./check-solution build/lra-example/next-challenge.umd build/lra-example/next.ump
```

Each proof must be checked against its own challenge dump. A saved theory
contains its already established facts, as with other Micromath theory dumps.
The builder never links the proving library or admits additional axioms.

Proof output supports `.ump.zst`, `--zstd-level 1` through `19`, `--raw`, and
`-` for stdout, using the existing proof stream format. Without `--raw`,
export removes unused derivations. `--raw` streams the executed steps.

For large proofs, stream directly to the checker without creating a proof file:

```sh
set -o pipefail
./smt/prove-lra build/lra-example/challenge.umd smt/examples/lra.sexp - --raw |
    ./check-solution build/lra-example/challenge.umd -
```

Both processes must exit successfully and the checker must print
`challenge proven`. This avoids buffering the proof for dependency pruning;
the prover still retains live terms, definitions, lemmas, and clause data.

## Statement translation

The input is a single, nonincremental SMT2 problem with `set-logic QF_LRA`.
The LRA and LIA builders first scan declarations, then compile and release
one command at a time. They retain the challenge's expression graph but not
the whole input syntax tree, and construct SAT bookkeeping only when requested
with `--cnf`. Seekable inputs are read twice; piped stdin is spooled to a
temporary file for the second pass.

Supported constructs are:

- Nullary `Real` and `Bool` declarations, including quoted identifiers.
- Assertions, simultaneous lexical `let`, and annotations with `set-info`.
- Boolean `not`, `and`, `or`, `=>`, `xor`, equality, `distinct`, and `ite`.
- Exact integer and decimal numerals, rational coefficients, `+`, `-`, `*`, `/`,
  `=`, `distinct`, `<`, `<=`, `>`, `>=`, and real-valued `ite`.
- N-ary operations, comparison chains, and pairwise distinctness.

Multiplication permits at most one nonconstant operand. Division is restricted
to literal nonzero numeric denominators, optionally negated. In particular,
division by zero is rejected: SMT's unspecified zero-division value cannot
be replaced by Micromath's zero. Quantifiers, uninterpreted functions,
incremental commands, nonlinear multiplication, and variable denominators
are rejected.

Variables occupy a balanced projection tree with both `X` and `Y` as roots.
Each has a fresh named definition: Boolean inputs are rounded with
`roundBool`, and Real inputs normalized with `toRat`. Original input names
are kept separately in metadata if their display names need renaming.
Unary minus is represented by multiplication by `-1`; arithmetic sums and
products are balanced binary trees. Rational operators have infix metadata.

The `assertions` definition is the conjunction of the original assertions;
`challenge` is its negation. The snapshot contains source-variable mappings,
not SAT atoms, clause literals, gate recipes, clause names, or a second CNF
expression. The prover reconstructs the Boolean encoding from the source DAG
and records any new clause definitions in the proof stream. Optional
`--cnf FILE` on the builder reconstructs the same initial Boolean abstraction
without adding it to the snapshot. Its comments identify the source symbols
of SAT atoms; it does not yet include arithmetic bridges or theory conflicts.
Legacy challenges with stored SAT encodings remain readable.

Before `--save`, the prover releases its temporary SAT state and collects
unreferenced definitions. Reusable lemmas and their dependencies survive;
unneeded reconstructed clause definitions do not become saved state metadata.
Arithmetic reconstruction also collects temporary definitions between conflicts,
after batches of 262,144 new symbols. The source encoding and needed certificate
terms remain explicitly rooted. Empty symbol metadata pages are released without
renumbering symbols, and index rebuilding releases the old table before allocating
its replacement. This also applies to the shared LIA reconstruction driver.

Asserted conjunctions are split and asserted disjunctions become clauses
without an extra SAT variable. Internal AND/OR chains share one definition;
shared subexpressions remain separate to avoid expanding a DAG into an
exponentially large tree. Clauses may contain arbitrarily many literals.
The original assertion expressions remain unchanged in the challenge.

Before proving input clauses, the prover scans LRAT dependencies and marks
only the inputs required by the refutation and retained global unit facts.
Unused source clauses, gate clauses, and arithmetic conflicts receive no
kernel proof. All witness parsing/validation and LRAT syntax/reference checks
still run. The `LRAT inputs proved` report gives used/total counts for each
category. Nonseekable LRAT input conservatively retains every input clause.

The prover extracts needed source clauses in one conjunction traversal,
skipping subtrees without needed clauses. It uses
checked projection, complement, De Morgan and associativity lemmas for packed
AND/OR definitions. Implication, equivalence and Boolean `ite` clauses use the
small Boolean prover, which automatically learns and reuses their shapes.
No named gate recipes or rounding premises are needed for the propositional
step. Equality and `ite` conversions remain separate checked theory steps.
Source clauses retain their original disjunction trees through LRAT replay;
there is no rebalancing proof or duplicate SAT clause definition. Imported
trees are checked against the clause's literal list, respecting shared Boolean
expressions that serve as SAT atoms. Learned clauses use balanced trees.

The Micromath statement uses rational values. Finite rational-coefficient
linear arithmetic has the same feasibility over the rationals and the reals;
this interpretation is not a formal construction of real numbers in the
Micromath library.

## Conflict witnesses

The certificate has the form:

```lisp
(primo-conflicts
  (version 2)
  (logic QF_LRA)
  (signature (declare-fun x () Real))
  (cnf)
  (conflicts
    (conflict-lra ((<= x 0) 1) ((<= 1 x) 1))))
```

Each `conflict-lra` contains `(signed-inequality weight)` pairs. The inequalities
are jointly inconsistent premises; the resulting theory clause contains their
negations. Weights are nonnegative integers or `(/ N D)` with `N >= 0` and
`D > 0`. Inequalities can be `<`, `<=`, `>`, or `>=`, optionally negated.

The weighted sum must cancel every variable. Written as a sum of
`left - right`, its remaining constant must be positive, or zero with a
strict premise carrying positive weight. Zero-weight premises are discarded;
they contribute neither arithmetic nor strictness. Producer Boolean
auxiliaries may occur in its signature/CNF but cannot occur in arithmetic
conflicts. The conflicts must refer to the original source Real variables.

The current witness reader accepts arithmetic combinations of source variables
and numerals, not lexical `let` or `ite` inside a conflict premise. A producer
should lower those before writing its arithmetic witnesses. The source may
still contain them: the prover establishes equality and `ite` bridges before
SAT replay.

A missing witness or a mismatch in the producer's preprocessing can leave the
Boolean abstraction satisfiable. That is reported as failure to establish a
refutation, not as satisfiability of the original arithmetic problem. The
prover does not search for additional arithmetic conflicts.

## Proof construction and measurements

GMP checks the witnesses and chooses primitive integer multipliers by clearing
weight denominators and dividing out their common factor. These computations
grant no logical facts. The Micromath proof
then scales and adds inequalities using proved rational-order laws. Strictness
is preserved only with a proved positive multiplier.

LRA and LIA share a linear traversal for extracting conflict assumptions.
Internal proofs retain `G = G && subtree`, and leaf lemmas directly produce
`G => literal`. Sibling projections share their substitutions, while the
constant-truth substitution is reused for the entire guard. LRA skips branches
whose premises all have zero weight, including when coefficient factoring is
enabled. Small guards use direct assumption/projection proofs.

Linear terms form balanced trees. The normalizer extracts one variable at a
time, moves its occurrences toward the root using associativity and exchange,
and merges coefficients by distributivity. Each subtree records its least
remaining variable, so unrelated branches are skipped. The proof uses exact
kernel equalities for the arithmetic rewrites. Rational representatives are
not unfolded during this calculation.

Small rational addition, multiplication, inverse, and division proofs share a
bounded cache: at most 256 entries, with input numerator magnitudes below 16
and denominators from 1 to 15. The cache stores unconditional exact equations,
can be reused between conflicts, and survives an explicit theory save.
Integer calculations also use the numeral library's small-number caches.
The calculator uses least-common denominators for addition, cross-cancels
before multiplying numerators and denominators, and reduces resulting
fractions. Every proposed factorization is proved by numeral multiplication;
proved rational identities perform the cancellation. GMP only plans the
factors. Expanding a compact numeral is limited to a 65,536-bit planning
budget; larger representations keep the exact structural calculation path
and may return an unreduced fraction. Input fractions need not be reduced.

A bounded planner groups weights that have an equal quotient after division
by a small source factor. Its candidates are integers 1 through 16, small
source numerators/denominators, and products of two such factors. Groups are
chosen greedily by shared-factor bit length and the number of premises.
The search retains at most 48 base factors, 1,024 candidate divisors, 32,768
quotients and 128 nontrivial groups; these are optimization budgets, not
limits on accepted conflicts. Unselected premises keep their original weight.

Within each group, the prover first scales the premises by their small
cofactors and combines like variable terms. Only then does it multiply the
remaining polynomial by the common factor. Thus variables that cancel inside
the group never acquire large coefficients. Every scaling and cancellation is
kernel checked; the decimal certificate weights do not need to be expanded
as additional proof obligations. Remaining coefficients use exact arithmetic.
`MICROMATH_LRA_FACTORS=0` disables this optimization;
`MICROMATH_LRA_FACTORS_TRACE=1` reports the selected groups during proving.

When no shared-factor grouping is selected, conflicts with at least four
premises group summands by the denominator of their weighted polynomial
coefficients. `MICROMATH_LRA_SUM_ORDER=0` disables this ordering heuristic.
Neither optimization changes the SAT clause or its literals.

Constant evaluation is separate from variable collection. Nonzero constant
subtrees remain arithmetic expressions; a cheap untrusted check can detect
cancellation as subtrees meet, in which case the prover establishes zero
exactly and removes the term immediately. Fractions already in coefficient
syntax are reused directly instead of reconstructing their division proofs.

For sufficiently large constant expressions, the sign prover first tries
structural positivity of sums and positive scalar products. Otherwise it
rounds operands and scalar factors outward to dyadic rationals, starting
with coarse binary bounds and refining before generating any proof. Only
positive scalar multiplication, addition and sign reversal transport bounds;
all comparisons and rewrites are checked by the kernel. Variable coefficients
are never approximated. Bounds use power-of-two denominators; equality at
zero uses exact arithmetic. Small calculations use the exact path by default
(currently fewer than five expression nodes, or all numeral sizes below 32
bits). Unsupported expressions or planning-budget exhaustion also fall back
to exact calculation. A strict sign has a separating dyadic precision;
resource limits are an optimization policy, not a mathematical limitation.

`MICROMATH_LRA_DYADIC=0` disables sign shortcuts, while `=1` also tries them
on small expressions for comparisons. `MICROMATH_LRA_DYADIC_TRACE=1` reports
structural sign proofs and the selected binary precision parameter. Refining
an unsuccessful candidate creates no kernel proof steps.

On the handoff's `clock7` example, fraction reduction alone reduced raw proof
steps from 487,925,046 to 268,138,280. Denominator grouping and primitive
weights brought this to 244,240,954. Constant separation, direct coefficient
reuse and binary sign certificates brought the total to 186,734,717 (23.5%
fewer steps). With the new representation but sign shortcuts disabled the
comparison run used 220,307,867 steps. Adding common-factor grouping brings
the full raw proof to **125,383,277 steps**, another 32.9% reduction. Complete
streams pass independent replay. The enabled/disabled comparison took
19.56/28.50 seconds and 202/376 MiB peak RSS; timings are observational.
Without factor grouping, 270 of the 388 used conflicts used dyadic bounds:
211 at the initial precision setting and 59 after its first refinement. The standalone constant sum from certificate line 551 takes
358,496 exact arithmetic-phase steps versus 211,096 with binary bounds;
a positive-summands example takes 130,858 versus 42,171. On a small-fraction
example the default retains the cheaper exact calculation (32,709 steps,
versus 41,379 when the dyadic path is forced).

The prover reports generated kernel steps for library preparation, source
conversion, theory conflicts, and SAT replay, followed by total exported and
generated steps. Library preparation is mostly eliminated when using a saved
theory. SAT statistics count RUP clause additions separately from individual
unit-propagation hints.

```sh
make check-lra check-lra-encoding check-lra-clauses check-rational-calculation
```

Tests independently replay the exported proofs, exercise saved-theory reuse,
zero weights, strictness, fractional and negative coefficients, nested `ite`,
structural positivity, coarse and finely refined dyadic bounds, exact zero
boundaries, grouped factors with zero weights and strictness, saved interval
and grouping lemmas, and invalid witnesses. If the local `smt/lra-starter` bundle is present, its
12 supplied problems are tested as well.
