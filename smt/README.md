# Proving SMT problems with Micromath

For implementation boundaries, ownership, and maintenance checks, see
[INTERNALS](INTERNALS) and [SAT internals](../sat/INTERNALS).

Given a `.primo` statement and its theory conflicts, these tools produce one
Micromath proof that the original statement is unsatisfiable. The supported
fragment of the tools described below is clausified QF_UF with one uninterpreted object sort, object
equalities, and Boolean variables. See [Primo.md](Primo.md) for the input format.

For QF_LRA statements in SMT-LIB format and linear-combination conflict
witnesses, see [Linear rational arithmetic](LRA.md). For QF_LIA statements and
integer rounding cuts, see [Linear integer arithmetic](LIA.md).

## End-to-end proof

Run from the repository root. You need a C compiler, Make, and a CaDiCaL build
with LRAT support. The solver tool looks for `sat/cadical/build/cadical`, then
`cadical` on `PATH`; use `--cadical PATH` on `smt/prove-cnf` to select another build.

```sh
make
mkdir -p build/smt-example

# Replace this with your statement, including its conflicts section.
input=smt/cejtin.primo

# Build the axioms and the challenge for the original CNF.
./build-axioms --fragment equality build/smt-example/axioms.umd
./smt/build-challenge build/smt-example/axioms.umd "$input" build/smt-example/challenge.umd

# Check the conflicts and ask CaDiCaL for a propositional refutation.
./smt/prove-cnf "$input" build/smt-example/problem.cnf build/smt-example/problem.lrat

# Derive the conflicts and replay LRAT as one Micromath proof.
./smt/prove-lrat build/smt-example/challenge.umd "$input" build/smt-example/problem.lrat build/smt-example/solution.ump

# Independently replay that proof against the original challenge.
./check-solution build/smt-example/challenge.umd build/smt-example/solution.ump
```

The final command should print **`challenge proven`**. The prover reports:

```text
Library preparation: 9551 kernel steps
CC checking: 288 kernel steps (2 conflicts)
SAT checking: 240 kernel steps (5 RUP clause additions, 4 unit hints, 1 contradiction hints, 0 unused additions skipped)
Proof: 3641 exported steps / 10079 executed kernel steps
```

The three categories partition executed kernel work. Library preparation
includes generic lemmas derived on first use; lemmas specialized to source
functions stay in CC checking. SAT checking includes clause setup and the final
challenge conclusion. Each RUP clause addition can process several hints: a unit
hint derives a literal, and a contradiction hint finishes the refutation under
the negated candidate clause. Cached global units can make some hints redundant.
For seekable LRAT files, a dependency pass skips unused clause additions before
generating their kernel proofs. The skipped count is separate from the number
of generated RUP additions. Nonseekable streams retain one-pass replay.
Exported steps are counted after certificate slicing.

The files are:

| File | Contents |
| --- | --- |
| `challenge.umd` | Axioms and definitions of the original CNF and `challenge = not(cnf)` |
| `problem.cnf` | DIMACS abstraction of the clauses plus the negated conflicts, with atom mappings in comments |
| `problem.lrat` | CaDiCaL's propositional refutation |
| `solution.ump` | Kernel proof of `true = challenge X Y`, including congruence and RUP steps |

The challenge builder ignores the `conflicts` section: conflicts are proved,
not admitted as axioms. Each is checked independently using only its own
assumptions. The full prover derives it as a globally true disjunction and
uses that theorem directly during unit propagation. It shares SAT's RUP replay
implementation. Propagation uses signed absorption certificates and derived
OR/implication/NAND clause bodies, avoiding conversions between inferred
branches and the next inference. Original challenge dumps remain compatible.
Text LRAT additions and deletions are supported; RAT hints,
extension variables and binary LRAT are not. `prove-cnf` passes `--no-factor`
to CaDiCaL to disable bounded variable addition, which can introduce extension
variables even when LRAT output is enabled. When generating LRAT separately,
use `--lrat --no-binary --no-factor`; an existing trace with extension variables
needs to be regenerated.

If `prove-cnf` exits with code `2`, the Boolean abstraction is satisfiable:
the supplied conflicts do not establish UNSAT. More conflicts may be needed;
this does not establish that the original SMT problem is satisfiable. Code `1`
indicates an input, conflict, file, or solver error. Only code `0` saves a new
LRAT refutation.

## Inspecting and checking separately

To inspect the encoded challenge or check just the theory conflicts:

```sh
./print-dump --smt build/smt-example/challenge.umd
./smt/check-conflicts smt/cejtin.primo
```

The preset `--smt` shows infix operators, composed
projection variables, and numbers, without the arity and context rendering of higher levels.

`check-conflicts` checks no claim about the CNF itself. Add `--stats` for timing
or `--explain` to also construct the congruence explanation DAG.

`prove-lrat` accepts `.ump.zst` output for compression, `-` for proof output
on stdout, and `--raw` to disable certificate slicing. Add `--zstd-level 1`
for fast compression instead of the default level 19 (levels 1–19 are accepted).
It can be combined with `--raw`. The statement builder
accepts `-` for any path, with at most one input on stdin. The standalone
`check-conflicts` and `prove-cnf` tools also accept `-` as input; the latter's
CNF and LRAT outputs must be files. Use `-h` or `--help` for command usage.

## Encoding and examples

Object constants and Boolean variables share a balanced projection tree
rooted at `X`; positive-arity functions use a separate tree rooted at `Y`.
Metadata marks the second argument as binding a context variable for source
functions, clauses, `cnf`, and `challenge`, since `Y` carries function bodies.
Function applications use `let`, with multiple arguments packed into balanced
pairs. Clauses are balanced disjunctions named `cl1`, `cl2`, …; `cnf` is their
balanced conjunction. Empty clauses are `false`, and an empty CNF is `true`.

Source names are preserved when suitable for the printer; reserved or invalid
names are escaped and the renaming is reported. Declaration IDs in the dump's
metadata align the source with its encoded symbols. The prover checks the
original clause bodies against the dump. The `equality` axiom fragment suffices;
stronger fragments also work.

- [example.primo](example.primo): a single function-congruence conflict.
- [cejtin.primo](cejtin.primo): Boolean helper clauses and two theory conflicts.
- [branching.primo](branching.primo): several functions, a ternary application,
  and four conflicts combined by a nontrivial SAT deduction.
- [cyclic.primo](cyclic.primo): a conflict testing repeated congruence and
  transitivity from `c = f(c)`.

Run `make check-smt` for encoding, conflict checking, solver, and full-certificate
tests. Tests that generate new LRAT proofs require CaDiCaL. See
[Proof-notes.md](Proof-notes.md) for the separate conflict-proof tool, backend
comparisons, measurements, and optimization history.
