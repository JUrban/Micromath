# Micromath

Do you think that Lean's kernel is small? That is a lie.

HOL Light, or Metamath Zero are simpler but still far from minimal.

On 100 lines of C code, Micromath's kernel offers nothing more than a calculus for composing binary functions. Yet it already suffices to lay down the foundations for mathematics.

Why is it cool:
* Truly minimal logical kernel (although compensated by larger axiom base)
* Kernel operations in constant time: user have full control to optimize the proofs
* Can do mathematics, for example the proof of Cantor-Bernstein theorem checks below 10ms.
* Flexible theory strength: simple switch in the axiom generator chooses the number of universes to match the theoretical strength of Peano, ZFC, or stronger systems.
* Merges defined constants with their bodies, at the same time doesn't distinguish definitional / proven equality

## Try it out

```sh
make

./build-axioms axioms.umd          # store the set theory axioms
./print-dump axioms.umd            # print out the generated axioms
# set up the challenge to prove Cantor-Bernstein theorem
./build-cantor-bernstein-challenge axioms.umd cantor-bernstein.umd
# print out the axioms followed by the challenge specification
./print-dump cantor-bernstein.umd
# generate the proof for Cantor-Bernstein theorem
./prove-cantor-bernstein cantor-bernstein.umd cantor-bernstein.ump
# verify the solution of Cantor-Bernstein theorem
./check-solution cantor-bernstein.umd cantor-bernstein.ump

# SAT proof verification
# translate DIMACS cnf to a micromath umd challenge (assuming axioms are already built)
./sat/build-challenge axioms.umd sat/examples/unsat5.cnf sat/examples/unsat5.umd
./sat/build-challenge axioms.umd sat/examples/sat5.cnf sat/examples/sat5.umd
./print-dump -l 5 sat/examples/unsat5.umd
./print-dump -l 5 sat/examples/sat5.umd
# translate LRAT (only RUP steps supported at the moment) to a Micromath proof
./sat/prove-lrat sat/examples/unsat5.umd sat/examples/unsat5.lrat sat/examples/unsat5.ump
./check-solution sat/examples/unsat5.umd sat/examples/unsat5.ump
# translate a model to a disproof
./sat/disprove-model ./sat/examples/sat5.umd ./sat/examples/sat5.model ./sat/examples/sat5.ump
./check-solution ./sat/examples/sat5.umd ./sat/examples/sat5.ump
```

Both challenge builders accept `-` for input or output. For example:

```sh
./build-axioms - | ./build-cantor-bernstein-challenge - - | ./print-dump -
./build-axioms --boolean - | ./sat/build-challenge - sat/examples/unsat5.cnf - | ./print-dump -
```

For SAT, only one of the axiom dump and DIMACS inputs may use stdin.

The SMT tools handle single-sort equality clauses and Boolean variables in
the `.primo` format, with an optional trailing `conflicts` section:

```sh
./build-axioms --fragment equality smt/axioms.umd
./smt/build-challenge smt/axioms.umd smt/example.primo smt/example.umd
./print-dump -l 5 smt/example.umd
./smt/prove-cnf smt/example.primo smt/example.cnf smt/example.lrat
./smt/prove-lrat smt/example.umd smt/example.primo smt/example.lrat smt/example.ump
./check-solution smt/example.umd smt/example.ump
```

The input format and function encoding are described in [smt/README.md](smt/README.md),
along with the C conflict checker, Micromath conflict-proof generator, and
CaDiCaL/LRAT pipeline. The full proof combines derived congruence clauses with
RUP replay and is checked against the original challenge dump.

## Q & A

**Q.** What logic is it based on? How does it build mathematics?
**A.** Check out [Mathematics.md](Mathematics.md)

**Q.** What is the language for proofs, or at least statements?
**A.** Currently, there is no code for parsing the proofs, or statements. Prover's state can be dumped to a straightforward binary format (`.umd` -- MicroMath Dump), and proofs can be exported into a binary proof format (`.ump` -- MicroMath Proof) as well. More on the formats in [Formats.md](Formats.md). To be able to understand the output of `print-dump`, read Mathematics.md.

**Q.** How much of this is Vibe-coded?
**A.** Almost everything (I know that for many people, this is discouraging). Nevertheless, the design is of the system is done by me (human, Mirek Olšák), the small kernel is human-written, as well as Mathematics.md. By the way, the AI coders behave much more competent when they have a logic to rely on ;-).

**Q.** What source files do I need to check to trust it?
**A.** `kernel.c`, `kernel.h` for the kernel including its dump / load. A challenge is checked with `check-solution.c` depending on `theorem-dump.c` (loading metadata to tell what is `true`, `false`, or `challenge`), and on `proof-stream.c` replaying the proof file through kernel. To trust the axioms & challenge, either you need to check how they are built in `axioms.c` (called by `build-axioms.c`, using `axiom-declarations.c`) & `challenge-cantor-bernstein.c`, or how they are printed using `print-dump.c`.

**Q.** How many axioms are used?
**A.** There are in total 52 = 10 + 10 + 9 + 3 + 11 + 9 axioms in the full setup (not counting auxiliary definitions to state them): 10 axioms about boolean operations & pairing, 10 axioms about context handling, 9 axioms about equality, bool rounding & `ite`, 3 axioms about quantification & choice, 11 axioms about set theory, and 9 axioms about universe handling.

**Q.** Are all the axioms necessary?
**A.** Some of it is needed low-level plumbing (e.g. assuming that a symbol is unary). Sometimes they are indeed just convenience, for example assuming `true = {0}`. On the other hand, some convenience axioms are just stronger versions of otherwise important axiom, for example `false = (X ∈ false)` says that `false` is an empty set but also guarantees an empty set to exist. I don't see how to cut down the number of axioms significantly, while offering reasonably usable logic (at least for stating challenges without complex extra layer). If you have better ideas how to set up the axiomatic basis for Micromath, let me know.

**Q.** I want AI to break this system. What should I instruct it?
**A.** Prove inconsistency from any officially generated axioms. That is get
```
./build-axioms <arbitrary_legal_options> axioms.umd
./check-solution axioms.umd <arbitrary_malicious_proof_file>
```
to report
```
Inconsistency proven!
```

## Building and source layout (by AI)

The build uses GNU make, GCC (or a compatible compiler and linker), and the
Linux/POSIX C interfaces used by the file tools. `make` builds the command-line programs. `make check` also needs Python 3; `zstd` is optional for
compressed proofs such as `solution.ump.zst`. Determinism checks compare dump
builders at `-O0` and `-O2`, using both GCC and Clang when available.

All mathematical axiom fragments are declared in `axioms.c`;
`axiom-declarations.c` allocates theorem slots and shares definitions by
scanning kernel theorems, using the same first-definition convention as the
printer (`definitions.h`). Names and all presentation metadata are specified
in `build-axioms.c`. SAT tools require only the Boolean prefix in their input dump.

The kernel, axiom declarations, dump/printer code, challenge construction,
and independent checker are at the top level. The untrusted proof-generation
implementation is in `prover/`; SAT translation code and its two input examples
are in `sat/`; the SMT encoder and congruence tools are in `smt/`. Regression tests are in `tests/`. Build artifacts go into
`build/`, apart from the public executables at the paths shown above.

The optional `sat/cadical/` solver checkout is local and ignored by Git. The
included SAT examples already have their LRAT proof or model, so CaDiCaL is
not needed to run them. `make clean` removes build products while preserving
user-created `.umd`/`.ump` files and the solver checkout.
