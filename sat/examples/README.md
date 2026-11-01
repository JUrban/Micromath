# SAT examples

The two examples need no solver installation: their solver outputs are included.
Generated `.umd` challenges and `.ump` proofs are intentionally not stored.

| Input | Solver output | Expected verdict |
| --- | --- | --- |
| `unsat5.cnf` — 4 variables, 5 clauses | `unsat5.lrat` — RUP proof | `challenge proven` |
| `sat5.cnf` — 5 variables | `sat5.model` — satisfying assignment | `challenge disproven` |

From the repository root:

```sh
make
./build-axioms --fragment bool axioms.umd
./sat/build-challenge axioms.umd sat/examples/unsat5.cnf unsat5.umd
./sat/prove-lrat unsat5.umd sat/examples/unsat5.lrat unsat5.ump
./check-solution unsat5.umd unsat5.ump

./sat/build-challenge axioms.umd sat/examples/sat5.cnf sat5.umd
./sat/disprove-model sat5.umd sat/examples/sat5.model sat5.ump
./check-solution sat5.umd sat5.ump
```

The default full axiom dump works too; SAT uses only its Boolean prefix.
To generate a new text LRAT input with the optional local CaDiCaL checkout:

```sh
sat/cadical/build/cadical --lrat --no-binary input.cnf output.lrat
```

CaDiCaL returns exit status 20 for UNSAT and 10 for SAT. Its checkout is ignored
by Git and is not a dependency of Micromath's build or tests. See
[Formats.md](../../Formats.md) for supported LRAT and model syntax.
