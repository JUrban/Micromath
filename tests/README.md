# Tests

Run from the repository root:

```sh
make check           # regression suite, using the optimized proof workflow
make check-cantor-bernstein-replay
make check-dump      # binary dumps, metadata, and printer modes
make check-replay    # independent checker and malformed proof streams
make check-sat       # DIMACS encoding, LRAT, models, and proof compression
make check-file-errors
```

C and Python regression tests live here; SAT tests are in `tests/sat/`.
Objects, dependency files, and test executables are written under `build/`.
The Cantor–Bernstein regression generates and independently checks the optimized
certificate, enforcing bounds on executed steps, exported steps, and bytes. It
also checks raw export and rejects a truncated proof. Historical whole-proof
comparisons with optimizations disabled and the two older, repeated graph-proof
tests have been removed. Function and set-law tests enable the same sharing,
constant cache, and conditional rewriting used by the current prover.
Python tests run the public tools from the repository root and use temporary
files for generated dumps and proofs. Zstd-specific tests are skipped when
`zstd` is unavailable. The full suite needs Python 3 as well as the C toolchain.

The auxiliary clause-batch tools and proof optimizer are test programs, built
under `build/tests/`; the README workflows do not depend on them. `make tests`
builds the C test programs without running them. `make clean` removes build
products but preserves user-created statements, proofs, and `sat/cadical/`.
