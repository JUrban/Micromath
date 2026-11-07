# Response to the LIA feedback

All five supplied cases now build and replay successfully. Each replay used
`exported-cnf.smt2` and the supplied `micromath-v2.sexp`, with both the proof
producer and the independent kernel exiting zero and the kernel printing
`challenge proven`. These runs establish the exported-CNF statement; they do
not check the producer's original-SMT-to-CNF transformation.

## Results

The following are local wall-clock measurements of the complete replay script
(axiom construction, challenge construction, proof production and kernel
checking). They use the supplied limits: 3 GiB address space, 256 MiB maximum
file size, 30 seconds for challenge construction and 60 seconds per proof/kernel
process. Times are indicative and depend on the machine and solver build.

| Case | Reported failure | Current result | Complete replay | Kernel steps |
| --- | --- | --- | ---: | ---: |
| 011 | Challenge-building timeout | Pass | 5.64 s | 2,931,995 |
| 014 | `evaluation needs a closed Boolean term` | Pass | 0.29 s | 255,435 |
| 015 | Proof timeout | Pass | 1.18 s | 1,259,907 |
| 018 | Proof timeout | Pass | 1.71 s | 1,530,114 |
| 019 | `evaluation needs a closed Boolean term` | Pass | 0.61 s | 512,632 |

## Correctness fixes

The errors in 014 and 019 were in Micromath's Boolean proof reconstruction.
The old tautology procedure could mishandle overlapping atoms: splitting an
atom inside another supplied atom changed the latter's shape, so subsequent
splitting could leave a nonclosed expression for the final evaluator.
The new prover abstracts supplied atoms before searching, so their internal
structure and ordering cannot cause this failure.

We also fixed binder/template instantiation and comparison of rounded versus
unrounded predicates encountered during regression testing. Removing rounding
in those comparisons requires a proved Boolean-valuedness equality; opaque
terms are not silently treated as Boolean-valued.

The Boolean prover itself needs only the Boolean fragment and atom symbols,
with no rounding operation or Boolean-valuedness premises. It caches proved
schemas by shape, simplifies branches before splitting further, and memoizes
residual formulas. Repeated callers can retain a lemma handle and instantiate
it directly. Search still has exponential worst-case complexity and has an
explicit work budget; large SAT problems go through the SAT/LRAT path.

## Performance changes

- **Boolean encoding:** definitions are introduced only where needed. Asserted
  disjunctions remain clauses, and unshared associative AND/OR chains are packed
  into one gate. Small gate proofs reuse proved Boolean schemas instead of
  repeatedly invoking a general tautology search on concrete expressions.
- **Challenge metadata:** snapshots contain source assertions, source-variable
  mappings and presentation metadata. SAT gate descriptions, clause literals
  and other proof internals are reconstructed in memory by the prover. Legacy
  snapshots remain readable, and challenge printing retains its metadata.
- **Challenge construction:** the builder scans declarations, then compiles and
  releases one command at a time. Parser arrays start smaller, and ordinary
  challenge construction no longer allocates SAT bookkeeping. Seekable inputs
  are read twice; piped input is spooled to a temporary file.
- **Unused clauses:** an LRAT dependency pass identifies the input clauses
  needed by the final contradiction. Only those source/gate/theory clauses need
  formal proofs. This skips arithmetic conflicts that do not contribute.
- **Arithmetic normalization:** negative terms remain represented with `neg`,
  including `neg(2*x)`. Prepared coefficient-collection equalities and direct
  cancellation avoid repeated distributivity and numeral work. In the examined
  case-018 example, normalization plus cancellation fell from about 7,500 to
  2,200 kernel steps.
- **Source-clause transport:** SAT accepts the original disjunction trees, so
  the SMT-to-SAT clause-rebalancing proofs have been removed. Conjunction
  extraction also avoids an unnecessary step when only one child is needed.

The old challenge builder did construct a partial Boolean CNF from the source
before any arithmetic certificate was read; it did not yet have the complete
SAT problem. For 011 this created about 2.44 million gate clauses and over
8.4 million metadata entries. Under the memory cap, failure to enlarge the
metadata index caused a fallback to linear searches. Removing those internals
resolved the timeout. The subsequent parser changes reduced peak challenge
memory further, from about 930 MiB to 274 MiB, with build time around 1.4 seconds.
All five snapshots remained byte-identical across this last parser optimization.

The remaining costs vary by case. For example, 018 now takes 495,057 steps for
library preparation, 684,980 for source conversion, 9,034 for arithmetic
checking and 341,043 for SAT/LRAT checking. Source conversion mainly proves
that the needed clauses follow from the source conjunction; globally true
gate/theory clauses are proved separately. For 011, SAT/LRAT checking is the
largest component, at 2,005,854 of 2,931,995 steps. Arithmetic evaluation is
therefore no longer the dominant cost in these examples.

## Replaying without buffering the proof

The supplied `replay.sh` already uses the recommended `--raw` streaming mode.
It avoids retaining all proof instructions for export pruning and does not
write a raw proof file. The equivalent proof/checking pipeline is:

```sh
set -o pipefail
./smt/prove-lia challenge.umd micromath-v2.sexp - --raw --cadical /path/to/cadical |
    ./check-solution challenge.umd -
```

Both processes must succeed, and the checker must report `challenge proven`.
The prover still retains live expressions, lemmas and SAT data; `--raw` removes
the proof-recording buffer, not all working memory. The same option is available
for LRA. Saving and reusing an arithmetic theory can also amortize library
preparation across problems.

Validation of the selected fixes in a clean source tree includes the full
`make check` suite, rational-proof tests, the five complete feedback replays,
malformed-input and stdin checks, and a challenge with 100,000 small assertions
built under a 64 MiB address-space limit.
