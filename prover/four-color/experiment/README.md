# Experimental executables

These programs do not establish reducibility from the standard axioms.
See [Experiment.md](../Experiment.md) for the assumptions, checked contracts,
measurements and scaling limits.

`diagram-replay.py` now derives seed-family inclusions from a shared seed
predicate and global Boolean laws. `--admitted-seeds` retains the old generated
family assumptions for comparison. See [SeedInterfaces.md](../SeedInterfaces.md)
for the precise remaining semantic debt and measured costs.

* `diagram-survey.py`: bounded sequential comparison of complete certificates
  on ten smaller catalog graphs, using the same witness for the current and
  previous block/observer modes. Both checkers run for every certificate;
  only small reports survive. `--comparison families`, `seeds`, `recipes`,
  `eager` and `cache` reproduce the focused trials; use `--inputs individuals`
  for the winning small-case path. See [SmallDiagrams.md](../SmallDiagrams.md)
  and [SmallOptimizations.md](../SmallOptimizations.md).
* `classify-separators.cpp` and `separator-survey.py`: classify bulk blocks by
  boundary-preserving single-cut repairs, export explicit cut witnesses, rerun
  SAT with separator clauses, and independently check LRAT and optional Micromath
  Boolean replay. See [SeparatorClassification.md](../SeparatorClassification.md).

* `catalog-survey.py`: bounded parallel catalog-wide measurement with inherited
  memory/file limits, monitored process-group/time/disk limits, cleanup, and
  resumable compact reports. See [Catalog.md](../Catalog.md).
* `lrat-core.py`: validates RUP, traces needed input clauses, writes a checked
  reduced CNF/LRAT, and classifies generalized blocks as direct-only,
  Kempe-only or mixed. `enumerated-diagram.py --analysis-dir NEW_DIRECTORY`
  connects it to the producer and, with `--kernel`, checks the core in Micromath.
  See [ConflictDependencies.md](../ConflictDependencies.md) for cf219's result
  and the distinction between boundary blocks and individual flip witnesses.
* `enumerated-diagram.py`: complete cf110 baseline. The existing bulk Kempe
  computation supplies offline boundary blocks, then a single SAT run refutes
  the full vertex-color diagram. LRAT and optional Micromath replay are checked;
  the Kempe recurrence itself remains outside that certificate. Keeps only a
  compact report. `boundary-blocks.py` minimizes these blocks against the full
  survivor set, combining different repaired completions; `--blocks exact`
  retains the baseline. Vertex colors default to `--colors onehot`;
  `--colors hybrid` retains the bit-plus-indicator encoding. See [FullDiagram.md](../FullDiagram.md).
* `full-diagram.cpp`: full single-edge contraction SAT/theory experiment. The
  main formula colors the complete diagram; `component-theory.h` supplies early
  partial-assignment separation conflicts, with a multi-step matching fallback
  at complete colorings. `full-check.py` reconstructs all theory inputs and
  independently checks incremental RUP traces from `incremental-rup.cpp`.
  `full-survey.py` runs bounded trials and optional final Micromath replay.
  See [FullDiagram.md](../FullDiagram.md); incremental cf110 discovery is not yet closed (the offline baseline is).
* `component-probe.cpp`: diagnostic counterexample search for the insufficient
  single-swap criterion. It fixes red endpoints to 0 and finds colorings where
  all three `(0,c)` subgraphs already connect them inside the diagram.
* `color-cubes.cpp`: graph-color SAT with lexicographic palette symmetry and
  projection to families of boundary colorings; no boundary-state enumeration.
* `symbolic-kempe.cpp`: symbolic matching/switch coverage with graph-color SAT.
  `color-sat.h` shares the primitive encodings. `symbolic-check.py` independently
  checks witnesses/CNF/RUP, and `symbolic-survey.py` runs bounded cf110 trials.
  `symbolic-replay.py` also translates the Boolean LRAT refutations through the
  existing SAT prover and independently checks their Micromath certificates.
  See [SymbolicSAT.md](../SymbolicSAT.md).
* `minimize-survey.py`: measures short/prime Kempe conflicts at the theory/SAT
  interface; `conflict-proof.py` additionally composes a checked derivation via
  the old wide-cut interface for comparison. See
  [ConflictMinimization.md](../ConflictMinimization.md).
* `lazy-sat.cpp`: incremental CaDiCaL candidates and checked Kempe coverage
  clauses; `lazy-sat-survey.py` compares dense/sparse/fixed-target modes and
  `lazy-sat-audit.py` independently checks the resulting dual-Horn consequence.
  See [LazySAT.md](../LazySAT.md) for the semantic boundary and results.
* `bulk.c`: shared ternary/quaternary set computations and complete Kempe
  pruning; see [Sharing.md](../Sharing.md). Counts mathematical operation
  instances, not kernel steps.
* `kempe-certificate.c`: isolated assumed-interface kernel replay of that
  recurrence, with clamped input colors and guarded SAT clause outputs. Small
  complete tests pass; the whole-table strategy is too expensive on cf219.
  `kempe-replay.py` bounds runs and streams proofs to the independent checker
  and a byte-counting compressor without retaining large artifacts. It does
  not prove graph/extension-table correspondence or the generic Kempe law.
* `draw-kempe-cut.py`: host-checked cf219 partial coloring and a two-vertex
  recoloring that preserves the whole boundary. Writes SVG/PDF/PNG and JSON;
  illustrates a directly justifiable conflict instead of a bulk pruning proof.
* `bulk-input.py`: untrusted contraction-program translation.
* `bulk-survey.py`: bounded complete-configuration measurements and initial
  table construction for all 633 configurations.
* `coverage.c`: builds the experimental challenge and its independently checked
  proof. By default, deduplicates masks and chooses a small sufficient cover;
  `--matrix` retains the older partition-by-partition comparison.
* `direct.c`: absorption-form Boolean proof generation with lazy clause facts,
  constraint propagation, goal-directed branching and exact kernel inferences.
* `workload.c`: untrusted complete-catalog census using the reference H/Y/rotation
  coloring recurrence. `--sample FILE` seeks one first-generation elimination;
  `--dag` measures structural sharing in the initial trace tables. It does not
  prove the recurrence or determine full iterative Kempe closure.
* `estimate.py`: runs the census and independently checks a bounded sample at
  every catalog ring size, then reports explicit per-state extrapolations.

```
make -j2 check-four-color-experiment check-four-color-bulk
python3 prover/four-color/experiment/estimate.py build/four-color/reference/configurations.v
```

The reference file is optional and locally supplied; this command does not
fetch anything. The script checks 1–3 configurations per ring by default
(first, middle and last in catalog order); these are not random samples or
worst-case bounds. It processes **all 633 configurations** for the state counts.
Only small reports/CSV remain under `build/four-color`; sample dumps/proofs are
created in a temporary directory and removed. `FC_PROFILE=1` enables the existing
kernel-call profiler for `coverage-experiment`.
