# Needed theory blocks in the cf219 refutation

cf219 was selected because it produced the largest Boolean certificate in the
633-case survey. It has 22 vertices, a 14-vertex boundary and selected
contraction edge `(v1,v2)`. Its bulk calculation uses 36 pruning rounds. The
original checked certificate has 1,315,258 kernel steps / 18,375,935 bytes.

## Dependency result

The input has 420 graph/color/lex clauses and 12,848 generalized boundary
blocks. Backward tracing from the LRAT's empty clause retains:

| Item | Supplied | Retained |
|---|---:|---:|
| Graph/color/lex clauses | 420 | 253 |
| Generalized boundary blocks | 12,848 | **3,391** |
| Learned clauses | 4,902 | 3,952 |

Thus **9,457 blocks (73.61%) are absent from this refutation's dependency
closure**. This is a sufficient core for this particular proof, not a minimum
unsatisfiable core or a claim that every retained block is indispensable.

The analyzer also validates each RUP step and traces the conflict backward
through assignment reasons. It can remove satisfied hints, trailing hints and
irrelevant propagations. On cf219 this does not improve on the ordinary
backward hint closure: both retain the same clauses and 74,822 hint occurrences.
The complete trace has 77,095 hint occurrences, including unused derivations.

The reduced CNF and trimmed LRAT were replayed independently through Micromath.
Their certificate has **1,306,507 steps / 18,243,068 bytes**, generated with
2,077,000 calls, and the independent checker reports `challenge proven`.
The source run's CNF, challenge and original certificate hashes match the
catalog run exactly. The reduced challenge is a stronger refutation of fewer
premises, not the identical original challenge. Its modest certificate saving
also reflects that the SAT exporter already prunes dependencies effectively.

## Types and sizes

These clauses forbid partial boundary-color assignments. They are generalized
blocks from the final surviving-state set, **not records of individual Kempe
flips**. For each block we consider every proper four-coloring of the boundary
cycle consistent with its fixed colors, without restricting to contraction
colorings or lex representatives:

- **Direct-only:** all such colorings extend to the original uncontracted
  interior. No Kempe elimination is needed for this block.
- **Kempe-only:** none directly extends; all are eliminated by the pruning
  calculation.
- **Mixed:** some directly extend and others require Kempe elimination.

Classification uses all palette images of the independently host-checked
initial extension set. A cycle dynamic program counts proper completions.
The producer's full-survivor exclusion audit justifies calling the non-direct
completions Kempe-eliminated. LRAT alone does not prove that theory fact.

| Fixed vertices / clause literals | Direct-only | Kempe-only | Mixed | Total |
|---|---:|---:|---:|---:|
| 4 | 0 | 0 | 4 | 4 |
| 6 | 0 | 0 | 8 | 8 |
| 7 | 0 | 0 | 113 | 113 |
| 8 | 1 | 0 | 387 | 388 |
| 9 | 0 | 0 | 564 | 564 |
| 10 | 6 | 32 | 912 | 950 |
| 11 | 0 | 109 | 781 | 890 |
| 12 | 0 | 85 | 345 | 430 |
| 13 | 0 | 11 | 33 | 44 |
| **Total** | **7** | **237** | **3,147** | **3,391** |

The retained blocks have 34,057 literals, mean width 10.043 and median width 10.
There are **3,384 Kempe-dependent blocks** (Kempe-only plus mixed). The full
input contained 31 direct-only, 816 Kempe-only and 12,001 mixed blocks.
Among the retained blocks, there are **1,972 distinct patterns modulo global
palette renaming**, keeping vertex positions fixed. This suggests a possible
sharing interface; it is not a measured saving in Kempe proof steps.

Three concrete retained blocks illustrate the distinction. Each line below
is a *forbidden simultaneous assignment*, hence represents the disjunction of
its negations in the CNF:

| Input clause ID | Type | Forbidden assignment | Direct / Kempe completions |
|---|---|---|---:|
| 7671 | Direct-only | `v10=1 v12=2 v11=3 v14=2 v16=0 v18=2 v20=0 v21=2` | 64 / 0 |
| 433 | Kempe-only | `v9=1 v12=0 v11=1 v14=2 v16=0 v18=2 v17=3 v20=1 v21=3 v8=2` | 0 / 16 |
| 2988 | Mixed | `v10=0 v12=2 v11=1 v8=3` | 3,991 / 25,533 |

Summing per-block completions gives 140,757 direct and 334,460 Kempe-eliminated
colorings, **with overlap between blocks**. These are neither distinct-state
counts nor flip counts. In particular a short clause can need a broad theory
argument. The 36 global pruning rounds are not a minimal flip count for a
block, and the current LRAT contains no single-flip/multi-flip witness tags.

The next theory-certificate interface should target the 3,384 Kempe-dependent
blocks and the seven extension-only blocks, allowing shared lemmas/palette
transport. Their derivations may still need intermediate facts about other
states. Dropping 73.61% of final blocks does **not** establish a corresponding
reduction in the internal Kempe calculation.

## Artifacts, validation and reproduction

The retained analysis directory is `build/four-color/cf219-lrat-core/`:

- `full.coverage.cnf`, `full.lrat`: unchanged original SAT inputs and proof.
- `problem.json`: geometry, initial extension states and producer audit metadata.
- `blocks.csv`: all block IDs, raw/core use flags, types, widths, numbers of
  direct/Kempe completions and explicit vertex-color assignments.
- `core.coverage.cnf`, `core.lrat`: renumbered sufficient core and its proof.
- `analysis.json`: counts, histograms and independent core replay measurements.

The supervised run is in `build/four-color/cf219-lrat-core.json`. It took
99.60 seconds including regenerating and checking the original proof. Analysis
itself took 3.00 seconds; the core's kernel proof generation took 0.827 seconds.
Peak process-group RSS was 1,024.99 MiB and temporary files 53.05 MiB, under
the 1.5 GiB memory / 1 GiB temporary-disk / 600-second limits. Only about 3.6 MB
of requested analysis artifacts remain; kernel dumps and certificates were
removed.

Reanalyze the saved small files without regenerating the expensive theory data:

```
python3 prover/four-color/experiment/lrat-core.py \
  build/four-color/cf219-lrat-core/full.coverage.cnf \
  build/four-color/cf219-lrat-core/full.lrat \
  --metadata build/four-color/cf219-lrat-core/problem.json \
  --output build/four-color/cf219-core-review
```

This standalone command validates the trimmed LRAT. The integration option
`enumerated-diagram.py --analysis-dir NEW_DIRECTORY --kernel` also generates
and independently checks its Micromath proof; it requires minimized one-hot
encoding and a fresh artifact directory. The regression target is
`make check-four-color-enumerated`: it covers reason slicing, deleted ancestors,
irrelevant/trailing hints, invalid references, tautologies, empty input clauses,
exhaustive small-cycle counts, all three block types, and a full small-case
Micromath replay of the reduced core.
