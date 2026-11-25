# SAT certificates for target-set coverage

The obligation measured here is:

> Every proper coloring of the contracted configuration has its boundary in T.

T is the target set computed from the contraction program. The SAT instance is
the negation: a valid contracted-diagram coloring whose boundary is **not** in T.
No directly extendable original-interior set, Kempe recurrence, survivor table,
or recoloring conflict is used to discharge this obligation. The bulk tool is
run with `--initial`, which constructs the original/contracted extension sets
without running any Kempe rounds; only the contracted set is used in the CNF.

Only the coverage direction is needed by the eventual reducibility proof:
proving every member of T good suffices. Extra members in T would make the
Kempe obligation stronger but would not invalidate coverage. The experiment
nevertheless represents exactly the computed target words.

## Boolean representation

Use four one-hot color atoms for each vertex. The base clauses assert:

- exactly one color per vertex;
- different colors across every non-contracted edge;
- equal colors across every contracted edge;
- lexicographic palette symmetry in the existing order: v0, the boundary,
  then the remaining interior vertices. No separate fixed-color units are added.

Target boundary classes are expanded into the palette images permitted by that
global lex convention. This is necessary because the boundary's first color
need not be color zero when an interior vertex precedes it.

Two encodings of non-membership are available:

- `exact`: one clause forbidding each target word.
- `dag`: a reduced shared four-way decision DAG. Each node reads one boundary
  vertex color and selects a child. Equal suffixes share a node, and a node with
  four identical children disappears. Leaves mean membership/non-membership.

Under the one-hot clauses, a DAG-node variable equals its selected child's
value. CNF clauses express those equivalences, and the root is asserted false.
The builder independently checks that every input word is accepted and that
the DAG's total accepted-word count equals the number of distinct input words.
Thus simplification does not silently replace the target set by a larger set.

These are kernel-checked **Boolean coverage certificates**. Connecting the
encoded vertex colors, finite graph, contractions and palette symmetry to the
general mathematical library remains a separate obligation. The certificates
do not prove Kempe soundness or the four-color theorem.

## Measurements and reproduction

The complete 633-configuration DAG run finished with **633 independent checker
successes**, no resource failures, and no omitted cases. It covers 3,268,809
target palette classes, represented by 13,075,225 lex-compatible boundary words
and 607,037 nonterminal DAG nodes summed over the separate diagrams.

| Full catalog measurement | Total |
|---|---:|
| Exported Micromath steps | **237,076,782** |
| Generated kernel calls | **314,155,998** |
| Plain `.ump` certificate bytes | **3,114,725,264** (3.11 GB / 2.90 GiB) |
| LRAT additions | 1,425,539 |
| LRAT bytes | 125,822,253 |
| CNF bytes | 60,270,313 |
| Two-worker elapsed time | 300.47 seconds |
| Total worker CPU time | 559.28 seconds |
| Micromath generation CPU time | 164.81 seconds |
| Independent Micromath checking CPU time | 13.70 seconds |

Generated-call attribution: 2,368,686 library preparation, 40,062,677 problem
setup, 271,720,837 RUP processing, and 3,798 outside those categories. These
partition generated calls; they are not a partition of the pruned exported
certificate. The largest case is cf312 with 2,381,101 exported steps /
32,820,952 bytes. cf219 contributes 535,102 steps / 7,420,440 bytes.

Observed peak worker-group memory was 488,271,872 bytes (about 466 MiB); sampled
combined temporary disk peaked at 71,122,734 bytes (about 68 MiB). The 3.11 GB
above is the sum of successively generated certificates, not retained workspace
usage. All five repeated pilot/campaign CNF, challenge, and proof hashes match.
Each target-set cardinality also agrees with the earlier completed catalog.

Reports: `build/four-color/target-catalog-dag.json` (per case) and
`build/four-color/target-catalog-summary.json` (compact totals).

These costs are higher than the previous 72,419,292-step Boolean campaign,
because the obligations differ. The previous SAT proofs could use generalized
Kempe blocks covering additional boundary colorings. Here SAT must establish
membership in the precise contracted target set, without those Kempe results.
Neither count includes a kernel proof of Kempe semantics.

The five-case pilot compares cf001, cf006, cf219, cf317 and cf562. For cf219:

| Encoding | Exported kernel steps | Certificate bytes |
|---|---:|---:|
| Exact target-word clauses | 4,871,488 | 68,930,795 |
| Shared target DAG | 535,102 | 7,420,440 |

The target contains 11,794 palette classes / 47,176 lex-compatible words; its
reduced DAG has 747 nonterminal nodes. Both encodings independently check.
On cf317, the exact encoding exceeded the 1.5-GiB address-space cap during proof
generation; its DAG certificate completed with 1,137,426 steps. The full catalog
therefore uses the DAG uniformly, including small cases where exact clauses can
be slightly cheaper.

```sh
make build/four-color/bulk build-axioms sat/build-challenge sat/prove-lrat \
     check-solution proof-slots check-four-color-targets

python3 prover/four-color/experiment/target-coverage.py \
  --configuration cf219 --encoding dag --kernel \
  --output build/four-color/target-cf219.json

python3 prover/four-color/experiment/catalog-survey.py \
  build/four-color/reference/configurations.v \
  --target-sets --target-encoding dag --jobs 2 --seconds 120 \
  --total-seconds 1800 --file-mib 256 --temp-mib 512 \
  --shared-temp-mib 1024 --output build/four-color/target-catalog-dag.json
```

Each case runs CaDiCaL, independently checks LRAT, translates it through the
Micromath Boolean prover, and checks the resulting certificate with
`check-solution`. The resource-bounded supervisor deletes temporary CNF, LRAT,
dump and proof files after each case, including failed/limited cases. Only
reports and small diagnostics survive. Cases have separate 1.5-GiB address-space
limits; aggregate temporary disk is capped at 1 GiB with two workers.

`tests/test-four-color-targets.py` checks the DAG CNF against exhaustive small
truth tables, including empty/full sets and skipped variables. For cf001, both
encodings are UNSAT with the full target set and become SAT when one genuine
target class is removed. This checks that coverage is not vacuous.

Totals sum independent per-diagram certificates, including repeated Boolean
library preparation. Generated kernel calls and exported steps are reported
separately. No Kempe or graph-library proof cost is included.
