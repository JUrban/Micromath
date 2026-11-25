# Assumption-based Kempe coverage experiment

This is the isolated experiment requested by the user: assume useful generic
interfaces temporarily and measure the computational proof. **It is not a
reducibility proof or a proof of the four-color theorem.** Standard axioms,
kernel and independent checker are unchanged. Extra assumptions live only in
the experimental `.umd`.

## Reproduce

```
make -j2 check-four-color-experiment
```

The test independently checks successful certificates, compares identical
starting dumps, tests incorrect witnesses, and deletes its large artifacts.
Its small report is `build/four-color/coverage-results.json`.

For a single elimination:

```
build/four-color/pilot search prover/four-color/data/cf001.config /tmp/cf001.cert
build/four-color/pilot step prover/four-color/data/cf001.config /tmp/cf001.cert 0 /tmp/cf001.step
build/four-color/coverage-experiment /tmp/cf001.step /tmp/cf001-proof
./check-solution /tmp/cf001-proof.umd /tmp/cf001-proof.ump
```

Additional `.step` inputs can follow the output prefix; they must have the same
ring size. `--matrix` restores the older partition-by-partition statement;
the default statement uses a compressed mask cover. `--generic` selects the generic Boolean prover comparison;
`--no-cache` disables normalization caching. Neither changes the statement.
The current builder supports rings 3–14 and limits generated calls to five
million per invocation. The `.step` text interchange is experimental.

## Checked statement and representation

For a fixed proper boundary coloring and nonzero color-pair choice, prove
that **every valid partition admits one of the supplied masks**, and that its
flip followed by the supplied color permutation equals the specified target.
Source properness and permutation bijectivity are also kernel calculations.
The target's extendability or prior elimination remains a later consumer
obligation, alongside initial-coloring coverage and generic Kempe soundness.

The untrusted producer initially supplies one witness per enumerated partition.
The proof builder deduplicates those witnesses and greedily selects a small
cover. A chosen mask can cover many partitions. The resulting coverage theorem
is proved for an arbitrary symbolic partition; it does not trust enumeration
or the greedy selection. Removing a redundant row is allowed. Omitting all
masks needed by a valid partition fails the kernel derivation. Invalid selected
flip/target calculations fail too. The older `--matrix` mode still demands
coverage of each explicit partition pattern and has its original negative tests.

Colors are pairs of Boolean bits. States, masks and palettes are balanced pair
trees. A partition is a symmetric relation with `r*(r-1)/2` Boolean entries
extracted from kernel `X`; diagonal entries and symmetry are structural.
Validity requires related positions to have the same color pair, adjacent
positions with the same color pair to be related, transitivity, and merging
of interleaved related pairs. Both complementary color pairs occur together.

In the new statement a row is just `maskConstant(mask,P) && targetCheck`.
The challenge says validity implies the disjunction of these rows. In matrix
mode a row additionally names its exact partition. The new statement preserves
the existential witness contract needed by Kempe soundness; it deliberately
does not assert an irrelevant partition-by-partition enumeration.

The proof is a kernel identity uniform in `X`. An opaque `all` wrapper packages
it; only its value on the constant true predicate is needed.

## Explicit experimental assumptions

Before proof recording, `coverage.c` introduces eleven generic equations and
writes their exact kernel bodies to `PREFIX.assumptions`:

1. Six operation characterizations: partition validity, block-constant masks,
   flipping, palette renaming, vector equality and matrix equality. Each opaque
   symbol is equated with an explicit fixed-width Boolean/pair formula.
2. Mask-check transport under equality of partition matrices, retaining its
   surrounding conjunction.
3. Three Boolean templates: unit absorption and two branch-joining equations.
4. `all(true) = true`.

No per-instance coverage or successful-witness result is assumed. These generic
interfaces still need definition/proof in the actual library. Their derivation
cost is deliberately excluded from this experiment; existing Boolean library
preparation during proof recording is included.

## Direct Boolean inference

`direct.c` uses absorption facts `M = M && B`. It calls neither the SAT/LRAT
checker nor a SAT solver. From `M = M && (A || B)` and `M = M && !A`, instantiate
`K = K && B`, where `K = (M && (A || B)) && !A`, simplifying its input with those
facts. Clause orientations and inherited facts are cached. Constraints propagate
before branching; prepared equations join the two branches. This is a template
application, not a claim of one kernel operation for the complete inference.

Repeated exact validity/pattern expressions share their coverage proof. A
separate normalization cache shares closed witness calculations. Mask transport
reduces each symbolic check to its concrete partition check. Intermediate facts
remain absorption equalities instead of repeatedly becoming implications.

## Current optimization measurements, 2026-11-19

Compared with the initial direct implementation:

| Workload | Generated before → after | Exported before → after | Bytes before → after |
|---|---:|---:|---:|
| All 15 cf001 eliminations | 268,008 → 50,498 | 78,925 → 39,997 | 777,169 → 400,922 |
| First cf328 elimination | 1,815,713 → 66,826 | 734,243 → 49,015 | 7,327,731 → 476,058 |

Generated calls fall by 81.2% and 96.3%, respectively. Process CPU drops from
about 0.067 to 0.020 seconds on cf001, and 0.456 to 0.026 on cf328. Peak live slots
are 18,202 and 30,925; highest exported slots are 2,505 and 4,775. Current
measurements are in `coverage-results.json`; times vary by run.

Changes with measured benefit:

- Prepare truth tables once; use direct congruence instead of reversing argument
  equations; instantiate both sides of an operation equation together.
- Keep bounded, copy-free sharing of applications/instances and reflexivities.
- Normalize Boolean annihilators lazily and reuse constant-side schemas.
- Check a small sufficient set of masks instead of one witness per partition.
- Choose branch variables from unresolved mask conditions.
- Derive conjunct/clause facts only when consumed. This last change alone takes
  cf001 from 63,357 to 50,498 generated calls with **identical exported steps and
  bytes**, avoiding work formerly discarded by export.

Cf001 now partitions into 9,551 normalization, 21,499 coverage, 19,008 witness
and 440 assembly/preparation calls. Larger rings 11–14 were sampled and checked
independently as well. Across 23 first-generation samples, 25,901 partition rows
become 135 selected masks. This is a measured 192-fold reduction in witness
checks, not a prediction for every elimination in the catalog.

`--matrix` with the new generation improvements costs 86,734 generated / 73,558
exported on cf001. It isolates generation improvements from the change in
statement representation. `--generic` compares Boolean engines on identical
compact-mask dumps (583,118 generated / 417,975 exported on cf001).

## Initial measurements (historical comparison)

All 15 cf001 eliminations, 90 witness rows, 11 distinct coverage families:

| Method | Generated calls | Exported steps | Certificate bytes | Process CPU |
|---|---:|---:|---:|---:|
| Generic Boolean prover | 1,375,017 | 498,472 | 5,206,297 | 0.373 s |
| Direct absorption | 268,008 | 78,925 | 777,169 | 0.067 s |

Exported steps fall by 84.2%, bytes by 85.1%. Direct generation comprises
38,442 normalization calls, 96,994 coverage calls, 124,547 witness calls and
8,025 assembly/remaining-preparation calls. Generic coverage alone costs
1,203,686 calls. Peak live slots fall from 94,135 to 30,303; highest exported
slot from 16,994 to 3,468. Direct independent checking takes about 0.003 seconds.

First elimination only of each sample:

| Configuration | Ring | Partition rows | Generated | Exported | Bytes |
|---|---:|---:|---:|---:|---:|
| cf001 | 6 | 12 | 72,100 | 22,005 | 212,223 |
| cf002 | 7 | 12 | 84,494 | 27,018 | 261,183 |
| cf006 | 9 | 55 | 352,453 | 132,993 | 1,297,549 |
| cf328 | 10 | 273 | 1,815,713 | 734,243 | 7,327,731 |

These are not whole-configuration costs. The largest run uses about 101 MiB
peak RSS, 124,308 peak live slots, highest exported slot 10,105 and 0.456 CPU
seconds. Disabling normalization sharing on the first cf001 step raises
generation from 72,100 to 796,244 calls and CPU from 0.015 to 0.089 seconds,
while exporting identical 22,005-step/212,223-byte certificates.

## Full-catalog census and feasibility

Reproduce with the locally supplied reference (no download):

```
make -j2 build/four-color/workload build/four-color/coverage-experiment check-solution
python3 prover/four-color/experiment/estimate.py build/four-color/reference/configurations.v
```

The untrusted census evaluates the initial H/Y/rotation coloring recurrence for
**all 633 configurations**, and independently checks samples from every ring
size. Its source hash and measurements are in `estimate-results.json`; detailed
counts are in `catalog-workload.csv`.

- 44,747,691 canonical proper boundary states.
- 4,806,391 extend initially; 39,941,300 do not.
- If all initially nonextendable states were processed using the old explicit
  partition representation, choosing the cheapest or most expensive color pair
  per state would give 1,563,282,948–29,689,976,423 partition rows. These are
  workload scenarios, not a claim that all those states must be eliminated or
  that the cheapest pair gives successful witnesses.

Compact masks remove the requirement for that many separate witness checks:
for example, a ring-14 sample reduces 7,752 rows to 8 masks. However, this does
**not** make the per-state pipeline feasible yet. Applying the measured
first-generation per-state costs by ring to all initially nonextendable states
projects approximately **2.8–4.9 trillion exported steps (28–49 TB)**, with a
central scenario of 3.2 trillion steps. This assumes separate state proofs, gives
no credit for sharing between states, and excludes initial-coloring proofs,
contractions, discharging and mathematical library preparation. Samples are
first/middle/last configurations, not random samples or worst-case bounds;
later eliminations may behave differently. This is evidence against scaling
this representation, not a forecast for an optimized complete proof.

The newer [sharing investigation](Sharing.md) implements the proposed bulk
recurrences and measures complete configurations. Its operation counts are
untrusted computation measurements, distinct from the kernel certificates here.

The next architecture should operate on **sets of states** represented by
hash-consed finite trees. The census represents the initial trace tables of all
633 configurations with **407,244 distinct ternary nodes**, versus 67,667,718
node occurrences visited while constructing those trees. This measures sharing
of the final initial-state representations only: it does not establish the cost
of H/Y transformations, union, contraction, or Kempe closure on them, nor provide
kernel proofs of those operations.

Next experiment: implement and memoize operations on these shared subtrees,
count distinct operation instances, then replay a bounded example using generic
operation equations. Pair that with run-contraction/rotation coverage lemmas so
coverage is shared by families, not repeated for each coloring. Preserve the
full set-level coverage invariant. Do not turn the billion-row estimate into
billions of individual proof obligations or merely move it to a larger server.
