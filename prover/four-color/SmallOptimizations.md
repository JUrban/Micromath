# Optimizations for smaller diagrams

The follow-up tested input representation, seed preparation, SAT recipe choices,
and evaluation-cache sizing in that order. Results below use the same ten graphs
as [SmallDiagrams.md](SmallDiagrams.md). Every completed trial passed the main
and independent C checker. These remain experimental admitted-interface
computations, not ordinary-theory reducibility proofs. No new interface kind
or concrete target assumption was introduced.

## Retained result

| Configuration | Generated calls | Exported steps | Certificate bytes | Step reduction from prior batch | Peak slots |
|---|---:|---:|---:|---:|---:|
| cf001 | 22,941 | 14,978 | 141,452 | 24.9% | 13,778 |
| cf002 | 29,347 | 19,541 | 186,331 | 25.9% | 16,979 |
| cf003 | 57,606 | 40,705 | 532,387 | 50.3% | 31,945 |
| cf004 | 23,042 | 14,342 | 135,972 | 27.5% | 16,260 |
| cf006 | 90,991 | 67,450 | 913,639 | 44.8% | 51,943 |
| cf009 | 162,809 | 132,148 | 1,858,466 | 30.3% | 98,032 |
| cf015 | 136,913 | 107,721 | 1,495,676 | 24.3% | 103,394 |
| cf016 | 366,591 | 298,236 | 4,256,268 | 28.5% | 224,169 |
| cf020 | 314,648 | 258,678 | 3,707,144 | 19.3% | 229,036 |
| cf022 | 771,573 | 631,780 | 9,197,854 | 26.2% | 366,452 |

**Batch totals:** 1,976,461 generated calls, **1,585,579 exported steps /
22,425,189 bytes**. Compared with the previous current pipeline: **34.6% fewer
generated calls, 27.8% fewer exported steps and 26.5% fewer bytes**. Preparation
is included; each file independently prepares its library recipes.

## 1. Broad families versus individual boundary exclusions

Individual exclusions won on every smaller graph. Broad clauses save SAT input
rows, but constructing them specializes and simplifies a general interior-bit
expression, converts implication to absorption and imports the resulting clause.
For these cases that costs more than the SAT saving. For example, cf001 went
from 19,934 to 15,077 exported steps before any seed optimization.

The representation comparison uses the same selected Kempe witness but
necessarily changes SAT clauses, LRAT and the retained theory ancestors. The
reported cost includes all of those changes. It is not an isolated replay-cost
comparison. Removing broad clauses also removes the unused generic interior-bit
extension admission; this does not strengthen the assumptions.

The cf219 control still prefers broad families: individual exclusions cost
3,772,184 steps / 55,919,597 bytes, versus the then-current broad-family
3,626,169 / 53,677,462. The driver therefore uses individuals for rings of at
most 12 vertices and broad families above that. This is an initial heuristic
from the measured sample, not a claim of optimality for every configuration.
Explicit `--individuals` and `--families` override it.

Report: `build/four-color/small-family-comparison/summary.json`.

## 2. Prepare the seed implication once

For an interior family let `check` be its checked interior-coloring predicate
and `compatible` its boundary-compatibility predicate. The existing experimental
law has the form:

```
check && compatible = good && (check && compatible)
```

Use the kernel proof `true = check` once to derive:

```
compatible = good && compatible
```

Then each concrete seed consumes its actual proved compatibility equation in
three substitutions to obtain goodness. The truth-constancy instances are
cached by predicate. No per-seed instantiation of the interior check or generic
equality-normalization sequence remains. A three-call derivation of the generic
left identity is shared with boundary observations, reducing setup even on the
smallest cases. `seed_recipe_preparation` separately records this preparation
within the seed cost, not in addition to it.

The initial version regressed cf001 by 39 steps. Sharing the cheap left
identity removed that regression. The final preparation costs 100 calls on
cf001 and 1,882 on cf219. All original interior checks and corrupt-coloring
rejections remain. `MICROMATH_DIAGRAM_SEEDS=0` selects the previous path for
comparison; the new one is the default.

This also improves cf219: its seed phase drops from 556,383 to **304,795**
generated calls. The complete broad-family certificate becomes **4,040,354
generated calls; 3,419,294 exported steps; 51,526,285 bytes**. Peak slots are
1,025,669. Pruned generation/export took 3.11 s / 690,376 KiB RSS with the
saved layout; raw took 1.41 s / 289,004 KiB and exported 59,418,956 bytes.
Both checkers pass in both modes. Its admitted prefix remains 70,986 equations.

Reports: `small-seed-comparison`, `small-seed2-comparison`,
`small-final-cf219` and `small-final-cf219-raw` under `build/four-color/`.

## 3. Cheaper SAT recipes: keep the current default

Tuple-based inheritance was compared with the current two-substitution filter
exchange on all ten graphs, using individual exclusions and the improved seeds.
It saved only 134 steps on cf002 and one step on cf004 (where bytes increased);
it was worse on all other cases, including 35,657 extra steps on cf022.

Eager clause preparation was also tested on cf001, cf002, cf004, cf006, cf016
and cf022. It saved 238 steps on cf001, but lost on the other five, reaching
313,644 extra steps on cf022. There is no supported size-only rule for these
mixed small-case results. The existing lazy/exchange default remains, without
graph-ID special cases. Existing environment switches remain available for
manual comparisons; no new SAT backend was added.

Reports: `small-recipe-comparison` and `small-eager-comparison`.

## 4. Size the evaluation caches to the actual requests

The driver counts derived boundaries and predecessor uses after SAT dependency
pruning. It sizes the counter and flip caches independently, rounding up the
one-evaluation-per-label/request bound to a power of two, with a 64-entry floor
and the existing 65,536-entry cap. This is a capacity heuristic; cache entries
remain ordinary checked theorem applications, and collisions remain safe.

Every final cache comparison produced **byte-identical certificates and
snapshots**, verified by SHA-256. The smaller tables add at most 114 generated
calls on the tested graphs, due to repeated evaluations; pruning removes these.
Cf001 uses 128 flip slots and 64 counter slots instead of 65,536 each, reducing
peak slots from 144,658 to **13,778**. Larger cases retain the established caps.

The default is `--evaluation-cache auto`; `--evaluation-cache 65536` restores
fixed capacities. The low-level flip executable keeps its explicit cache
options unchanged. Final peak exporter memory ranges from 14.5 MiB on cf001
up to 164.1 MiB on cf022. No claim of reliable timing differences is made for
individual millisecond-sized runs.

Report: `build/four-color/small-final-batch/summary.json` (both cache variants,
full counters, resource measurements and file hashes). The earlier trial is
`small-cache-comparison/summary.json`.

## Reproduction and validation

```sh
python3 prover/four-color/experiment/diagram-survey.py \
  --comparison families --output build/four-color/NEW-INPUT-COMPARISON
python3 prover/four-color/experiment/diagram-survey.py \
  --comparison seeds --inputs individuals --output build/four-color/NEW-SEED-COMPARISON
python3 prover/four-color/experiment/diagram-survey.py \
  --comparison recipes --inputs individuals --output build/four-color/NEW-RECIPE-COMPARISON
python3 prover/four-color/experiment/diagram-survey.py \
  --comparison cache --inputs individuals --output build/four-color/NEW-FINAL-BATCH
```

Use `--comparison eager` for the eager/lazy trial. Both checkers run for every
variant. Timings and comparisons are single local runs, not statistical
benchmarks. The original input-family trial preceded the seed change; repeating
it now includes the cheaper seed implementation in both variants.

Additional validation: four-color families/flips/assembly tests, diagram
regressions with the legacy seed option, cf219 raw/pruned checks, and the small
wheel through the final automatic defaults in raw mode. No kernel, ordinary
axiom, independent-checker or shared SAT implementation was modified. Large
generated dumps, proofs and regenerated witnesses were removed. Workspace
remains about 2.1 GB.
