# Complete pipeline on smaller diagrams

This records the initial batch. Subsequent [small-case optimizations](SmallOptimizations.md)
reduce its total to 1,585,579 steps / 22,425,189 bytes.

Ten catalog configurations were checked sequentially on 2026-11-20. They span
boundary lengths 6–12, total vertex counts 10–20, and both single-edge and
four-edge contractions. Selection used these structural sizes, before measuring
kernel costs; this is a small representative batch, not a random catalog sample.

Every graph was replayed twice with the same selected witness, SAT clauses and
LRAT: the previous fixed-five-label/single-label-observer pipeline, and the
current adaptive-layout/block-observer pipeline. Both use the two-substitution
RUP transport. All **20 certificates passed both the main and independent C
checkers**, with no failures. Recipe preparation is included in the call/step
counts. Generic experimental interfaces remain admitted; these are not yet
reducibility theorems from the ordinary axioms. Assumption counts agree between
each pair of runs.

## Kernel and certificate costs

| Configuration | Vertices / boundary | Contract edges | Generated calls | Exported steps | Certificate bytes | Step reduction |
|---|---:|---:|---:|---:|---:|---:|
| cf001 | 10 / 6 | 1 | 38,152 | 19,934 | 190,391 | 0.50% |
| cf002 | 11 / 7 | 1 | 46,916 | 26,387 | 253,029 | 1.74% |
| cf003 | 15 / 8 | 1 | 135,416 | 81,926 | 1,107,894 | 1.36% |
| cf004 | 12 / 8 | 4 | 38,523 | 19,775 | 189,207 | 0.97% |
| cf006 | 16 / 9 | 1 | 192,693 | 122,192 | 1,684,009 | 3.30% |
| cf009 | 17 / 10 | 1 | 268,159 | 189,474 | 2,635,219 | 5.76% |
| cf015 | 18 / 11 | 4 | 209,004 | 142,274 | 1,949,589 | 5.89% |
| cf016 | 19 / 11 | 1 | 563,337 | 417,398 | 5,859,705 | 9.10% |
| cf020 | 20 / 12 | 4 | 437,284 | 320,396 | 4,440,957 | 7.16% |
| cf022 | 20 / 12 | 1 | 1,092,975 | 856,624 | 12,214,292 | 8.61% |

Across the batch: **2,196,380 steps / 30,524,292 bytes**,
versus 2,370,177 / 32,977,693 previously: **7.33% fewer steps**
and **7.44% fewer bytes**. Generated calls fell from
3,214,095 to 3,022,459. Each file includes its own library preparation;
these totals do not assume sharing across configurations. Every case improved
in both steps and bytes; no claim of timing improvement is made for individual
millisecond-sized runs. The effect is small on the tiniest configurations and
more substantial on larger ones.

## Time, memory and slots

Times below are individual local wall-time measurements. Export time includes
layout planning, experimental prefix setup, generation and dependency-pruned
export. It excludes host closure/witness selection, SAT-input construction,
CaDiCaL and the two checks. Peak RSS belongs to that exporter process.

| Configuration | Closure + witness search (s) | Export (s) | Layout planning (s) | Main / independent check (s) | Peak RSS (MiB) | Peak slots |
|---|---:|---:|---:|---:|---:|---:|
| cf001 | 0.069 | 0.023 | 0.0001 | 0.003 / 0.003 | 24.8 | 145,451 |
| cf002 | 0.068 | 0.030 | 0.0003 | 0.004 / 0.003 | 30.0 | 148,445 |
| cf003 | 0.128 | 0.059 | 0.0008 | 0.007 / 0.006 | 40.5 | 166,941 |
| cf004 | 0.122 | 0.026 | 0.0002 | 0.004 / 0.003 | 27.8 | 148,139 |
| cf006 | 0.139 | 0.087 | 0.0032 | 0.009 / 0.008 | 49.2 | 178,478 |
| cf009 | 0.161 | 0.129 | 0.0109 | 0.012 / 0.012 | 59.4 | 197,508 |
| cf015 | 0.264 | 0.103 | 0.0083 | 0.010 / 0.010 | 51.6 | 200,011 |
| cf016 | 0.426 | 0.324 | 0.0404 | 0.023 / 0.023 | 103.9 | 276,104 |
| cf020 | 0.651 | 0.266 | 0.0363 | 0.018 / 0.018 | 88.6 | 269,018 |
| cf022 | 1.482 | 0.817 | 0.1234 | 0.079 / 0.054 | 182.8 | 378,851 |

SAT-input construction takes 0.005–0.320 seconds per graph; CaDiCaL takes
0.002–0.021 seconds. The largest case, cf022, needs roughly 1.48 seconds of
closure/witness search before its 0.82-second export. The fixed evaluation
caches reserve 131,072 theorem slots even for tiny examples; consequently
small-case slot counts should not be interpreted as 145,000 useful retained
mathematical facts. No new cache-sizing optimization was attempted here.

## Chosen layouts and mathematical workload

| Configuration | Derived Kempe boundaries | Predecessor uses | Chosen label-block lengths |
|---|---:|---:|---|
| cf001 | 8 | 17 | 1,1,1,1,1,1 |
| cf002 | 32 | 76 | 2,1,1,1,1,1 |
| cf003 | 65 | 168 | 3,1,1,1,1,1 |
| cf004 | 10 | 27 | 1,1,1,1,1,1,1,1 |
| cf006 | 251 | 704 | 3,2,1,1,1,1 |
| cf009 | 793 | 2,475 | 4,2,1,1,1,1 |
| cf015 | 436 | 1,638 | 3,3,2,1,1,1 |
| cf016 | 2,523 | 9,046 | 4,2,2,1,1,1 |
| cf020 | 1,800 | 7,187 | 4,3,2,1,1,1 |
| cf022 | 6,318 | 24,591 | 4,3,2,1,1,1 |

The smallest cases choose single labels rather than paying for long recipes.
As reuse increases, the planner introduces longer prefixes while keeping
short tails. This supports using a reuse-based layout rather than applying
cf219’s layout blindly to every diagram. It does not establish optimality of
the planner or predict performance on the hardest catalog configurations.

Generated work is decomposed below; the final column includes shared Boolean
preparation, broad interior-family exclusions, initial SAT premises and final
assembly. It is the remainder of the recorded total, not an unmeasured cost.

| Configuration | Seeds | Kempe counts/flips/transport/joins/closing | Native observations + inputs | SAT replay | Other preparation / assembly |
|---|---:|---:|---:|---:|---:|
| cf001 | 714 | 303 | 854 | 17,759 | 18,522 |
| cf002 | 1,673 | 1,231 | 1,575 | 22,258 | 20,179 |
| cf003 | 5,929 | 2,589 | 3,057 | 61,290 | 62,551 |
| cf004 | 1,132 | 514 | 752 | 17,019 | 19,106 |
| cf006 | 13,354 | 8,953 | 6,448 | 86,300 | 77,638 |
| cf009 | 24,276 | 27,042 | 16,083 | 118,335 | 82,423 |
| cf015 | 30,724 | 21,864 | 5,741 | 83,648 | 67,027 |
| cf016 | 75,412 | 86,215 | 33,377 | 232,362 | 135,971 |
| cf020 | 93,442 | 76,645 | 13,070 | 147,708 | 106,419 |
| cf022 | 136,726 | 213,754 | 136,087 | 403,140 | 203,268 |

## Reproduction and retained data

```sh
make -j2 build/four-color/bulk build/four-color/swap-cost \
  build/four-color/family-blocks build/four-color/flip-certificate \
  build/four-color/independent-check check-solution
python3 prover/four-color/experiment/diagram-survey.py \
  --output build/four-color/NEW-SMALL-DIAGRAM-BATCH
```

Use `--configurations cf001 cf004 ...` for a different subset. The survey
rejects boundary lengths above 12, bounds host preparation stages to 120 seconds
and 1.5 GiB where applicable, uses the existing bounded exporter, and kills the
whole process group on an outer timeout. Runs are sequential. Witnesses,
closure tables, CNFs, LRATs, dumps and Micromath proofs are temporary.

Main report: `build/four-color/small-diagram-batch/summary.json`, including
catalog and executable hashes, witness hashes, both variants’ full counters
and resource/check results. Per-configuration directories retain the graph,
selection report, small logs and compressed assumption inventory. The retained
batch occupies about 10 MB; total workspace remains about 2.1 GB.

The survey itself was smoke-tested on cf001 and rerun on cf001/cf004 after
adding reproducibility metadata and summary totals. No prover, kernel,
ordinary-axiom or checker changes were needed.
