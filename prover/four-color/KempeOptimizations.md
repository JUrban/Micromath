# Further Kempe proof optimizations: cf219

Follow-up: [derived block recipes and retained dependency optimization](BlockRecipes.md)
reduce the best result below from 4.35M to 2.39M exported steps.

This follows [the family investigation](FamilyBlocks.md). The starting point is
its **improved** concrete witness: 50,551 derived boundaries, 250,928 selected
flips, and a 5,175,918-step / 79,825,656-byte pruned certificate. All comparisons
below reach the same 11,794 cf219 targets. None is a sample of only easy states.

The certificates still use the isolated admitted generic interfaces described
in [ListFlips.md](ListFlips.md). Seed goodness is a hypothesis. Ordinary-theory
proofs of Kempe soundness, the interfaces and seed certification remain open.
No standard axiom, kernel or independent checker was changed.

## Ideas tested

### Share the actual dependencies

A short cover can select predecessors with expensive, mostly unshared proofs.
The selector now optionally prefers a predecessor that is a seed, is itself a
requested target, or has already been used by another constructed derivation.
All predecessors must still have been published earlier: this never permits a
cycle or assumes a future result.

The greedy score is newly covered matching cases divided by estimated cost.
Unpreferred predecessors receive a factor of two or four. The latter performed
better in the final trial. This is a heuristic, not a computed marginal DAG cost:
references from exploratory derivations can influence selection even if those
derivations are later pruned.

We also tested all three color-pair directions for each source, rather than
retaining the direction from the original witness. This adds search time for
little benefit. The recommended variant keeps the original direction.

### Improve a greedy cover locally

After greedy selection and removal of redundant choices, try replacing two
selected flips with one alternative covering every case that would otherwise
be lost. Matching coverage uses at most seven machine words per candidate
(429 cases maximum). Repeat until no such replacement exists.

This reduces selected flips, but does not always reduce the number of retained
predecessors: the alternative may bring in a different dependency chain. We
measure the resulting shared proof, rather than assuming local savings add up.
It proves the same generic cover condition and needs no new mathematical rule.

### Stop carrying irrelevant evaluator state

Once no switches remain, a vertex-list evaluator is just a fixed palette
permutation. Its former direction, previous color and swap state are redundant;
fold the swap into the permutation and share that terminal state.

When the remaining permutation is identity, use kernel symbol `X` as the
function. Applying it to a nonempty suffix takes one projection, without
traversing that suffix. The empty identity application is prepared once by a
kernel projection. This introduces **no additional assumed identity law**.
The ordinary transducer recurrences still check the preceding part of the list.

On the unchanged baseline witness this reduces exported steps by 1.57%.

### Store edge differences instead of vertex colors

For boundary colors `c[0], ..., c[n-1]`, store

```
e[i] = c[i] XOR c[(i+1) mod n]
```

These labels are in `{1,2,3}` for a proper coloring. The first vertex color is
already anchored at zero, so the edge sequence determines every vertex color.
XOR of all edge labels must be zero to close the cycle.

For direction `d`, an edge is active precisely when `e != d`. At a selected
active position, change its label from `e` to `e XOR d`; otherwise leave it
unchanged. Finally apply the fixed palette permutation to the labels. Every
permutation of four colors fixing zero is linear for this XOR operation.
The closing edge is processed too; the even whole-chord mask guarantees the
same recoloring as the anchored vertex implementation.

The transducer now needs only the direction, remaining compact mask and palette:
**no preceding vertex color or running swap state**. The baseline has 2,985
trace evaluator states instead of 7,838 vertex evaluator states. Terminal
identity/permutation sharing reduces these further to 2,981.

The trace count predicate checks length, nonzero edge labels, XOR closure, and
the number of active edges. The experimental seed/target predicates now act on
trace lists. The eventual library needs the encoding/reconstruction and flip
compatibility lemmas once; their proof costs are not included in this trial.

## Checked results

All certificate rows below use the same 65,536-entry bounded flip cache and
pruned export. Each completed certificate passed both `check-solution` and the
independent implementation checker.

| Change from the improved baseline | Exported steps | Certificate bytes |
|---|---:|---:|
| Baseline | 5,175,918 | 79,825,656 |
| Terminal state sharing only | 5,094,860 | 78,521,778 |
| Edge encoding only | 4,822,981 | 74,411,965 |
| Edge encoding + terminal sharing | 4,756,744 | 73,255,146 |
| Prefer seeds, all directions, vertex encoding + tail sharing | 5,002,752 | 77,057,677 |
| Prefer reused/target/seed predecessors, all directions, vertex + tails | 4,714,056 | 72,568,268 |
| Same dependency policy, edge encoding + tails | 4,399,768 | 67,684,249 |
| Also two-for-one cover exchange | 4,375,373 | 67,275,373 |
| Original direction, exchange, dependency penalty four, edges + tails | **4,348,764** | **66,868,367** |

The best measured combination saves **15.98% of exported steps**, **16.23% of
certificate bytes**, and **18.30% of generated calls** against the improved
baseline. These are incremental gains after the much larger cover-reselection
saving in the previous experiment.

A few negative or weak results matter:

- All-direction selection alone saves only about 0.3% of flip choices while
  roughly doubling search time.
- Preferring a short uncached flip instead of a longer one has a small effect.
  Cache sharing changes the actual cost, so the local estimate is imperfect.
- Replacing its cost estimate by the exact *uncached edge* evaluation cost
  slightly worsens the final certificate: 4,353,960 rather than 4,348,764 steps.
- Exchange can increase retained proof nodes even while reducing flip branches.
  For example, the all-direction reuse policy goes from 44,996 to 46,162 nodes,
  but from 228,153 to 225,966 flips. The independently checked certificate is
  slightly smaller, so this is a real tradeoff rather than a counting mistake.

The recommended witness has **45,658 Kempe derivations**, **223,965 flips**,
**1,560,565 matching cases**, and maximum depth **678**. The baseline had 50,551,
250,928, 1,711,620, and depth 874 respectively. It still reaches all targets;
required concrete seed hypotheses can differ between selected witness DAGs.

## Generation, space and preparation

| Quantity | Baseline | Recommended variant |
|---|---:|---:|
| Generated kernel calls | 6,716,628 | 5,487,240 |
| Search wall seconds | 6.80 | 8.05 |
| Recorded proof generation seconds | 3.34 | 2.76 |
| Exporter total wall seconds, including setup/export | 4.16 | 3.51 |
| Exporter peak RSS MiB | 847.7 | 760.1 |
| Theorem slots | 1,061,526 | 1,031,334 |
| Assumed prefix bytes | 25,846,170 | 25,044,895 |

These are individual runs, not statistical timing claims. The smaller proof
requires somewhat more host search: search plus exporter time is about 11.56
seconds versus 10.96. Each independent check of the recommended certificate
takes about 0.23 seconds. Do not report the smaller certificate as an overall
search-time improvement.

The same recommended run in streaming `--raw` mode produces **5,487,240
steps / 83,242,839 bytes**, with **1.19 seconds** total exporter time and
**197.5 MiB** peak RSS. Both checkers pass. This trades a 24.5% larger certificate
for much less export time and memory; the mathematical witness and cache size
are unchanged. Its report is `build/four-color/cf219-optimization-stream/summary.json`.

The recommended generated-call breakdown is:

| Work | Kernel calls |
|---|---:|
| Derive conditional seed facts | 601,715 |
| Count/properness checks | 639,212 |
| Evaluate flips | 3,489,054 |
| Transport predecessor goodness | 223,965 |
| Combine premises | 223,965 |
| Close Kempe derivations | 273,948 |
| Assemble targets | 35,381 |
| **Total** | **5,487,240** |

The export removes unused/repeated dependencies. These generated categories
are not per-category exported costs. The prefix still admits generic
mathematical interfaces; preparing those assumptions is not proving them.

## Share the generic matching-cover proofs too

There is a preparation tradeoff hidden by counting only runtime flips: the new
witness has **22,809 exact cover schemas**, up from 14,078. Much of that
variation is color direction, palette choice, premise order, or equivalent
matching incidence, rather than a different combinatorial argument.

The new `--cover-shapes` analysis counts reusable matching-cover facts:

1. Forget colors, direction, and premise order. A mask and its complement cover
   exactly the same matchings, since both are unions of whole matching chords.
2. Rotate or reflect all `2*k` active positions together. This preserves the
   space of noncrossing matchings and the cover property.

| Matching-cover preparation | Baseline | Recommended witness |
|---|---:|---:|
| Exact admitted schemas | 14,078 | 22,809 |
| Matching cases across exact schemas | 727,846 | 987,467 |
| Unlabelled/complement-normalized shapes | 8,145 | 7,286 |
| Shapes modulo rotation/reflection | **4,209** | **3,461** |
| Matching cases across those canonical shapes | **278,871** | **228,709** |

Thus the optimized witness has *fewer genuinely different matching-coverage
shapes*, despite having more exact syntactic schemas. This suggests proving
coverage once per canonical shape and transporting it with general symmetry
lemmas, rather than proving every palette-specific sufficient-flip schema
independently.

These are host-checked structural counts, **not another measured reduction in
kernel steps**. The certificate implementation still admits its exact schemas.
Symmetry transport, premise permutation, and the bridge from coverage to the
sufficient-flip rule need proofs and have application costs. Normalizing a cover
does not freely identify its flip results or its predecessor facts.

## Commands and validation

```
make -j2 check-four-color-families check-four-color-flips

# Recommended measured combination; sequential bounded search, both checkers:
python3 prover/four-color/experiment/optimization-survey.py \
  --modes reuse-four --encodings edges --cover-shapes \
  --output build/four-color/cf219-optimized-repeat

# Broad comparison; select a fresh --output directory when repeating:
python3 prover/four-color/experiment/optimization-survey.py \
  --encodings vertices edges
```

`--raw` streams the certificate without final dependency pruning. Each survey
run removes its large dump, certificate, assumption listing and witness after
successful checking. Search has a 1.5 GiB / 125-second cap; export has a 4 GiB /
180-second cap. Runs are sequential, and the whole workspace remains near 2 GB.

Detailed reports:

- `build/four-color/cf219-optimization-final/summary.json`: ablations and
  combined policies with both representations.
- `build/four-color/cf219-optimization-costs/summary.json`: dependency weight
  four and the edge-cost comparison.
- `build/four-color/kempe-optimization/{baseline,reuse-four}-shapes.json`:
  matching-cover shape counts.

Small regressions independently enumerate graph closures, every family member,
matching case and parent palette view. They also check the vertex/edge flip
equation for all anchored proper words of lengths 2 through 5, all directions,
even flip masks (including the closing edge), and all six palette permutations.
Both checkers replay the small vertex/edge certificates with cache capacities
zero, one and 128. Wrong predecessors, counts, covers, palettes and forward
references are rejected in both encodings. Rotation/reflection/complement
coverage is independently checked on the small proof cases.

No claim of a minimum cover, globally minimum DAG, or full-catalog improvement
is made. The recommended settings are the best combination measured here on
cf219. The next useful mathematical preparation is canonical matching-cover
lemmas and the trace encoding interface; another broad family-union experiment
is not justified by the previous measurements.
