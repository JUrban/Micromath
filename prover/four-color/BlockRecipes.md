# Derived block recipes and retained Kempe dependencies

This continues [KempeOptimizations.md](KempeOptimizations.md). Every row below
covers **all 11,794 cf219 targets**. Certificates remain conditional on seed
goodness and the isolated admitted single-label/count/cover interfaces from
[ListFlips.md](ListFlips.md). These are not ordinary-theory reducibility proofs.

The new block recipes are **proved during certificate recording**, not admitted.
Their preparation is included in both generated calls and dependency-pruned
export. Kernel, standard axioms and independent checker are unchanged.

The later [integrated cf219 experiment](InputCosts.md#closing-block-recipes-and-rup-transport-2026-11-20)
measures the full seed/Kempe/SAT pipeline. Five-label blocks improved the original
result; the subsequent [reuse-based layout](InputCosts.md#block-observations-and-reuse-based-layouts-2026-11-20)
is smaller still.
Its recipe preparation is included; six-label blocks were worse. The historical
standalone four-label measurements below remain unchanged.

## Process several labels per application

Define a constructor for a short fixed prefix of the edge-label list. For
example, `P123(t)` abbreviates `cons1(cons2(cons3(t)))`. Define concrete lists
using those constructors directly, so applying a recipe needs no per-list
fold/unfold conversions. Group from the right, leaving a shorter first block
when necessary.

For a transducer state `f` and prefix constructor `Pin`, derive two equations:

```
Q = f(Pin, Pin)
Q = Pout(end, end)
```

Here `end` is the remaining transducer state and `Pout` the transformed prefix.
Given the input/output list definitions and the suffix evaluation, two kernel
substitutions evaluate the whole block. The recipe itself is derived by composing
the existing one-label equations. Each internal recipe stage normally costs
three substitutions and a shared definition. Count/properness recipes compose
with one substitution per additional label, then apply once per block.

An identity suffix can be cheaper, but only when the intermediate node `Q`
actually is the output constructor. Merely knowing that `end` is identity
does not justify treating those nodes as identical. The full cf219 trial exposed
this distinction; the shortcut now checks exact node identity, and otherwise
uses the ordinary two-substitution path.

Recipes are shared by transducer state and prefix constructor. Temporary
applications use scratch slots. Separate bounded, direct-mapped caches retain
flip and count evaluations; collisions are tested with one-slot caches.

### Same-witness comparison

These rows use the previous recommended witness, edge labels, identity-tail
sharing and a 65,536-entry flip cache. The counter cache is disabled here.

| Labels per block | Generated calls | Exported steps | Bytes | Flip recipe preparation | Count recipe preparation |
|---|---:|---:|---:|---:|---:|
| 1 | 5,487,240 | 4,348,764 | 66,868,367 | 0 | 0 |
| 2 | 3,516,342 | 2,918,447 | 44,077,214 | 34,672 | 1,359 |
| 3 | 3,058,682 | 2,617,500 | 39,279,385 | 83,991 | 3,070 |
| 4 | 2,901,405 | 2,518,539 | 37,632,457 | 167,504 | 6,065 |

Preparation columns are subsets of generated calls, not additional costs.
Four labels wins among the sizes tested, despite more recipe preparation.

A 65,536-entry count cache reduces generated calls to 5,150,642 / 3,355,807 /
2,957,226 / 2,830,552 respectively. For every block size, the exported certificate
is **byte-identical** with and without that cache. Its benefit is avoiding work
which pruning would remove: measured exporter times change from 3.58 / 2.52 /
2.32 / 2.29 seconds to 3.52 / 2.46 / 2.25 / 2.24 seconds. These are individual
runs, not statistically established speedups.

Report: `build/four-color/cf219-block-evaluation-fixed/summary.json`.

## Optimize the retained dependency graph

The earlier selection preferred already-used parents, including references from
derivations later discarded. The new bounded improvement pass starts from target
roots and counts actual live references. Removing a cover removes ancestors
whose last reference disappears; adding another cover brings in its required
ancestors. Accept a replacement only if the total retained cost model decreases.

Candidates may refer only to earlier constructed states, preserving acyclicity.
The pass visits live states in reverse order, with at most three passes. Marginal
ancestor searches stop after 128 absent nodes and conservatively penalize such
candidates; this limits search, not proof validation. Every selected cover is
audited and then replayed through the unchanged witness interface.

Two cost models were tested:

- Local uncached work, but accounting for the exact retained dependency graph.
- Shared suffix evaluations and block recipes: charge an evaluation/recipe only
  while at least one live derivation needs it. Recipe preparation is charged too.

The second model estimates ideal sharing for four-label edge recipes. It does
not simulate bounded-cache eviction, definition interning, or final exporter
pruning; it is a selection heuristic, not a claim of exact kernel cost. Actual
checked certificates decide whether it helps.

All following rows use four-label blocks and both 65,536-entry caches:

| Witness selection | Generated calls | Exported steps | Bytes | Search seconds |
|---|---:|---:|---:|---:|
| Previous selection | 2,830,552 | 2,518,539 | 37,632,457 | about 8 |
| One retained-DAG pass, local cost | 2,735,326 | 2,435,067 | 36,348,837 | 14.08 |
| One retained-DAG pass, shared evaluation cost | 2,697,988 | 2,402,233 | 35,857,530 | 18.63 |
| Three shared-cost passes | **2,682,625** | **2,388,880** | **35,654,163** | 39.05 |

The best witness has 43,400 Kempe derivations and 211,494 flips, versus 45,658
and 223,965 before. The extra two passes save only 13,353 exported steps; one
shared-cost pass is a reasonable faster choice.

Compared with the old single-label baseline, the best result saves **45.07% of
exported steps, 46.68% of bytes, and 51.11% of generated calls**.

### Best-result accounting

| Generated work | Calls |
|---|---:|
| Conditional seed facts | 601,475 |
| Count/properness, including 6,044 recipe-preparation calls | 112,478 |
| Flip evaluation, including 140,475 recipe-preparation calls | 1,249,903 |
| Transport predecessor goodness | 211,494 |
| Combine premises | 211,494 |
| Close Kempe derivations | 260,400 |
| Assemble targets | 35,381 |
| **Total** | **2,682,625** |

The exporter takes 2.16 seconds total, including 1.63 seconds of recorded proof
generation, with 461.6 MiB peak RSS and 917,576 theorem slots. Both checkers take
about 0.13 seconds each. The old exporter used about 761 MiB and 1,031,334 slots.
Search is separate, and is slower despite the smaller certificate.

Streaming the same best witness with `--raw` produces **2,682,625 steps /
39,662,226 bytes**, takes 0.84 seconds, and peaks at 151.2 MiB RSS. Both checkers
pass. This is only 11.24% more bytes than pruned export and avoids its large
in-memory dependency analysis.

Reports are under `build/four-color/`: `cf219-dag-evaluation`,
`cf219-shared-dag-evaluation`, `cf219-shared-dag-three-evaluation`, and
`cf219-shared-dag-three-stream`, each with `summary.json`.

## Canonical covers: measured opportunity, not yet a kernel saving

The new best witness has 20,956 exact cover schemas with 909,598 matching cases
across those schemas. Removing palette/order/complement variation gives 6,311
shapes; also quotienting rotation/reflection gives **2,880 shapes / 191,439
matching cases**. The corresponding previous numbers were 3,461 / 228,709.

These symmetries apply to the **coverage relation on matching endpoints**, not
automatically to boundary words or a fixed graph. They do not identify the
actual flip-result predicates. A kernel implementation needs a separate coverage
statement, its symmetry transport, and a general rule consuming that coverage
along with the appropriately transported good-flip premises. The current exact
sufficient-flip interface hides that separation. Merely substituting a canonical
schema would skip a mathematical obligation.

This investigation therefore retains host-checked canonicalization/counting,
but does not claim a proved canonical-cover transport or any additional kernel
savings from it. It remains a preparation task when proving the admitted generic
interfaces. No further assumption was added to make these counts look like a
checked certificate improvement.

## Reproduction and checks

```
make -j2 check-four-color-flips check-four-color-families

# Complete search/export/check with managed deletion of large artifacts:
python3 prover/four-color/experiment/optimization-survey.py \
  --modes shared-dag --encodings edges --block-size 4 --count-cache 65536 \
  --cover-shapes --output build/four-color/NEW-RUN

# Use --modes shared-dag-three for the smallest measured certificate.
# Add --raw for the low-memory exporter.

# Compare evaluator choices on exactly the same retained witness:
python3 prover/four-color/experiment/evaluation-survey.py INPUT.witness \
  --blocks 1 2 3 4 --count-caches 0 65536 \
  --output build/four-color/NEW-EVALUATION-RUN
```

The search runner uses the original cf219 witness and closure table described
in [KempeOptimizations.md](KempeOptimizations.md). Choose fresh output directories.
The runners retain small reports and delete successful dump/proof artifacts.

Regression coverage includes independent small-graph closures, audits of every
member and matching, retained-cost bookkeeping, block sizes 2–4, count/flip cache
capacities 0/1/128, identity-ending recipes, both checkers, and rejection of corrupt
counts, targets, palettes, covers and future dependencies. The full cf219 run
also tests many more recipe states than the small fixtures. The useful diagnostic
addition was printing the exact four theorem bodies when block composition
fails; it exposed the mistaken intermediate-node identification directly.
