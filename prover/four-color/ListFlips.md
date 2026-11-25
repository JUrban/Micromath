# List-based Kempe flip certificate experiment

A subsequent [cover-reselection experiment](FamilyBlocks.md#a-separate-saving-choose-covers-before-individual-predecessors)
reduces the cf219 pruned certificate to 5,175,918 steps / 79,825,656 bytes.
The [subsequent optimization trials](KempeOptimizations.md) reach 4,348,764 steps /
66,868,367 bytes with XOR edge labels and dependency-aware cover selection.
The measurements below retain the original witness for comparison.

This is an **isolated assumption-based cost experiment**, not a proof of cf219
reducibility or the Four Color Theorem in the ordinary Micromath theory. It
implements the user's proposed list representation, assuming prepared list
computation and sufficient-flip lemmas. No standard axiom file is changed.

## What the certificate establishes

The input is the shared cf219 witness graph from the single-publication FIFO
search: 54,038 derived boundaries, 685,826 selected flip choices, and 11,794
targets. Its dependencies require 15,096 direct-extension seed boundaries.

A boundary word is a closed list with four specialized unary constructors
`C0(t), ..., C3(t)` and `false` for the empty list. These constructors are opaque
in the experiment; their intended definitions are `cons(color,t)` in the list
library. Introducing and proving that interface is outside this measurement.

Let `rawGood` denote the eventual semantic goodness predicate, and let `H` be
the conjunction of `rawGood` on all required seeds. Define
`guardedGood(L) = H -> rawGood(L)`. The challenge is the conjunction of
`guardedGood` on all 11,794 targets. Thus **seed goodness is a hypothesis**, not
an admitted collection of true facts. Ordinary Boolean reasoning derives the
seed `guardedGood` facts from the balanced conjunction. Every subsequent
boundary is derived through the recorded kernel proof.

The snapshot contains these admitted, universally stated interfaces:

- List equations for finite-state flip evaluators. A state remembers the color
  direction, remaining selected boundary transitions, preceding color, current
  swap flag, and output palette permutation. Each constructor equation has
  shape `flip_s(Ca(t)) = Cb(flip_s'(t))`; the empty-list equation returns empty.
- List equations for finite-state count predicates. They check length, proper
  cyclic coloring, first color zero, and exactly `2*k` active transitions.
  Thus they check `k` boundary components per complementary pair. They return
  Boolean truth values, avoiding separate numeral arithmetic.
- Sufficient-flip schemas: for an arbitrary list L, its valid count and the
  goodness of the selected flips imply its goodness. In kernel form, with P
  the conjunction of those predicates, `P = and(guardedGood,P)`.

Each cover schema depends on width, direction, selected transition masks and
palette permutations, **not on the concrete source word or its alleged good
status**. Before admission, the experiment enumerates all Catalan matchings
of that arity and rejects a mask family that fails to cover one. This is host
validation of the assumed interface, not a kernel proof of its mathematics.
Palette renaming is fused into the flip transducer, rather than replayed as
another list traversal.

There are 142,843 admitted equations: 48,438 sufficient-flip schemas,
5 equations for each of 17,870 flip states, and 5 for each of 1,011 count
states. Their mathematical proofs remain outstanding. The snapshot also
contains actual Boolean preparation, definitions and derived constancy laws;
it is 40,717,018 bytes with 1,272,399 used theorem slots. Admission/setup takes
about 0.9 seconds; that is **not** the cost of proving these assumed lemmas.

## Kernel step implementation

Given a recursively evaluated tail, two kernel substitutions evaluate a flip
at a list constructor: one through the output constructor, and one through the
recurrence equation. Count predicates use one substitution per constructor.
Transporting a known good predecessor through a completed flip uses one
substitution. Each conjunction node uses one substitution. Closing the
sufficient-flip lemma takes six steps, including the local instance of True's
constancy. No object-language `eq`, SAT solver, or repeated Catalan coverage
reasoning appears in this replay.

The bounded cache stores `(flip-state, source-suffix)` evaluation theorems.
It uses a fixed pool of reusable theorem slots, with direct-mapped replacement.
The result is consumed before another evaluation can replace it; parent
recurrences consume their child before overwriting a colliding cache slot.
The one-entry-cache regression exercises this lifetime rule. Temporary
applications use scratch scopes. The main boundary facts are retained for
later consumers.

## Measured cf219 results

All runs used the same witness graph and byte-identical challenge snapshots.
Every completed certificate passed both the regular kernel checker and the
separate checker compiled from `implementations/check.c` (without changing
anything in `implementations/`).

| Mode | Generated calls | Exported steps | Certificate bytes | Generation seconds | Total seconds | Peak RSS MiB |
|---|---:|---:|---:|---:|---:|---:|
| No cache, raw streaming | 22,295,076 | 22,295,076 | 336,463,846 | 2.82 | 3.78 | 318.5 |
| No cache, pruned export | 22,295,076 | 11,748,706 | 183,925,826 | 9.55 | 11.41 | 1,672.8 |
| 65,536 cache entries, pruned | 15,318,790 | 11,748,706 | 183,925,826 | 8.12 | 10.09 | 1,699.3 |
| 1,048,576 cache entries, pruned | 13,670,254 | 11,748,706 | 183,925,826 | 8.57 | 10.50 | 1,784.1 |

Generation seconds include recording/online exporter bookkeeping, but exclude
initial snapshot preparation and final exporter dependency traversal. Total
seconds are externally measured process wall time. These are individual runs,
not a statistical timing benchmark. The three pruned certificates are
**byte-identical**. The larger cache saves calls but is slightly slower in this
trial; 65,536 remains the default. No generation slowdown is hidden as an
exported-step improvement.

The original 20–25M-step estimate is confirmed by the uncached run. Its exact
breakdown, with cached flip costs alongside:

| Work | No cache | 65,536-entry cache |
|---|---:|---:|
| Derive conditional seed facts | 604,155 | 604,155 |
| Count/properness predicates | 756,532 | 756,532 |
| Flip evaluation | 19,203,128 | 12,226,842 |
| Transport predecessor goodness | 685,826 | 685,826 |
| Combine sufficient-flip premises | 685,826 | 685,826 |
| Close each boundary derivation | 324,228 | 324,228 |
| Assemble all targets | 35,381 | 35,381 |
| **Total** | **22,295,076** | **15,318,790** |

Uncached flip evaluation visits exactly `14 * 685826 = 9,601,564` list cells,
with exactly two kernel calls per cell. The small cache reduces this to
6,113,421 evaluated cells; the large cache to 5,289,153. Count checking is
`14 * 54038 = 756,532` steps. There are 336,015 interned list nodes, shared by
suffix; these are already in the challenge snapshot, rather than recreated
in the certificate. The estimate had allowed up to 967,876 list definitions.

The regular checker took about 0.64 seconds for the pruned certificate; the
standalone checker took roughly 0.64–0.77 seconds. The raw certificate took
about one second to check. Raw generation used 1,464,299 theorem slots; the
small-cache run 1,529,835, including the large assumed prefix. A failed pruned
attempt under a 2 GiB address-space cap is recorded: the exporter's growing
in-memory dependency table exceeded the cap. Successful pruned runs used a
4 GiB cap, one worker. Streaming does not need that dependency table.

## Reproduce and test

```sh
make build/four-color/swap-cost build/four-color/flip-certificate \
     build/four-color/independent-check check-solution
make check-four-color-flips check-four-color-swap-cost
python3 prover/four-color/experiment/flip-survey.py \
  --table build/four-color/cf219-segments-single/cost.tsv \
  --cache-sizes 0 65536 1048576
```

Use a fresh `--output` on repeat runs. The runner starts from a saved closure
table, extracts complete covers and earlier predecessors, measures resources,
checks each certificate with both implementations, compares challenge hashes,
and removes large dumps/proofs after successful checking. It keeps compact
reports and compressed assumption inventories. Limits are 180 seconds per
phase, one worker, 4 GiB address space for generation, and 1 GiB per file;
small checkers/extraction have lower memory limits. It checks workspace/disk
headroom before each run. `--keep-artifacts` is for a specific inspection only.

Current compact full measurements:
`build/four-color/cf219-list-flips-summary.json`. Supporting logs, per-run JSON,
compressed assumption inventory, and the 17 MB source witness remain in
`build/four-color/flip-trial/`. Large generated certificates and dumps were
removed after checking; workspace returned to about 2 GB.

Regressions check exact local operation counts, raw/pruned certificates,
cache collisions, unchanged snapshots, both checker implementations, the
extract/run/check/cleanup pipeline, and rejection of a wrong predecessor,
wrong count/direction, incomplete cover, invalid palette permutation, and a
future predecessor. A wrong computed result fails a kernel substitution; it
is not accepted based on host-side equality or metadata names.
