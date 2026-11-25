# Sharing generated interfaces across graphs

The experimental exporter now supports a single kernel session and certificate
for a batch of diagrams. It shares proved interfaces, not additional admissions.
The initial snapshot contains exactly the same **405 fixed global mathematical
schemas**; their mathematical proofs are still pending. The final theorem is
the conjunction of all the input diagram challenges, checked by both checkers.

## Shared and local work

The count/flip definition factories and proof providers, Catalan cover provider,
and ordinary named library are shared for the session. The extension and
sufficient-flips interpreters use a common vocabulary. Closed interpreter
reductions and count interpretations are retained by their actual kernel terms.

Most importantly, a sufficient-flips template now leaves the model as **Y** and
the boundary trace as **X**. Its reusable key is direction, boundary length,
active-pair count, and the moves (including palettes). Only at application does
the compiler substitute the concrete model `(graph, seedWitnessTree)` and
compile its goodness operation into the graph's folded predicate. Thus graphs
of the same size can reuse rules even though their goodness predicates differ.
Different sizes also share count states, program suffixes, covers, and library
preparation where their keys coincide.

Graph descriptors, interior witness checks, goodness compilation, actual
boundary facts, SAT atoms/filters and LRAT replay remain graph-specific.
Private mutable replay caches and boundary fact slots are released after each
diagram. Shared theorem handles are retained explicitly. Cache hits return
kernel proofs; names or host-side comparisons never substitute for evidence.

The implementation prepares all graph definitions before recording, protects
that bounded prefix against collection while later compilers still need it,
then records all derivations and the final conjunction. This is **in-process
batch reuse**, not serialization of a reusable compiler state. Do not run the
entire catalog as one unbounded batch: pending definitions and shared caches
use memory. Cross-process persistence and catalog-wide cache sizing remain open.

Relevant sources: [batch driver](experiment/diagram-batch.py),
[session cache](experiment/shared-interfaces.h),
[sufficient-flips compiler](experiment/sufficient-flips.cpp), and
[exporter](experiment/flip-certificate.cpp). Diagram state is isolated through
`DiagramContext`; shared caches contain only model-independent results.

## Matched comparison, 2026-11-21

The batch contains **six distinct configurations** with repeated boundary sizes:
`cf003, cf004` (8), `cf006, cf007` (9), `cf009, cf010` (10).
For each graph, separate and shared runs use the same trimmed witness, diagram
bundle and LRAT proof, with adaptive blocks and 65,536-entry replay caches.
Both checkers accept every separate certificate and the combined certificate.

| Cost | Separate runs, summed | Shared batch | Saving |
|---|---:|---:|---:|
| Generated kernel calls | 4,121,694 | 2,219,308 | 46.2% |
| Exported steps | 2,487,609 | 1,229,425 | 50.6% |
| Certificate bytes | 33,227,753 | 17,238,161 | 48.1% |
| Exporter wall time | 1.92 s | 1.09 s | 43% |

Times are single trials, including exporter setup and export, excluding witness
search, SAT solving and independent checking. Peak RSS is 250,492 KiB for the
combined run, versus 128,168 KiB for the largest separate run. The combined
theorem-slot extent is 495,564. The driver removes dumps, certificates and large
temporary inputs after checking; it retains reports and small logs.

There are **499 sufficient-rule requests: 371 distinct templates built and
128 reused** across graphs, plus 204 count-interpretation cache hits and 223
closed-interpreter reduction hits. Count-library preparation accounts for
1,497,768 saved generated calls. Subtracting that phase from both sides still
leaves **404,618 saved calls** (17.4% of the remaining separate work).
This is generated-call attribution; exported dependencies do not have a
corresponding additive per-phase partition.

| Graph | Boundary | Separate generated | Incremental batch generated |
|---|---:|---:|---:|
| cf003 | 8 | 566,734 | 568,742 |
| cf004 | 8 | 405,846 | 52,569 |
| cf006 | 9 | 735,635 | 377,269 |
| cf007 | 9 | 564,009 | 174,454 |
| cf009 | 10 | 893,279 | 509,505 |
| cf010 | 10 | 956,191 | 536,758 |

The first graph pays shared setup and the generic-model template overhead.
The batch total additionally includes its conjunction assembly. Per-graph
exported counts are deliberately `null`: only the combined export has a
meaningful dependency-pruned count. `shared rule model specialization` includes
one-time graph goodness compilation; do not interpret all of it as repeated
per-rule transport.

The reverse-order pair `cf004, cf003` also passes both checkers. Duplicate-wheel
regression tests check reuse and malformed-manifest rejection without needing
the external catalog. Existing extension and cover suites pass, including
corrupt-witness and incomplete-cover rejection and legacy comparison modes.
The standalone cf219 regression remains **6,847,122 steps / 99,775,586 bytes**;
both its snapshot and certificate SHA-256 hashes match the previous run.

Reports:

- `build/four-color/shared-small-checked/summary.json`
- `build/four-color/shared-reverse-checked/summary.json`
- `build/four-color/shared-regression-cf219/summary.json`

## Running it

With the existing reference catalog at `build/four-color/reference/configurations.v`:

```sh
make -j2 build/four-color/flip-certificate build/four-color/bulk \
  build/four-color/swap-cost build/four-color/family-blocks \
  build/four-color/independent-check check-solution sat/cadical/build/cadical
python3 prover/four-color/experiment/diagram-batch.py \
  --output build/four-color/NEW-SHARED-RUN
make check-four-color-sharing
```

`--configurations cf004 cf003` chooses another batch. Outputs must be fresh.
The default exporter address-space cap is 2,304 MiB; inputs are processed
sequentially. `--wheel` needs no catalog and checks two tiny repeated fixtures.
The low-level entry point is `flip-certificate --batch MANIFEST PREFIX`, with
one whitespace-separated `witness bundle lrat` triple per line. It writes one
`.umd` and `.ump` plus per-graph and aggregate reports.

The earlier catalog forecast in [ReuseAndSize.md](ReuseAndSize.md) does **not**
credit this new sharing. Do not apply the small-batch 48% saving to all 633
configurations: background preparation dominates small cases, and union sizes
for the large graphs' reusable keys remain unmeasured.
