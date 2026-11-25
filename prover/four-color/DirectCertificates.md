# Direct computational certificates

The structural/quiz interpreter established coverage but was the wrong basis
for a final cost estimate. The design target is a short sequence of explicit
applications of suitable global lemmas. It is not an execution trace of arbitrary
definition unfolding. This work changes proof generation, not the required
structural or encoding conclusions, ordinary axioms, or kernel.

## Kernel-native proof recipes

A computation result is stored as the actual kernel theorem

```
value = operation(a,b)
```

rather than creating an application symbol, proving an equation about that
symbol, evaluating another expression and propagating the result back.
For a prepared composition theorem `F = G(U,V)` and known facts

```
u = U(a,b)     v = V(a,b)     r = G(u,v)
```

one `rule_substitute2` proves `r = F(a,b)`. A prepared reduction theorem is
applied in the opposite direction with one `rule_substitute1`. Projection,
constructor, constant and arithmetic facts have explicit costs too; this is
not a claim that the entire row costs one step.

`experiment/direct-ground.{h,cpp}` compiles a fixed recipe graph before reading
any input. At replay time it executes those prepared recipes. There is no
fallback to `StructureProof::evaluate`, no dynamic template instantiation, and
no construction/congruence chain for intermediate expression nodes. Missing
recipes fail. Runtime constructor data still gets ordinary kernel definitions
and constancy proofs, which are counted.

Short-circuiting is prepared too. For each fixed Boolean/ite expression, a
small gate takes its tested value and a pair of arguments. Two selector theorems
and the composition theorem are derived once using existing kernel/Boolean
proofs. Replay evaluates the condition and only the selected branch. Boolean
meet/join gates use their own laws: they are NOT identified with ite on an
arbitrary unrounded Boolean object.

Argument independence is proved once for fixed expressions depending only on
X or only on Y. A data-field result can consequently be reused across row
indices through one explicit substitution, instead of traversing its projection
chain again. Dependency analysis only chooses a proof: actual kernel theorems
justify every reuse. Axis laws for constants are cached separately by axis.

All selector, composition and independence preparation is inside the exported
proof and measured. **No new admissions** are added: 56 fixed schemas for
structure alone, 86 with encoding, exactly as in the old experiment.

This first implementation stage removes evaluator overhead. Fixed recipes
still execute many small instructions; it initially retained the old all-pairs
adjacency/counting loops. The sparse stage below removes the all-pairs adjacency
search. Neither stage is claimed to be the final optimized structural algorithm.

## Matched measurements

Fresh runs, same binary/input/balanced tables, standard optimized exporter.
All certificates pass both checkers. MB is decimal and uncompressed.

| cf219 | Generated calls | Exported steps | Bytes | Generation/export s |
|---|---:|---:|---:|---:|
| Old structure evaluator | 1,729,506 | 1,287,166 | 14,912,569 | 0.686 |
| Direct structure recipes | 470,504 | 393,115 | 4,189,475 | 0.481 |
| Old structure + encoding | 1,986,620 | 1,474,678 | 17,377,658 | 0.809 |
| Direct structure + encoding | 552,698 | 456,711 | 4,986,620 | 0.453 |

Direct structure saves 69.5% of exported steps and 71.9% of bytes. Direct
structure + encoding saves 69.0% of steps and 71.3% of bytes. Single-run timings
vary, but generated calls also decrease substantially (about 72%). No estimate
for the full 633-case catalog is inferred from this one graph.

Direct structure uses 366,905 theorem slots versus 405,785 in the matched
baseline. Export-process peak RSS is about 115 MiB versus 212 MiB. Direct
structure + encoding uses 424,476 slots versus 454,399. The runner's child
peak-RSS field is cumulative across subprocesses: do not interpret its later
checker entries as independent checker memory measurements.

The structure-only run includes 5,461 calls preparing 481 fixed recipe nodes;
with encoding it includes 7,956 calls preparing 767 nodes. Structure replay
records 55,060 reduction applications, 227,435 composition/transport steps,
17,255 short-circuit selections and 99,294 invariant uses. Selections/invariant
uses overlap the composition count; these are not additive phase costs.
There are zero runtime template unfolds. cf001 direct structure also passes:
129,907 generated / 104,908 exported / 1,065,253 bytes.

Reports: `build/four-color/direct-structure-{baseline,cf219,cf001}-v1` and
`direct-encoding-{baseline,cf219}-v1`. The `.direct.json` files expose preparation,
recipe/transport counts and cache sizes. Large dumps/certificates are removed.

```
make -j2 check-four-color-direct-structure
python3 prover/four-color/experiment/structure-replay.py cf219 --direct \
  --with-encoding --output build/four-color/NEW-DIRECT-ENCODING
```

Omit `--direct` to reproduce the legacy standalone baseline. The standalone
structure/encoding exporter remains opt-in. Quiz and local-bound consumers now
use the native backend by default: see [NativeConsumers.md](NativeConsumers.md).
The full 633-quiz catalog now measures 1.97 GB versus the old 9.30 GB.
Hubcap/presentation assembly is also integrated; integrated coloring replay
remains a separate integration obligation.

Regression coverage: six shapes, both checkers, unchanged input-independent
schema inventories, 15 structural witness corruptions and a corrupted proof;
six encoding cases, alternate list trees, reversed contract orientation and
14 corrupted encodings. Both old and direct paths pass.

## Sparse graph correspondence (implemented, opt-in)

The legacy checker tests every ordered vertex pair, scanning its face orbit
and neighbor list. `--sparse` replaces this with witnesses for BOTH inclusions:

1. For each neighbor-list entry `(u,v)`, supply a dart whose face label is u
   and whose edge mate's face label is v. Check the dart bound and both lookups.
2. For every dart d, supply a neighbor-list position witnessing the edge from
   its face label to its mate's face label. Check that position and the lookup.

The input is `W=(D,(neighborDarts,dartPositions))`. `D` is the original data;
neighborDarts parallels its neighbor lists, and dartPositions has one entry per
dart. Exact table/row lengths are checked. Bounds matter even for zero: an
out-of-range lookup returning zero must not manufacture an edge to vertex zero.
The text input header is `MM4CT-STRUCTURE-SPARSE-1`, followed by the original 18
fields and the two witness tables. `structure-input.py --sparse` proposes these
witnesses; replay does not trust its audit or host dictionaries.

All permutation, orbit, connectivity, radius, Euler, ring, contract, label,
representative and neighbor-bound checks remain. Only the final all-pairs
adjacency clause is removed from the base checker. The mathematical interface is

```
true = (structureSparseCheck W -> structureCheck (p0 W))
```

This is ONE new fixed experimental soundness admission, declared before input.
It is not yet a proved mathematical theorem. Four sparse fold families also use
fixed recurrence schemas; the three obsolete all-pairs fold families are omitted.
The inventory is consequently 59 schemas for structure, 89 with encoding
(previously 56/86). No per-input admissions are introduced.

Why the interface is valid: the retained orbit checks identify each face with
its unique representative/label. Darts labeled u are exactly those on u's face.
The forward witness therefore proves every listed neighbor appears in the old
adjacency count; the reverse witness proves every counted adjacency is listed.
Both inclusions imply the old Boolean membership equivalence, including absence
of extra or omitted edges. The existing structure and encoding soundness
interfaces then apply unchanged. Duplicate neighbors are harmless to this
set-valued structural conclusion; the stronger encoding checks still reject
such duplicates where their list counts require it.

The new loops enumerate vertices, neighbor entries and darts. There is no loop
over all possible vertex pairs, and no orbit search to discover an edge. Table
lookup proofs are still necessary and counted. Missing old search recurrence
rules make an accidental use fail instead of silently restoring that work.

### Matched sparse measurements

Both modes use the same current binary and encoding consumer. All 14 runs
passed both checkers. Certificates are uncompressed; MB is decimal.

| Graph | Direct steps | Sparse steps | Direct bytes | Sparse bytes |
|---|---:|---:|---:|---:|
| cf001 | 120,210 | 108,478 | 1,219,463 | 1,098,134 |
| cf002 | 139,180 | 123,898 | 1,412,186 | 1,254,412 |
| cf004 | 170,829 | 151,585 | 1,732,647 | 1,534,202 |
| cf006 | 268,552 | 228,006 | 2,731,174 | 2,313,547 |
| cf110 | 492,024 | 397,320 | 5,604,857 | 4,515,023 |
| cf219 | 456,711 | 372,052 | 4,986,620 | 4,051,436 |
| cf328 | 262,400 | 222,450 | 2,667,903 | 2,256,499 |

Batch totals: **1,909,906 -> 1,603,789 steps**, **20,354,850 -> 17,023,253 bytes**;
generated calls **2,326,187 -> 1,964,866**. Reported generation/export time in
these individual trials totals 1.81 -> 1.49 seconds. No full-catalog extrapolation.
For cf219, slots decrease 424,476 -> 348,758; export RSS 129,544 -> 113,984 KiB.
Its generated preparation is 9,645 calls (including Boolean setup); structural
evaluation/transport 348,955, constants 3,028, encoding/assembly 90,454, outside
these phases 31. These partition 452,113 generated calls. Some small calculations
previously shared from the all-pairs scan now occur during encoding, so its phase
grows from 79,699; the combined total is the relevant comparison.

Reports: `build/four-color/sparse-comparison-v3/comparison.json` and per-case
summaries. Large certificates/dumps are removed after checks.

```
make -j2 check-four-color-sparse-structure
python3 prover/four-color/experiment/structure-replay.py cf219 --sparse \
  --with-encoding --output build/four-color/NEW-SPARSE-ENCODING
```

Regression coverage adds short/misaligned tables, bad dart endpoints, bad/out-of-
range reverse positions, an omitted edge with repaired forward table, and a
fabricated zero endpoint. All **24 structural + 14 encoding mutations** reject;
positive duplicate-neighbor structural checks, alternative list trees, reversed
contract orientation and corrupt-proof checks also run. Legacy/direct regressions
still pass. The sparse mode implies `--direct`; other callers remain unchanged.

## Indexed orbits and remaining work

[OrbitCertificates.md](OrbitCertificates.md) records the next implemented stage:
inverse-position/transition witnesses remove cyclic distinctness and own-dart
membership searches. Seven matched examples save another 3.25% of steps. It also
shows why proof ordering reduced the exported maximum theorem slot from 34,707 to
20,756 without changing the number of steps. This backend is `--indexed-orbits`.

[NativeConsumers.md](NativeConsumers.md) records the completed quiz/local-bound
integration, retaining source facts across uses without evaluating the old
structural checker. Native hubcap/presentation assembly and selective cache
trimming are now integrated too, preserving quantified component conclusions as
actual native facts. Local-bound interval classification remains a possible
future optimization. Full presentation/fan-refinement coverage remains pending. The old 9.30 GB catalog is an evaluator
baseline, not an intrinsic cost or a measurement of these improved pipelines.
