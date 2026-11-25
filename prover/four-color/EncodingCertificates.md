# Structural-to-coloring encoding certificates

The structural experiment can now certify the **actual `ExtensionCode` object**
used by the coloring exporter. This closes the numbered-vertex encoding gap;
The subsequent [assembly](StructuralAssembly.md) now combines it with coloring
in one recording. Global mathematical schemas and unavoidability remain open.

## Consumer contract

Let D be the structural witness, G = `structureGraph(D)`, and N a list assigning
an encoded name to each numbered vertex. An encoded name is `(tag, paths)`:
`tag` distinguishes interior from boundary vertices, and `paths` is the pair of
Boolean projection paths used to read the vertex's two color bits.

The certificate proves `structureConclusion(D) && encodingConclusion(P)`, where
P contains D, N, a numbered layout, the actual code, and encoded contract edges.
`encodingConclusion(P)` asserts:

- `toList(N)` is an injective function with domain exactly G's vertex set;
- `diagramCodeGraph(code) = graphRelabel(G, toList(N))`;
- `diagramCodeRing(code)` equals the ordered structural ring mapped through N;
- the encoded unordered contracted-edge set equals the structural contracted-edge
  set relabelled by N.

The new general definition `graphRelabel(G,f)` maps G's vertex set through f,
and maps each of its unordered edge sets through f. It requires no universes.
Injectivity and the correct domain are explicit in the adapter's conclusion.
These equations give subsequent graph/occurrence lemmas the correspondence they
need; sharing a host graph name is not used as proof evidence.

## Data and checking algorithm

[`encoding.h`](../../definitions/four-color/encoding.h) specifies the record:

```
(structuralData, (names, (numberedLayout, (actualCode, encodedContracts))))
```

Both layouts have the existing coloring-code shape:

```
(interiorEdges, (boundaryGroups, interiorVertices))
```

A boundary group contains its vertex and its interior neighbors; the boundary
cycle is implicit in group order. The numbered layout uses natural vertex IDs.
The actual code uses pairs of projection paths. The normal producer calls
[`ExtensionCode`](../../definitions/four-color/extension-code.cpp) directly,
rather than duplicating its constructor. An optional external encoding file
bypasses that producer for adversarial tests.

The defined `encodingCheck` checks:

1. Names are injective; interior IDs and boundary-group IDs partition the
   numbered vertices, with all entries in bounds.
2. Every encoded entry matches its numbered entry through N, including all
   interior vertices, internal edges, boundary names, cross edges and contracts.
3. Boundary order is exactly the structural order, with at least three vertices.
4. Every layout edge belongs to the original graph. Internal unordered edges,
   cross neighbors, and original adjacency rows contain no duplicates.
5. The sum of original degrees is twice the number of layout edges, counting
   internal edges, cross edges, and the implicit boundary cycle.

The last two checks establish completeness efficiently: inclusion, no duplicates
and equal cardinalities imply equality. The vertex partition separates the three
edge categories. This avoids scanning the complete encoded edge list separately
for every possible pair of vertices. The structural check remains an explicit
hypothesis of the adapter soundness schema; in particular it supplies simplicity
and the exact original graph correspondence.

All entries are ordinary finite lists and pairs. The existing balanced-list
lookup machinery is reused. Equality of lists is checked by length and indexed
entries, so an equivalent concat-tree layout is accepted. Temporary evaluation
results are shared within the configuration, with scratch intermediates released.
The theorem-slot cache is released at process exit, not accumulated over a catalog.

## Trust status

Definitions in `definitions/four-color/encoding.c` introduce **no assumptions**.
The isolated exporter enables 30 additional fixed global schemas:

- 24 recurrence equations for the 12 adapter scans;
- pair equality, three list-normalization laws, and list extensional equality;
- one `structureCheck(D) && encodingCheck(P) => encodingConclusion(P)` theorem,
  with D selected from P.

Together with the structural experiment this is **86 fixed schemas**, all
introduced before reading the input. No concrete graph, name, edge or contract
fact is admitted. These generic laws remain mathematical debt. The coloring
experiment's separate 405-schema inventory is unchanged; the two pipelines
have not yet been combined into a single admission inventory.

## Measurements and verification

Same optimized compiler, balanced tables, finitary axioms; all numbers include
preparation and export dependency pruning:

| Input | Generated calls | Exported steps | Certificate bytes |
|---|---:|---:|---:|
| cf001, structure only | 509,678 | 337,023 | 3,516,227 |
| cf001, structure + encoding | 571,506 | 378,243 | 3,951,578 |
| cf004, structure only | 722,986 | 484,327 | 5,070,409 |
| cf004, structure + encoding | 809,464 | 544,040 | 5,699,886 |
| cf219, structure only | 1,913,139 | 1,287,166 | 14,912,775 |
| cf219, structure + encoding | 2,186,896 | 1,474,678 | 17,381,358 |

Cf219's adapter phase takes 273,760 generated calls. The net exported increase
is 187,512 steps / 2,468,583 bytes; this is a whole-certificate difference, not
an independently additive exported cost for each lemma. Its structural evaluation
uses four fewer calls with the extra recipes available. Generation/export took
about 0.82 seconds, with 434,548 used theorem slots and about 230 MiB child RSS.
Measurements are not a full-catalog forecast.

Reports: `build/four-color/encoding-{cf001,cf004,cf219}/summary.json`, with a
same-binary structural baseline in `encoding-baseline-cf219/summary.json`.
Reports retain hashes, both checker results, phase counts and timings; large
proof/dump files are deleted after checking.

```
make -j2 check-four-color-structural-certificates
python3 prover/four-color/experiment/structure-replay.py cf219 \
  --with-encoding --output build/four-color/NEW-ENCODING-RUN
```

Offline tests use cf001, cf002, cf004, cf006, cf110 and cf328. Every encoding proof
passes both checkers, with byte-identical fixed admission inventories across
inputs. Fourteen changed witnesses are rejected without producer validation,
including omissions in both layouts, compensated omissions/duplicates, duplicate
original neighbors, wrong boundary correspondence and wrong contracts. Rebuilt
list trees and reversed unordered contract pairs pass. The existing structural
mutations, corrupt-proof checks and graph-definition tests also pass. All 57
ordinary finitary statements pass fresh/reuse tests and both checkers, without
admissions. Logs: `encoding-verification.log` and `encoding-finitary.log` in
`build/four-color/`.

The useful workflow tools were the strict constructor-only external input,
mutation tests that bypass the producer, and the existing phase/operation cost
reports. No additional expression tooling was needed. The separate-session integration gap recorded at this milestone has since been
closed by [StructuralAssembly.md](StructuralAssembly.md).
