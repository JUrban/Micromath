# M4.11: structural witnesses and the patch interface

Status: complete and independently checked (2026-11-27). M4.10 proves validity,
Euler planarity and rooted connectedness. M4.11 now proves
`mapEmbeddable(M,ring)` and `mapValidContract((M,ring),contract)` from the same
original checks, with no extra assumptions about an ambient minimal map.

## Consumer argument

1. Identify the image of each checked cycle with its permutation orbit. Dense
   cycles give a closed image containing their head; indexed positions give
   the same image and a bijection with its index ordinal. Use these semantic
   set/cardinality facts for every later field, not dense-check reconstruction.
2. Edge involution/no fixed points, one component, and exclusion of the mate
   from a face give plainness, connectedness and bridgelessness. For indexed
   data, invariant unequal face heads already prove the exclusion directly.
3. Ring rows give a bounded node cycle. Intersection count one makes its face
   orbit map injective. Off-ring node cycles have length three; ring face
   cycles have lengths between three and six. Identify cycle length with
   orbit cardinality once, using injectivity of the cycle enumeration.
4. Intersection zero means absence from the face band of the ring. The center
   and two adjacency witnesses in each radius row establish radius two in the
   ring kernel. Quantify over the actual kernel, preserving all bounds.
5. Contract rows and endpoint length identify the endpoint list with the
   concatenated pairs prescribed by `mapContractDarts`. Endpoint rows give
   off-ring membership and node-orbit sparsity. Count intersections using the
   same injective-cycle interface, retaining multiplicities of darts.
6. The checked bounds give contract size 1–4. At size four, the triad witness
   belongs to the ring kernel, its incidence count exceeds two, and its
   nonadjacency witness is an endpoint. This is exactly `mapContractTriadExists`.
7. Assemble the original dense/indexed implications to the two named semantic
   predicates. Keep the full structure-soundness admission until all its
   additional labeled graph/ring/contract equations are also proved.

## Proof boundary

All lemmas are ordinary finitary proofs. Native per-graph row/count proofs and
all admitted experimental interfaces remain unchanged until their exact
conclusions have been proved. Neither a partial geometry result nor an
assembly theorem with unproved premises completes M4.11.

## Checked geometry interface

The following are ordinary proofs, with no change to experimental assumptions
or to the generated per-graph certificates:

- `structure-cycle-orbit-image`, `structure-cycle-bijection`: dense cycle image,
  injectivity, and orbit cardinality.
- `indexed-orbit-head-position`, `indexed-cycle-invariant`,
  `indexed-cycle-enumeration`, `indexed-cycle-bijection`: indexed coordinates
  give the same semantic interface without rebuilding dense checks.
- `{structure,indexed-structure}-{node,face}-table-cycles`: under the complete
  structural check, each dart's cycle bijectively enumerates its orbit.
- `structure-occurrence-membership`: nonzero occurrence count is membership in
  the normalized list image.
- `structure-intersection-cardinality`: the intersection counter is the
  cardinality of indices in the first list whose values occur in the second.
  Multiplicities of the first list are intentionally retained.
- `structure-intersection-disjoint`: zero intersection count is disjointness
  of the two normalized list images, with no injectivity hypothesis.
- `{structure,indexed-structure}-map-plain-connected`, `-map-bridgeless`,
  `-map-simple-ring`, `-map-arities`, and `-map-patch-geometry` supply their
  named semantic conclusions. `-map-arities` includes quasicubic node degrees.

The simple-ring injection proof uses the count-one fiber directly: equality of
face values puts both indices in the same fiber, so they are equal. The general
`cardinal_one_members` and `cardinal_zero_empty` recipes live in the cardinal
library. They require neither graph assumptions nor finiteness hypotheses.

`build/proof-dev/m411-final-geometry/report.json` checks geometry and disjointness in
continuation, fresh finitary construction, and reuse, with both checkers.
`build/proof-dev/m411-verify/report.json` separately checks arities, bridgelessness,
plainness/connectedness and intersection cardinality in all three modes.
Fresh geometry costs (including the entire prerequisite library):

| Encoding | Generated calls | Exported steps | Bytes | Generation CPU seconds |
|---|---:|---:|---:|---:|
| Dense | 1,196,797 | 733,539 | 7,363,036 | 0.599 |
| Indexed | 1,212,115 | 720,489 | 7,232,068 | 0.608 |

The final assembly itself uses 1,214/1,225 calls respectively. These are global
mathematical library costs, not costs incurred for each of the 633 diagrams.

## Completed consumer interface

- `map-face-band-complement`: absence from a face band is disjointness of the
  dart's face orbit and the generating list image. The proof uses finite
  permutation orbit symmetry in both directions.
- `{structure,indexed-structure}-map-radius`: the supplied center and adjacency
  witnesses prove radius two in the ring kernel, including the exact nested
  region bounds in the definition.
- `{structure,indexed-structure}-map-embeddable`: combines geometry, ring
  arities and radius. This does not assert an embedding into an ambient map.
- `{structure,indexed-structure}-map-endpoints`: contract rows identify
  `mapContractDarts(map,contract)` with `toList(structureEnds)`.
  One bounded induction compares prefixes by appending the even and odd entries.
  The cached general `list_graph_snoc` law extends a natural-domain function
  graph by its last value; final list extensionality closes the equality.
- `{structure,indexed-structure}-endpoint-sparse`: count-one node-orbit fibers
  prove injectivity. The same implementation handles simple rings, with face
  orbits instead of node orbits. No concrete-list scan is performed here.
- `structure-incidence-cardinality`: the native incidence counter counts
  selected face-cycle indices. `injective-filter-cardinality` transfers this
  count through the already proved cycle bijection to the actual incident
  darts. It does not collapse distinct darts in the same adjacent face.
- `{structure,indexed-structure}-map-triad`: when the contract has four edges,
  its supplied face is in the ring kernel, has more than two incident darts,
  and fails adjacency to the supplied endpoint. A hypothetical adjacency
  witness is pulled back to its index to contradict the checked nonadjacency
  row. No new search or recursive trace is introduced.
- `{structure,indexed-structure}-map-contract`: combines typed ring/contract,
  off-ring endpoints, sparsity, size 1–4, and the conditional triad. Positive
  endpoint length proves that the supplied endpoint object is already a list;
  this avoids repeatedly transporting normalized-list predicates.

The original semantic definitions and native structural interfaces are
unchanged. The full structure-soundness admission still includes labeled
encoding conclusions: those are the next M4.12a obligation.

## Verification and cost

`build/proof-dev/m411-complete/report.json` checks all four final implications
in continuation, fresh finitary construction, and saved-result reuse with the
kernel and independent checker. Fresh results include the prerequisite library:

| Conclusion | Generated calls | Exported steps | Bytes | Generation CPU seconds |
|---|---:|---:|---:|---:|
| Dense embeddable | 1,300,164 | 780,909 | 7,848,503 | 0.563 |
| Indexed embeddable | 1,317,836 | 771,440 | 7,754,300 | 0.560 |
| Dense contract | 1,144,838 | 711,622 | 7,138,348 | 0.504 |
| Indexed contract | 1,167,051 | 710,144 | 7,121,812 | 0.531 |

Do not sum those independent fresh runs to estimate a shared theory. The
four-result chain from finitary axioms in `m411-chain/report.json` costs
**2,049,640 generated / 1,186,425 exported / 13,154,632 bytes**, 1.87 generation
CPU seconds. It includes M4.10 and its mathematical prerequisites once. These
are shared mathematical-library costs, not costs multiplied by 633 diagrams.

Selected exclusive builder costs in that chain (generated calls): radius
87,128 / 82,418; endpoint identity 33,433 / 35,581; endpoint sparsity
28,240 / 29,526; triad 47,722 / 47,072; contract assembly 26,068 / 23,556
(dense / indexed). Nested named preparation is excluded; unnamed lazy
preparation remains in the enclosing builder. The shared graph-snoc recipe
costs 2,880 calls. Final embeddability assembly costs 1,018 / 683 calls.

The workflow's scoped mismatch diagnostics and managed fresh/reuse runner
caught named/raw image boundaries, a binder-preservation mismatch, and a
naturalness/normalization mixup. The last now reports its actual connective
instead of only “unexpected formula connective.” No broad normalization or
increased search budget was needed. Token usage is unmeasured.

`build/four-color/m411-complete-finitary.log`: all **421** finitary challenges
pass fresh/reused proofs with both checkers, plus the raw, binder, normalization
and streaming regressions. Workspace remains about 3 GB.

The final warning cleanup was rechecked in `m411-final/report.json`: all four
challenge and certificate hashes are identical to `m411-chain`, and both
checkers pass.
