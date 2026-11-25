# Contract semantics and structural witnesses

This completes the contract-predicate part of stage 11 in
[GeneratedAdmissions.md](GeneratedAdmissions.md). It does **not** complete
occurrence, H/Y/R construction certificates, or unavoidability.

## Definitions

[`definitions/four-color/contracts.c`](../../definitions/four-color/contracts.c)
uses the existing normalized map and list interfaces. No axioms, opaque symbols,
or universe dependencies are introduced.

The definitions follow `valid_contract`, `triad`, `sparse`, and `cc_coloring`
in the pinned local `coloring.v`. The reference's
[geometry.v](https://github.com/rocq-community/fourcolor/blob/master/theories/proof/geometry.v)
distinguishes face simplicity from node simplicity; confusing them would change
the contract condition. Its actual R-link definition uses **edge** (despite the header comment saying
node). The adjacency predicate now follows that definition; see the
[versioned correction](Embedding.md#reference-correction-and-saved-states).

- `mapFaceOrbit` and `mapNodeOrbit` return actual sets of darts, using the
  existing `finiteOrbit`; no new choice of orbit representatives is needed.
- `mapFaceBand(M,r)` is the face closure of `toList(r)`, and
  `mapRingKernel(M,r)` is its complement within `mapDarts(M)`.
- `mapSparse(M,p)` requires darts in the carrier and injectivity of the list
  mapping each entry to its **node** orbit. Multiplicities are preserved.
- `mapContractDarts(M,c)` interleaves each selected dart with its edge mate.
  It is defined through natural recursion and ordinary list concatenation.
- `contractSize(c)` says the normalized list has length in 1..4.
- `mapContractTriad((M,p),x)` counts incidences of the face at x with the
  face band of p. It requires more than two such incidences and at least
  one endpoint face not adjacent to that face. Counts are incidences, not
  automatically counts of distinct adjacent faces.
- `mapValidContract((M,r),c)` enforces carrier membership, off-ring placement,
  sparseness of the interleaved endpoints, size 1..4, and a kernel triad when
  the size is four. It does **not** silently assert that r is an embeddable ring.
- `mapContractColoring((M,c),k)` clamps values with `toColor`, requires face
  invariance, equality across the selected edges, and inequality across all
  other edges. It requires exact equality *iff* the dart is a selected
  endpoint, not merely equality in the forward direction.

Lists and maps are normalized internally; predicates reject genuine violations
instead of requiring external typing assumptions. No arbitrary record eta is
used. Choosing one dart per contracted edge is part of the representation;
reversing those representatives does not change the host audit result.

## Ordinary kernel proofs

Eight new lemmas are available through the normal on-demand getter. Every fresh,
continuation and saved-reuse proof passes, and `make check-four-color-finitary`
checks all 47 catalog statements with both implementations.

The following are **fresh** measurements. Preparation and target are generated
calls; exported steps cannot be additively attributed to individual dependencies.
The remaining 10 calls per row are outside named builders.

| Lemma | Preparation calls | Target calls | Exported steps | Bytes |
|---|---:|---:|---:|---:|
| valid contract: off ring | 431 | 316 | 473 | 4,254 |
| valid contract: sparse | 431 | 354 | 509 | 4,583 |
| valid contract: size | 431 | 392 | 545 | 4,912 |
| valid contract: triad | 417 | 390 | 532 | 4,788 |
| empty contract endpoints | 147,042 | 339 | 105,696 | 995,789 |
| empty contract size rejected | 24,351 | 562 | 16,864 | 157,126 |
| contract coloring: face invariance | 1,172 | 2,797 | 2,917 | 26,786 |
| kernel disjoint from boundary band | 9,820 | 248 | 6,506 | 60,430 |

The large fresh endpoint cost is existing recursion/list theory, not new map
reasoning. The last proof reuses `set_disjoint_difference` directly rather than
reproving set separation. Saved theorem reuse exports four steps. Generation
of each fresh test took below 0.07 seconds in these runs.

Reports:
`build/proof-dev/1795224666041383042/report.json` and
`build/proof-dev/1795224944580556769/report.json`. Retention may prune their large
artifacts; the compact reports retain the costs.

## Untrusted catalog preparation

```
python3 prover/four-color/experiment/structure-data.py \
  --output build/four-color/structure-data.json
make check-four-color-structure
```

This tool reuses the existing H/Y/R array constructor. Its optional dart-map
output does not alter the existing dual graph or SAT input. It checks the three
permutations, map identity, plainness, bridgelessness, connected Euler equality,
face-simple node-cycle ring, quasicubicity, boundary arities and radius two,
then checks the contract and finds a concrete triad when needed.

All **633 configurations** pass. Contract sizes are **513 / 15 / 61 / 44** for
sizes 1 / 2 / 3 / 4. All 44 four-edge contracts have a triad. Cf219 has 98 darts,
ring length 14 and a one-edge contract. The scan took 0.46 seconds and saved
99,097 bytes. This does not enumerate colorings and adds no per-coloring work.

The report retains a radius-two center and, when needed, a triad dart, its
incident darts and a nonadjacent endpoint. They are proposed witnesses, **not
proof evidence**. Future proof generation must establish the corresponding
Micromath predicates through kernel steps; accepting the host check is forbidden.
Six offline fixtures test orientation and label invariance, unchanged old graph
output, a four-edge triad, and rejection of duplicated endpoints, ring edges,
empty contracts, malformed permutations and repeated ring faces.

## Remaining consumer obligations

1. The reference embeddable-patch/preembedding conditions are now defined and
   their consumer projection lemmas checked; see [Embedding.md](Embedding.md).
2. The [structural generator](StructuralCertificates.md) now checks concrete
   output tables and the numbered graph directly, under fixed global schemas.
   It avoids requiring H/Y/R construction invariants first. Its remaining
   adapter must certify the coloring exporter's encoded vertex names, ordered
   ring and contracted edges before the two certificates can be assembled.
3. Connect occurrence/contraction to computational `diagramCodeBad`; implement
   the planned unavoidability/discharging certificate generator.

The existing computational experiment still has 405 fixed global admissions.
This milestone adds none and does not discharge their hard proofs. It changes
no computational certificate format or SAT problem.

The source printer caught binder/layout issues cheaply; reusable set and list
lemmas avoided a new map-specific foundation. The main remaining friction is
semantic representation, not tooling: the graph view alone loses the dart
incidence data required for structural certificates. The optional dart-map
output now preserves those data for the next step.
