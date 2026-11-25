# Patch and occurrence interfaces

The definitions in [`embedding.c`](../../definitions/four-color/embedding.c)
close the occurrence-definition part of stage 11. They use finitary axioms,
the existing normalized finite maps, function application and lists. No new
assumptions are introduced. They do not yet provide per-configuration structural
certificates or the occurrence-exclusion theorem.

## Consumer contracts

`mapEmbeddable(M,r)` follows `embeddable` in the reference's
[`coloring.v`](https://github.com/rocq-community/fourcolor/blob/master/theories/proof/coloring.v):

- M is planar, bridgeless, plain and connected.
- r is a list of darts forming a node cycle with distinct face orbits.
- Every dart outside r has node degree three.
- Every boundary face has size three through six.
- The kernel (darts outside the boundary face band) has radius two: it contains
  a center x, and for every y in the kernel there is a z in the kernel adjacent
  to both x and y. This is the reference's exactly-two-hop predicate, not a
  separately chosen distance convention.

An empty list is allowed by the simple-ring predicate itself. Nonemptiness of
the kernel is forced by radius two. The diagram decoder's separate requirement
of at least three boundary vertices is unchanged. Connectedness allows the empty
map, as does the reference's universally quantified connectedness predicate.

`mapPreembedding((source,(target,A)),h)` evaluates h using `graphApply` and
requires:

1. All source darts map to target darts (the reference has this in h's type).
2. h commutes with face on A.
3. Face-orbit cardinalities are preserved on A.
4. A is covered by the face closure of edge-central darts, where edge-central
   means `h(edge(x)) = edge(h(x))`.
5. The edge-central part of A satisfies restricted R-link connectivity.

A is intersected with the source carrier internally. No injectivity of h is
assumed. The definition does not require h's raw graph to have a particular
domain; its evaluated values supply the map, just as in the coloring interface.

Restricted connectivity uses the precise reference contract: for every x,y in
the region there is a finite list p of intervening darts in the region, and an
R-link path from **node(face(x))**, through p, to y. This is not ordinary
reachability starting at x. `mapRlinkPath(M,(start,p))` checks carrier membership
and the links between consecutive elements of `listCons(start,toList(p))`.
There is no new path representation alongside the list library.

Finally:

```
mapConfigurationOccurs((C,r),(M,h)) =
  mapEmbeddable(C,r) && mapPreembedding((C,(M,mapRingKernel(C,r))),h).
```

Minimality and reducibility remain separate hypotheses of future theorems.
The future unavoidability consumer may first produce a weaker occurrence
witness; its conversion to this preembedding contract remains a proof obligation.

## Reference correction and saved states

The header comments of
[`geometry.v`](https://github.com/rocq-community/fourcolor/blob/master/theories/proof/geometry.v)
describe R-links using node, but the actual definition is
`rlink x y = cface (edge x) y`. Adjacency quantifies x over its face orbit.
The earlier contract module followed the comment; it now follows the definition.

The keys for `mapFaceAdjacent`, `mapContractTriad`, `mapContractTriadExists`,
`mapValidContract`, and the four `contract-valid-*` challenges/theorems are
versioned to **v2**. A saved v1 fact must not be mistaken for the corrected fact.
New embedding definitions begin at v1. The theorem getter now takes its version
from the challenge recipe instead of always appending v1.

## Verification and cost

Ten consumer projection lemmas are ordinary proofs: the three embeddable fields,
five preembedding fields, and two occurrence fields. They preserve the named
predicates instead of unfolding their map/quantifier bodies.

| Fresh challenge | Preparation calls | Target calls | Exported steps | Bytes |
|---|---:|---:|---:|---:|
| patch geometry | 431 | 277 | 437 | 3,925 |
| patch arities | 431 | 316 | 473 | 4,254 |
| patch radius | 417 | 314 | 460 | 4,130 |
| preembedding typed | 431 | 277 | 437 | 3,925 |
| preembedding faces | 431 | 316 | 473 | 4,254 |
| preembedding arities | 431 | 354 | 509 | 4,583 |
| preembedding cover | 431 | 392 | 545 | 4,912 |
| preembedding connected | 417 | 390 | 532 | 4,788 |
| occurrence patch | 431 | 277 | 437 | 3,925 |
| occurrence preembedding | 417 | 276 | 424 | 3,801 |

Each fresh run also has 10 outside calls and takes 3.5–4.6 ms here. The sequence
of ten continuation certificates totals 1,635 generated calls, 1,211 exported
steps and 10,883 bytes; these are separate certificates sharing saved theory,
not the size of one standalone proof. Saved-result reuse exports four steps.
Report: `build/proof-dev/1795225405007750127/report.json`.

`make check-four-color-finitary check-four-color-structure` passes: all **57**
ordinary statements are freshly checked and reused, with both checker
implementations; printed-term tests check the binder depths, edge convention,
path start and argument layouts. All 633 host structural checks still pass
after the adjacency correction (0.45 s; about 99 KB). Those checks remain
untrusted witness preparation, not kernel certificates.

The printer and fresh/reuse runner made scope and version review straightforward.
The main friction was contradictory reference comments: inspect the actual
definitions and their consumers before treating prose as a specification.

## Next consumer obligation

The [structural generator](StructuralCertificates.md) now checks the concrete
H/Y/R output tables directly, with shared global evaluation/soundness schemas
and no per-shape admissions. Constructor provenance is not required for this
route. The remaining adapter must connect its numbered graph to the coloring
exporter's encoded graph, preserving the boundary and contracted edges.
Unavoidability remains unfinished.
