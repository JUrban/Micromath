# Structural witnesses: M4.10

M4.10 is **complete and independently checked**. Both dense and indexed
structural witnesses imply raw map validity and Euler planarity. Their parent
ranks also give rooted connectedness. The proofs use only finitary axioms.
The full structure-soundness interface additionally contains the patch fields
assigned to M4.11; that larger admission has not been removed prematurely.

The consumer remains the original structural data, without strengthening its
hypotheses or changing a native certificate. See [MapAudit.md](MapAudit.md#native-structural-and-encoding-consumers).
The proved final statements are

```
structureCheck(data) -> isFiniteMap(structureMap(data)) && mapPlanar(structureMap(data))
structureIndexedCheck(Q) -> isFiniteMap(structureMap(Q00)) && mapPlanar(structureMap(Q00))
```

## Proved interfaces

Use the ordinary finitary theorem getter. Statements are in
`definitions/four-color/finitary-challenges.c`; proofs are in
[map-foundation.c](map-foundation.c) and [orbits.c](orbits.c).
All use finitary axioms, with no additional assumptions.

| Theorem | Exact mathematical role |
|---|---|
| `map-from-functions` | On finite `D`, three endofunctions with `n(f(e(x)))=x` are permutations, hence the raw tuple is a valid map. |
| `structure-map-valid`, `indexed-structure-map-valid` | The checked bounds, lengths and composite identity supply those endofunctions. No normalization to an empty map substitutes for this obligation. |
| `component-ranked-cover` | `Y=(root,(parent,rank))`. A root in the dart carrier and an adjacent parent with strictly decreasing membership rank for every non-root dart imply `component(M,root)=mapDarts(M)`. |
| `structure-connected`, `indexed-structure-connected` | Apply that rule to the actual checked parent/rank tables and root zero. |
| `component-family-singleton` | Root membership and full coverage imply `mapComponents(M)={mapDarts(M)}`. |
| `orbit-invariant` | `X=(D,p), Y=(h,a)`. If `D` is closed, `a` is in `D`, and `h(p(x))=h(x)` on `D`, then `h` is constant on the orbit of `a`. |
| `orbit-sequence-reachable` | `X=(D,p), Y=(k,h)`. A natural-length sequence starting in `D` with `p(h(i))=h(succ(i))` stays in its initial orbit. |
| `orbit-representative-cardinality` | `X=(D,p), Y=h`. On a finite permutation, if `h(x)` belongs to `orbit(x)` and `h` is invariant under `p`, then the orbit family has the cardinality of `{x in D : h(x)=x}`. |
| `structure-occurrence-cardinality` | For natural `X`, the occurrence counter at `(X,Y)` equals the cardinality of the indices selected by its row predicate. |
| `structure-{node,face,edge}-head-cardinality` | The corresponding three representative counters have the same selected-index cardinality interface. |
| `structure-cycle-index-orbit` | `X=(cycle,table), Y=index`. A checked cycle, carrier closure of the normalized table, and an in-range index imply that the indexed entry is in the orbit of the cycle head. |

| `orbit-predecessor` | Every member of a finite permutation orbit has a predecessor in the same orbit. |
| `structure-cycle-member-orbit` | Nonzero occurrence count and cycle validity put a dart in the orbit of the listed head. |
| `indexed-orbit-head` | The indexed cycle/position conditions put the listed head in the dart's orbit, without a dense-cycle conversion. |
| `structure-{node,face,edge}-orbit-count` | Each native head counter equals the cardinality of the corresponding actual orbit family. |
| `indexed-structure-{node,face,edge}-orbit-count` | The same conclusion from the indexed witnesses. |
| `structure-map-planar`, `indexed-structure-map-planar` | The original structural checks imply both `isFiniteMap` and `mapPlanar` of their raw structural map. |

The function library adds `fun_injective_from_values`: pointwise cancellation
on a function's domain proves its injectivity. The set-theory library adds
`set_theory_rank_descent`: a set in which every point has another point of
strictly smaller membership rank is empty. Neither assumes that the rank is
natural, or even that the rank graph is a function.

## Arguments and computational boundaries

For map validity, cancel `e`, then `f`, then `n`. At each stage the existing
finite-injective-endomorphism theorem provides surjectivity for the preceding
maps. This proves raw validity before using public normalized selectors.

For connectedness, take the complement of the root component. M4.2 makes that
complement closed under all three permutations. A nonempty complement would
have a point of membership-minimal rank; its adjacent parent is still in the
complement and has smaller rank, a contradiction. The minimum-value theorem
supplies this argument globally; no rank-table traversal or new recursive
checker is introduced.

For representative counting, map each fixed representative to its orbit.
Orbit invariance proves injectivity, and `h(x)` provides a representative for
every orbit. Function-graph and cardinal-bijection laws finish the count.

The raw conjunction fold uses the existing rounded-fold/quantifier theorem.
The dense row contains a nested cycle fold, so its roundedness is justified
once by the cached `cycle-quantified` equation. Count folds reuse the existing
natural-filter-count theorem. These are fixed algebraic interfaces, not
soundness inductions over a second certificate representation.

The cycle-index argument uses bounded natural induction through
`orbit-sequence-reachable`. For indices below the requested position, cyclic
successor cannot wrap: `j in i in length` implies `succ(j) in length`.
This is induction on a mathematical sequence, not on a checker trace.

## Completed semantic identification and Euler assembly

For dense cycles, nonzero occurrence count supplies an index; cycle-index
reachability and permutation symmetry put the listed head in the dart's orbit.
For indexed cycles, the cycle table is invariant on each orbit. Suppose the
listed head were absent. Every dart then has nonzero position. Its predecessor
in the orbit cannot wrap to position zero, so it has a strictly smaller
position. The existing membership-rank descent theorem makes that orbit empty,
contradicting membership of its starting dart. This is a direct finite
permutation argument; it does not reconstruct a dense cycle certificate.

The node/face representative function is the graph of the head lookup over the
dart carrier. Its orbit membership and invariance feed the same
`orbit-representative-cardinality` theorem. For edges, use the larger natural
endpoint of the fixed-point-free involution. Membership asymmetry and ordinal
comparison identify its fixed points with the native edge-head predicate.
The equality of the fixed-point selection and the native selection is proved
once through selection congruence. No concrete graph tables are revisited.

Finally, raw validity exposes the actual map selectors. Ranked connectedness
and the checked zero root make the component family a singleton. Cardinality
of the natural dart carrier and the three orbit-count equalities turn the
native Euler equation into `mapPlanar`. The dense and indexed proofs share this
assembly, including the natural/ integer addition interface.

Next is M4.11's patch/interface conclusion. No disk embedding or drawing
interpretation is claimed by M4.10: planarity here is the combinatorial Euler
predicate on valid finite maps.

## Verification and cost

`build/proof-dev/m410-complete/report.json` checks all eleven results added to
finish M4.10 in continuation, independently fresh from finitary axioms, and
saved-result reuse. Both kernel and independent checker passed every proof.
The earlier fifteen supporting results were already checked by
`m410-verify/report.json` (retention may compact that report).

Fresh end-to-end costs, including all prerequisites actually required:

| Final theorem | Generated calls | Exported steps | Bytes | Generation CPU |
|---|---:|---:|---:|---:|
| Dense structural map valid and planar | 1,015,600 | 648,364 | 6,496,677 | 1.22 s |
| Indexed structural map valid and planar | 976,056 | 625,913 | 6,269,785 | 1.39 s |

These are alternative fresh proofs; their costs must not be added as if they
had no shared dependencies. The eleven-result continuation chain from bare
finitary axioms totals **1,220,452 generated calls, 825,450 exported steps,
9,532,861 bytes**, and 4.29 generation CPU seconds. It retains useful named
intermediate results; it is not the dependency-pruned certificate of a single
final theorem. Every saved-result reuse costs six calls/four exported steps.

In that chain the final dense builder owns 16,806 calls; 129,804 are named
preparation (including connectedness not previously requested in that chain),
and six are outside. The indexed builder owns 16,384 calls, with 23,508 named
preparation and six outside. These are shared library proofs, not extra work
per graph or an increase to the computational certificate estimate.

The six orbit-count adapters share one implementation and the generic
representative theorem. The main workflow friction was matching named
`graphApply` against the raw choice expression under a binder. Small scoped
unfolds at the interface, with kernel-checked equality, resolved this without
unfolding whole tables or changing the definitions. Fresh checks confirm that
construction does not rely on a previous adapter's preparation.

`build/four-color/m410-final-finitary.log` records all 384 finitary challenges
passing fresh/reused proofs with both checkers, and the existing cache-disabled,
binder/normalization/stream regressions. The first run hit its 180-second test
timeout during older raw regressions; the complete rerun passed within the
300-second bound. No test or proof validation was weakened. Workspace: about
3.0 GB. No full-catalog computational run was performed.

Reproduce:

```sh
python3 tools/proof-dev.py four-color-finitary \
  structure-map-planar indexed-structure-map-planar \
  --fragment finitary --mode verify --profile
```
