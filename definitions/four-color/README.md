# Finite four-color challenge

The new [finitary semantic definitions](Finitary.md) have a separate lightweight
builder and a growing catalog of checked basic laws. They define combinatorial maps, minimal
counterexamples, normalized colors/traces, matching covers and diagram goodness
without universes. The geometric challenge below uses the complex plane.

Status: definitions implemented and tested; **no four-color proof yet**.
The proof project and researched route are in
[prover/four-color](../../prover/four-color/README.md).

`extension-code.{h,cpp}` constructs the finite graph data used by the isolated
[extension compiler](../../prover/four-color/ExtensionInterfaces.md). It uses
ordinary list/pair definitions only; its experimental semantic assumptions
are confined to the prover experiment, not this definition builder.

`decoded.{c,h}` interprets that data as a finite graph/ring, with explicit
validity and computational bad-boundary predicates. `witnesses.{c,h}` chooses
counterexample Kempe families and their matchings and encodes triangular chord
data. These modules add no assumptions; the experiment's global soundness laws
remain admitted. See [the migration record](../../prover/four-color/DefinedInterpreters.md)
for exact contracts, tests and costs.

`quiz.{c,h}` and `quiz-match.{c,h}` define finite configuration-traversal
and exact-arity neighborhood checks. They reuse the structural map data;
neither predicate asserts reducibility. See
[quiz certificates](../../prover/four-color/QuizCertificates.md) for their
input formats. `guarded-bound.{c,h}` combines the matches with local-bound DAGs,
retaining configuration exclusion as an explicit premise; see
[guarded bounds](../../prover/four-color/GuardedBounds.md).

```sh
make -j2 build-axioms print-dump definitions/four-color/build-challenge
mkdir -p build/four-color
./build-axioms --universes 1 build/four-color/base.umd
./definitions/four-color/build-challenge four-color \
  build/four-color/base.umd build/four-color/challenge.umd
./print-dump --math build/four-color/challenge.umd
make check-four-color-definitions
```

The last line of the dump is:

```
def (challenge X) = ((finitePlanarGraphC X) => ((chromaticNumber X) ≤ⁱ 4))
```

The geometric dump uses `@` for graph application and the superscripts
`ⁱ`, `𐞥`, `ʳ`, and `ᶜ` for integer, rational, real, and complex operators.
Both builders support `-` for input/output, `--all`, `--list`, and help.
They load either bare axioms or a developed compatible theory. Construction
uses only the existing definition infrastructure and links no prover code.

## Graph and coloring convention

The general reusable definitions are in [../graphs.h](../graphs.h) and
[../graphs.c](../graphs.c). They need only finitary axioms.

- A graph is a record `(V,E)`. Operations read its two projections; they do not
  assume pair eta for arbitrary objects with those projections.
- `graphEdgeOn(e,V)` means e={u,v} for distinct u,v in V. The unordered pair
  is the set-theoretic `upair`, not the opaque logical pair used for records.
- `simpleGraph(G)` requires every edge to have that form. Loops are excluded;
  parallel edges cannot be distinguished in this set representation.
- `finiteGraph(G)` adds `finite(V)`. Edge finiteness follows mathematically
  from E being a subset of the two-element subsets of V; this is a planned
  library theorem, not an extra assumption in the definition.
- `graphRelabel(G,f)` maps the vertex set and each unordered edge through f.
  Injectivity and domain hypotheses belong to its consumers.
- `graphColoring(G,(S,c))` requires `simpleGraph(G)`, a set function c with
  domain exactly V and range contained in the palette S, and c(u) != c(v)
  whenever {u,v} belongs to E. The palette may be any set.
- `chromaticNumber(G)` is the membership minimum among ordinals admitting
  such a coloring. For a finite simple graph, an ordinal palette exists
  because the vertices can be assigned distinct colors from their finite
  cardinal.
- The combinatorial certificates use the specialized `fourColoring(G,c)`
  predicate with the ordinal palette {0,1,2,3}.

V can be any finite set: vertex labels need not be naturals or plane points.
The empty graph, isolated vertices, bridges and disconnected graphs are included.
Quantification over pairs of vertices uses one paired quantifier.

## Plane embedding convention

`planeGraphEmbeddingC(G,(p,a))` uses existing complex-plane topology:

1. G is simple; p is an injective set function with exact domain V and range
   contained in complexes.
2. a is a set function with exact domain E. Each a(e) is an `arcC`: a globally
   continuous real-to-complex function, injective on [0,1]. Only its [0,1]
   trace matters for this drawing.
3. The unordered endpoints {a(e)(0),a(e)(1)} equal p[e]. Orientation is arbitrary.
4. If p(v) lies on a(e)'s trace and v is a vertex, then v belongs to e. This
   separately forbids an edge from passing through an unrelated isolated vertex.
5. For distinct e,d, their trace intersection is contained in p[e∩d]. Thus
   edges can meet only at their common endpoint vertices; overlapping pieces
   and interior crossings are forbidden.

The image p[S] is written `funImage(graphRestrict(p,S))`, reusing the existing
function library. `planarGraphC(G)` existentially quantifies the pair (p,a).
`finitePlanarGraphC(G)` combines finiteGraph and planarGraphC.

This is the **finite vertex-coloring** statement. Region coloring, infinite
maps, loops and multigraph encodings are not silently included. The route to
combinatorial maps, duality and coloring transport are proof obligations in
[the plan](../../prover/four-color/Plan.md), not definitions of geometric planarity.

Tests inspect the public statement and binder scopes, unchanged axiom inventory,
finitary construction of the core, universe rejection for the geometric layer,
repeat construction, catalog selection and stream equivalence. No claims of
proved graph properties or existence of embeddings are made by these tests.

The finitary computational definitions also include the structural witness
checker (`structure.h`) and its coloring-code adapter (`encoding.h`). See
[the structural contract](../../prover/four-color/StructuralCertificates.md) and
[encoding contract](../../prover/four-color/EncodingCertificates.md). These are
definitions only; the experimental soundness schemas are confined to the prover
experiment, not the axiom or definition builders.

`hubcap.h` defines weighted one-/two-position charge constraints, their concrete
coverage/budget checker and the universally quantified conditional charge bound.
All definitions are finitary and use `toNat`/`toInt` totalization. See
[UnavoidabilityCertificates.md](../../prover/four-color/UnavoidabilityCertificates.md)
for the exact statement and experimental trust boundary.

`parts.h` defines totalized degree intervals (upper zero means infinity), finite
degree-box fitting, checked containment/intersection/splits/rotation, and their
universal semantic conclusions. `part-map.h` reads spoke/hat/fan observations
from an actual finite map and defines partial/exact fit. All are finitary;
none introduces assumptions. See [the degree-box contracts](../../prover/four-color/PartsCertificates.md).

`discharge-catalog.c` defines the reference's ordered 38-entry rule multiset.
`discharge.h` exposes constructor-aware rule transformations and the totalized
fit interface. `discharge.c` preserves tags, fan order and duplicate rules;
`discharge-fit.c` connects their interpretation to the degree boxes/maps above.
See [discharge certificate contracts](../../prover/four-color/DischargeCertificates.md).

`local-bound.h` defines aligned rule tables, complete finite search-DAG checks
and universal count-difference bounds for one or two sites. Its current
statement has no reducibility assumption. See [the local-bound contract](../../prover/four-color/LocalBounds.md)
for the separate guard needed by future configuration-exclusion leaves.

`presentation-scope.h` defines the scoped presentation checker and actual-map
`successful` / `forced` predicates. Labels refer to bases; closed-node reuse
checks that no forcing or label hypothesis escapes. Rotation and constructor-aware
mirror witnesses use existing interval/typed-part operations. See
[scoped certificate contracts](../../prover/four-color/ScopedPresentations.md).
