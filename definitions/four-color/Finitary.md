# Finitary four-color definitions

The first semantic layer of the [admission-removal plan](../../prover/four-color/AdmissionPlan.md)
is implemented. It uses **finitary axioms only** and introduces no opaque
symbols or assumptions. The plane-graph challenge remains separate.

```sh
make -j2 build-axioms print-dump definitions/build-four-color-finitary-challenge \
    prover/prove-four-color-finitary check-solution
./build-axioms --fragment finitary finite.umd
./definitions/build-four-color-finitary-challenge --list
./definitions/build-four-color-finitary-challenge diagram-extension-good \
    finite.umd challenge.umd
./print-dump --math challenge.umd
./prover/prove-four-color-finitary challenge.umd solution.ump
./check-solution challenge.umd solution.ump
```

`--all` appends all named testing statements without selecting a challenge.
Builders accept `-` for input/output. The theorem getter reuses results loaded
from a theory dump. `make check-four-color-finitary` checks all 57 current
proofs, including replay by `implementations/check.c` as well as `check-solution`.

## Maps and minimal counterexamples

[`maps.c`](maps.c) uses the record `(D,(E,(N,F)))`:

* D is a finite set of darts; E, N and F are permutation graphs on exactly D.
* `N(F(E(d))) = d` for d in D.
* `isFiniteMap` validates those raw fields. `toFiniteMap` keeps a valid record
  and otherwise returns `(0,(0,(0,0)))`, the empty map.
* `mapDarts`, `mapEdge`, `mapNode`, `mapFace`, and all map operations below
  read the normalized map. No record eta law is assumed.

`finiteOrbit((D,f),x)` is the subset of D lying in every f-closed subset of D
containing x, and is empty if x is outside D. On a permutation it is the usual
orbit. Components use closure under E, N and F together. This definition does
not need a set of all natural numbers or an unbounded list of iterates.

`mapPlanar` is the Euler equality

```
#E-orbits + #N-orbits + #F-orbits = #D + 2 * #components.
```

This includes empty and disconnected maps. `mapPlain` requires E to be a
fixed-point-free involution. `mapPrecubic` bounds N-orbit sizes by three.
`mapBridgeless` forbids E(d) from being in the F-orbit of d.
`mapEligible` combines planarity, bridgelessness, plainness and precubicity.
Separation, surgery and equivalence with geometric planarity are future
theorems, not hidden parts of the definition.

`mapColoring(M,c)` evaluates c on each dart and clamps each value with
`toColor`; values are constant along F and unequal across E. Thus c can be
arbitrary graph data: the predicate imposes color constraints, not an external
function/range typing assumption. A finite function with these clamped values
can be constructed with the existing `functionGraph` interface. The equivalence
with the reference's explicitly typed coloring is a remaining library lemma.

`minimalMapCounterexample(M)` says M is eligible and not colorable, and that
every eligible map with fewer darts is colorable. All sizes are natural
cardinalities. Connectedness, cubicity, local connectivity and catalog occurrence
conditions must be derived; they have not been assumed in this definition.

## Colors, words and matching covers

[`words.c`](words.c) defines:

* `toColor(x)` keeps x in the ordinal 4 and otherwise returns zero.
* `colorXor(x,y)` clamps both arguments and performs the two-bit XOR table.
* `isColorWord(x)` means a list with values in the ordinal 4. `toColorWord(x)`
  keeps such a list, otherwise returning the empty list. This preserves the
  established whole-object guard convention.
* `colorWords(n)` is the set of function graphs from `toNat(n)` to the ordinal 4,
  constructed by selection from a powerset of a Cartesian product.
* `colorTrace(w)` takes XOR differences between cyclic neighbors of
  `toColorWord(w)`. The last neighbor wraps to index zero; the empty word
  produces an empty function graph.
* `traceSpace(n)` keeps nonzero-valued traces of words in `colorWords(n)`.
  This expresses cyclic XOR closure through a finite witness, without yet
  choosing an optimized recursive checker. The empty trace is included at
  length zero; there is no proper trace of length one.
* `toTrace(x)` keeps x in `traceSpace(listLength(x))`, otherwise returning
  the empty trace.

These semantic traces use values **1,2,3**. The experiment's packed labels
0,1,2 encode those values; its invalid label 3 corresponds to semantic zero.
The encoding conversion is still to be proved before connecting the replay.

`traceActive(t,d)` lists positions with edge value unequal to normalized
direction d. Invalid directions become 1. `traceFlip(t,(d,S))` XORs d at
selected active positions; the mask is indexed by **active-port rank**, not
raw word position. The rank at position i is `natCard(active ∩ i)`.
`tracePalette(t,p)` uses the edge action `p(0) XOR p(e)`, with invalid palette
graphs replaced by the identity permutation. A flip with an arbitrary mask
need not be closed; closedness for matching-compatible masks is a theorem to
prove, not something concealed by normalizing its output.

`noncrossingMatching(n,m)` requires a fixed-point-free permutation involution
on `toNat(n)`, excluding `i < j < m(i) < m(j)`. `matchingSelection(m,S)` says
the selection status agrees at matched endpoints. Bits outside the domain
are irrelevant. `matchingCover(n,C)` says every noncrossing matching on those
ports admits a selection in C. This predicate exists as a getter, but arbitrary
covers are not exported as universally true challenges.

`kempeClosed(n,P)` requires P to be a subset of `traceSpace(n)`, palette
invariant, and for every paired `(trace,direction)` to admit a noncrossing
matching whose compatible selections all give traces in P. The existential
matching is inside the universal trace/direction quantifier. This order is
essential: no fixed matching is assumed to work for all boundaries.

The future recursive scan states must process **partial words** using the
ordinary non-list-as-empty convention. Do not apply `toTrace` to each suffix:
a suffix of a closed trace need not itself be closed. The normalized operations
above are semantic entry points; equations relating them to efficient state
recurrences remain to be proved. No experimental scan admission has yet been
replaced.

## Diagram extension and goodness

[`diagrams.c`](diagrams.c) uses `D=(G,ring)` with the existing simple graph
record G and a ring list. `diagramTrace(D,c)` extracts clamped vertex colors in
that ring's order and takes their edge trace. Ring list arguments normalize
through the existing list operations.

`diagramExtensionAtTrace(D,t)` says t belongs to the trace space of that ring
length and is the trace of a proper four-coloring of G. It is a low-level
predicate with explicit validity, not an operation asserting every t is valid.
The public `diagramExtends(D,t)` supplies `toTrace(t)` to it.

`diagramGood(D,t)` normalizes t and requires

```
t in traceSpace(length(ring)) &&
all P. (kempeClosed(length(ring),P) && t in P) =>
    exists u in P. diagramExtensionAtTrace(D,u).
```

The extension-implies-good proof uses u=t. It has no graph-shape assumption:
the necessary trace validity is already part of the extension predicate.
The theorem is independently checked, including its nested binder transport.
It does not establish Kempe closure of an actual exterior; that is still the
substantial map-theoretic obligation.

## Definition review and remaining interfaces

The record orientation, Euler component term, face-coloring convention and
minimality measure were checked against the reference interfaces linked in
the admission plan. Printed definitions were inspected for capture, especially
the two closed-subset binders in orbit/component definitions and the three
levels in Kempe closure. Regression tests retain these scope/shape checks.

The proof tests cover normalization identities and unconditional idempotence,
matching involution, minimality consequences, and extension implying goodness.
They do **not** prove all typing/closure, color table, map-orbit or surgery
properties yet. In particular, validity of the empty map and the normalized
map's general output-validity theorem remain to be proved.

Occurrence/preembedding and contract predicates (including the triad) are now
defined. The structural checker now certifies concrete output tables and their numbered
dual graph under fixed experimental schemas; H/Y/R invariants are optional for
that route. The adapter to the coloring exporter's vertex encoding remains.
The correspondence of efficient recursive scan states with the semantic
operations is also pending.
Do not label the definition gate or admission-removal project complete yet.

## Finite Catalan coverage certificates

`covers.{h,cpp}` builds finite positive Boolean polynomials for the Catalan
interval recurrence and its restrictions to chords whose endpoints have equal
mask bits. It uses balanced projections of X for chord data and universally
closes the coverage formula. All construction uses ordinary definitions.

The corresponding compiler proves each finite coverage identity; it does not
yet prove the generic bridge to `noncrossingMatching` / `matchingCover` above.
See [the precise interface and measurements](../../prover/four-color/MatchingCovers.md).

## Matching-cover consumer

The [abstract closure laws](../../prover/four-color/Closure.md) prove that a
matching cover selects a permitted flip inside any Kempe-closed family, and
that goodness of all selected flips implies source goodness. Their diagram,
family, direction and mask-set inputs are arbitrary; the premises stay explicit.
`diagramGoodAtTrace` exposes goodness on an actual valid trace, while public
`diagramGood` retains normalization through `toTrace`. This prevents the
closure proof from silently normalizing a raw family member.

[Matching interval semantics](../../prover/four-color/MatchingSemantics.md)
adds invariant-selection, open-chord-interior, and carrier-complement laws.
Their statements use X=(port count,matching), with Y the selected set or chord
endpoint. The subsequent [restriction theorem](../../prover/four-color/MatchingRestrictions.md)
introduces `noncrossingMatchingOn(D,m)` on an arbitrary carrier. It proves
agreement with `noncrossingMatching(n,m)` at D=toNat(n), and preservation under
invariant restrictions. The carrier-level predicate asserts the permutation,
involution and noncrossing conditions; finiteness and order come from consumers.
The ordinary natural-port definition is unchanged. No Catalan theorem is assumed.

The [matching-even challenge](../../prover/four-color/MatchingEvenness.md) proves
`finite(X) && noncrossingMatchingOn(X,Y) => setParity(X) = false`. Its arbitrary
carrier is deliberate: chord restrictions retain their original port indices.
The proof uses a general finite fixed-point-free involution theorem from the
cardinal library; it makes no nonemptiness or ordinal assumption on the carrier.

The [first-chord split](../../prover/four-color/MatchingSplit.md) adds three
challenges: invariant union, invariant edge, and the first-port decomposition.
For a matching on N=toNat(n) with zero in N, its partner j has natParity(j)=true;
the restrictions to (0,j) and N minus ordSucc(j) are matchings on those exact
carriers. These are not renumbered or coerced into natural initial segments.

## Structural contracts

[`contracts.c`](contracts.c) adds normalized map face/node orbits, face bands,
ring kernels, node-simple endpoint lists, and contract validity with the
four-edge triad condition. It also defines contracted map coloring with exact
equality on selected edges and inequality elsewhere. All definitions remain
finitary. See [contracts and tests](../../prover/four-color/Contracts.md) for
argument layouts, consumer obligations and the catalog witness survey.

## Embeddable patches and occurrence

[`embedding.c`](embedding.c) defines patch geometry, boundary arities, radius
two, edge-central darts and the reference preembedding conditions. Connectivity
paths use the list library and retain the reference start `node(face(x))`.
`mapConfigurationOccurs((C,r),(M,h))` combines embeddability of the patch with
a preembedding of its kernel into M. It does not assume injectivity or minimality.
See [exact contracts, versioning and ten checked lemmas](../../prover/four-color/Embedding.md).

## Structural certificate checker

[`structure.c`](structure.c) defines concrete finite-table checks and their
semantic conclusion; it adds no assumptions. The separate experimental prover
uses fixed global evaluation/soundness schemas to derive each concrete instance.
See [checks, debt and measured certificates](../../prover/four-color/StructuralCertificates.md).
