# M4.1: finite-map contracts and semantic composition

Audited 2026-11-27. **Contract audit complete; no new map theorem proved.**
At the time of this audit, M4.2–M4.12 remained proof obligations.
**Subsequent implementation:** [M4.2's orbit/component interface](Orbits.md),
M4.10, M4.11 and M4.12a are now proved and independently checked. Next is
M4.3.1 in the [detailed execution guide](M4-Sol.md).
This audit does not certify the remaining
admissions as true: it identifies their actual statements, supporting arguments,
and hypotheses which must not silently be added. It changes neither definitions
nor the native certificate interfaces.

## Findings and execution order

There is no need for another recursive map-checking language or a theorem
interpreting its execution. The structural rows already assert mathematical
facts about functions, cycles, incidence and ranks. Prove their semantic
consequences and compose them. Generic conjunction/count folds are appropriate
data operations, not a reason to encode the proof itself recursively.

Three avoidable detours were in the plan:

1. **Structural soundness through surgery.** Valid permutations, connectedness
   and the supplied Euler equation can establish a planar map directly.
   M4.10 needs orbit/finite-set theory, not M4.6's deletion analysis.
2. **Embeddable-patch checking through patch gluing.** The checked ring, face
   arities and radius witnesses directly establish `mapEmbeddable`. This does
   not construct an embedding into another map. M4.11 needs M4.10, not M4.9.
3. **Encoding through map geometry.** The names/layout checker establishes a
   finite graph relabeling, ring equation and contraction-label equation.
   Its mathematical core needs finite functions, incidence and cardinality,
   not planar separation. Separate it from reflected occurrence transport in
   M4.12. Likewise, prove gluing for an explicit semantic patch relation;
   extracting that patch from a minimal-map occurrence belongs later.

Recommended first consumer chain: **M4.2 → M4.10 → M4.11 → M4.12a**.
The [work packages](MathematicalStages.md#m4--finite-maps-surgery-and-patch-soundness)
are arranged in implementation order, with stable IDs retained: follow that
chain by M4.3 → M4.4 → M4.12b, then M4.9, then
M4.5 → M4.6 → M4.7 → M4.8a → M4.8b.
The surgery/separation branch and reflection branch remain necessary, but must
not block these direct structural proofs. No certificate savings are claimed
from this documentation change; its purpose is to avoid unnecessary mathematics
and future conversion work.

## Normalization and the existing library

Sources: [maps.c](../../definitions/four-color/maps.c),
[embedding.c](../../definitions/four-color/embedding.c),
[contracts.c](../../definitions/four-color/contracts.c).
Write a constructed map as `M=(D,(e,(n,f)))`; function application below means
the library's graph application. The raw validity condition is:

- `D` finite; `e,n,f` are bijections with domain and image exactly `D`;
- `n(f(e(x)))=x` for every `x∈D`.

Public map selectors first use `toFiniteMap`, which replaces an invalid input
by the empty map. Raw validity of a **constructed** output must still be proved;
otherwise a malformed result could disappear through normalization. Do not use
pair eta on arbitrary input objects. Work with their selectors or a constructed
record, with explicit normalization equations.

`finiteOrbit((D,p),a)` is the subset of `D` in every `p`-closed subset of `D`
containing `a`, with the additional guard `a∈D`. It is empty outside `D`.
Reflexivity, closure and the least-closed-set property are the first interface;
symmetry, partition and orbit-cardinality laws require a permutation on finite
`D`. They do not hold for an arbitrary function merely because its symbol is
called `finiteOrbit`. Components use the analogous closure under all three
permutations. Empty carriers and starts outside the carrier stay explicit.

Reuse `function-conjugate-value/domain/function` and the set library's
`graph-conjugate-round-trip` / `graph-conjugate-image-round-trip`, function
extensionality, list indexing, finite cardinality and generic Boolean-fold
laws. The source index finds these; it does not yet provide the needed map
orbit/partition library. Existing `embedding-*` proofs extract fields; they
do not establish embedding or surgery soundness.

`mapPlanar` is the equation
`#edgeOrbits + #nodeOrbits + #faceOrbits = #D + 2*#components`.
The reference defines planarity as zero genus using truncated natural
subtraction and division by two. Its `Euler_le`/`even_genusP` justify the
equivalence with exact Euler equality. Do not treat those two definitions as
definitionally identical when transferring the deletion argument.
`mapEligible` adds plainness, bridgelessness and precubicity, **not** connectedness
or cubicity. Plainness means a fixed-point-free edge involution; bridgelessness
means `e(x)` is not in the face orbit of `x`; precubicity bounds node-orbit
cardinality by three. The empty map is allowed and colorable.

`mapColoring(M,k)` clamps evaluations of `k` to four colors, requires face
invariance and edge inequality. `k` need not itself be a finite function.
First prove equivalence with its clamped restriction to `D`; do not add typing
assumptions to every use. A minimal counterexample is an eligible noncolorable
map with all strictly smaller eligible maps colorable. Connectedness, cubicity,
pentagonal/small-ring consequences and nonemptiness must be derived in M5.

## Native structural and encoding consumers

Sources: [structure.c](../../definitions/four-color/structure.c),
[encoding.c](../../definitions/four-color/encoding.c),
[structure-proof.cpp](experiment/structure-proof.cpp).
The C method named `admit` also dispatches to ordinary proved getters; its name
alone is not evidence that a rule remains admitted.

Let `Dta` be the 18-field structural data record; `W=(Dta,incidenceWitnesses)`;
`Q=(W,(nodePositions,facePositions))`; and `E=(Dta,encodingPayload)`.
The fixed native consumers are:

| Consumer | Exact implication, with packed arguments shown |
|---|---|
| Dense structure | `SC_CHECK(Dta) ⇒ SC_CONCLUSION(Dta)` |
| Indexed structure | `OC_CHECK(Q) ⇒ SC_CONCLUSION(p0(p0(Q)))` |
| Dense encoding | `SC_CHECK(Dta) && AD_CHECK(E) ⇒ AD_CONCLUSION(E)` |
| Indexed encoding | `OC_CHECK(Q) && AD_CHECK((p0(p0(Q)),payload)) ⇒ AD_CONCLUSION((p0(p0(Q)),payload))` |

Each is exported as `true = implication(...)`. Keep that final application
shape. Prefer proving shared semantic field lemmas, then deriving these
fixed adapters once. Do not force indexed evidence back through all dense
orbit/count checks just to reuse an old antecedent.

`SC_CONCLUSION` contains six facts: raw validity of the constructed map,
embeddability of its ring, validity of its contraction, the labeled dual-graph
equation, the ring-label function equation, and the contraction-label set
equation. These are mathematical output facts, not an execution-success flag.

| Checked data | Direct semantic rule to prove/reuse |
|---|---|
| Bounds, equal table lengths, edge involution, `n(f(e(i)))=i` | Lists define endofunctions on the initial ordinal; finite cancellation gives the required permutations. |
| Nonempty distinct cycles with successor equations | A listed cycle containing a dart is exactly its orbit. |
| Indexed cycle/position rows | Position advances modulo the listed length, names the current dart, and successor darts share the same list; derive the same orbit result directly. |
| Parent/rank rows | A non-root dart has an adjacent parent of strictly smaller natural rank; finite descent connects every dart to root zero. |
| Head/representative counts and Euler equation | The partition gives the orbit counts; connectedness supplies one component. Thus the checked arithmetic is exactly `mapPlanar`. |
| Ring rows, off-ring node sizes, radius witnesses | Simple node cycle with distinct face orbits; off-ring cubicity, face arities 3–6, and the actual two-hop radius predicate. |
| Contract/endpoint rows, uniqueness and triad witness | Exactly the fields of `mapValidContract`, including multiplicities and the size-four case. |
| Sparse incidence witnesses in both directions | Listed neighbor pairs are realized by darts and every dart pair is listed. No all-pairs adjacency rescan. |

The indexed checker needs a reusable theorem about a cycle with cyclic
positions. Natural-number induction to establish that theorem, and rank
induction for connectedness, are genuine mathematics. Neither needs a recursive
record of the C verifier's steps. Arithmetic Euler and orbit-count shortcuts
must be justified from these same semantic results, retaining their existing
conditional equalities and out-of-range branches.

The encoding's names form an injective function on the label ordinal. Internal
edges, boundary-cycle edges and cross edges must be proved distinct and
disjoint in the relevant categories; the degree-sum equality then rules out
omitted edges. **Equal counts alone are insufficient.** Derive the decoded
graph/ring/contract equations from these facts. The compact code and labels
are a justified representation boundary; expanding them on every application
or introducing a second graph representation is not required.

## Occurrence is not yet an embedding

`configurationOccurs((source,ring),(ambient,h))` supplies:

1. `mapEmbeddable(source,ring)`;
2. `mapPreembedding((source,(ambient,ringKernel)),h)`.

Embeddability consists of planar/bridgeless/plain/connected geometry, a simple
node-cycle ring, cubicity off that ring, ring-face arities 3–6, and radius two
of the kernel. Radius two means **exactly two adjacency hops through a kernel
face**, not just distance at most two. Simple ring includes injectivity of
index-to-face-orbit; a mere unique node cycle is weaker. The predicate does
not itself stipulate the structural checker's ring length greater than two.

Preembedding types `h(x)` into ambient darts for **all** source darts. On the
kernel it preserves faces and face-orbit cardinalities; the edge-central darts
cover the kernel up to face closure and are R-link connected there. Its
connectivity starts at `n(f(x))`, with internal path vertices in the designated
region, and ends at `y`. Replacing this by ordinary reachability from `x`
would change the contract.

There is **no injectivity hypothesis on h**, no ambient minimality, and no
already-given disk/remainder partition. These must not be silently inferred
from the name “preembedding”. The reference `embed.v` derives the needed
injectivity and patch under minimality, using its structural consequences.
Keep that in M5/M6; M4.11 only proves the checked source-patch fields.

`mapValidContract((M,r),cc)` gives bounded ring/contract darts, endpoints off
the ring, endpoint node-orbit sparsity, length 1–4, and a kernel triad for
length four. The triad counts **darts in one face** whose edge reaches an
endpoint face, with count greater than two and failure of adjacency to every
endpoint face. It is not just a count of distinct neighbor labels.
Validity alone does not give a smaller eligible contraction or its coloring.
Reference `contract_coloring` also assumes a **minimal counterexample**, using
small-ring/Birkhoff consequences to exclude contract rings. This is M6 work.

## Deletion and the Kempe perimeter

For a permutation `p` of finite `D` and `z∈D`, define skip on `D−{z}` by
`skip(p,z)(x) = if p(x)=z then p(z) else p(x)`.
The M4.5 generic contract is: it is a permutation on the reduced carrier,
its inverse is the analogous skip of the inverse, surviving orbit relations
are preserved, and the orbit count drops by one exactly when `p(z)=z`.
Use constructed function graphs and the inclusion as the surviving-dart map.

**Do not skip e, n and f independently:** this need not preserve their product
equation. For example, all three can be the same three-cycle; deleting one dart
independently makes all three the same transposition, whose triple product is
not the identity. The reference `WalkupE` skips node and face but uses the coupled edge
formula, for surviving `x`:

```
if e(z)=z then e(x)
else if f(e(x))=z then e(z)
else if e(x)=z then e(n(z))
else e(x)
```

`WalkupN/F` are cyclic conjugates of this construction. Prove the equations
and finite Euler/component changes directly; no code describing a deletion
algorithm needs an interpreter. Kempe closure uses **WalkupN(z), then
WalkupE(e(z))** in the reduced map. Contract coloring uses **two WalkupF**
steps. They share elementary laws, not one undifferentiated reduction theorem.

The Kempe input is a valid planar plain map and a list `r` that is a **unique
node cycle**, cubic off `r`. It need not have distinct face orbits, be connected,
or be bridgeless. The empty perimeter is a base case. A given coloring rules
out fixed node darts, hence a nonempty perimeter cannot have length one.

The needed selection lemma, without a coloring assumption, is:
for nonempty such `r`, there is `z∈r` with `f(z)=z` or `f(z)∉range(r)`.
The reference obtains this from `Euler_tree` in the cyclically permuted map,
after `planar_Jordan`. Here “Jordan” is a finite forbidden-Moebius-path property,
not the continuous theorem already proved elsewhere in this repository.
Its underlying directed link is `clink(x,y) := x=n(y) || f(x)=y`.
Reference `Moebius_path([x]++p)` requires a unique list, a `clink` path from
`x` along `p`, and the ordered-occurrence condition
`mem2(p, n⁻¹(last(x,p)), n(x))`. Preserve that reference condition's endpoint
convention when defining the finite-list counterpart; replacing it by mere
membership loses the separation statement. Empty lists are not obstructions.
M4.8 is therefore split into the finite separation theorem and its perimeter
selection consequence. No universes or continuous topology are involved.

After rotating so `rot(1,r)=[z,n(z)] ++ p1`, paired deletion has a surviving
injection with image `D−{z,e(z)}`. Its updated node-cycle `s` maps to:

- `p1` when `f(z)=z`;
- `[n(e(z)),f(z),n(z)] ++ p1` otherwise.

Keep these cases, their endpoint exclusions, uniqueness and cubicity proofs
explicit. Coloring restriction and lifting are conditional semantic laws;
they are not automatic for arbitrary deletion. In the first case the lifted
boundary difference must be nonzero and can be prescribed; in the second the
first two reduced boundary trace entries must differ (reference
`invh_col_s`). M5 composes these laws with matching transport and map-size
induction. Do not replace that genuine induction by a certificate interpreter.

## Gluing and reflection

For M4.9 use an explicit semantic patch relation with disk/remainder maps
`Md,Mr`, injections `hd,hr` to an ambient map, and boundary lists `bd,br`.
The reference's sufficient premises are:

- `bd` is a simple edge cycle; `br` is a unique node cycle;
- `map(hr,br)=reverse(map(hd,bd))`;
- `image(hr) = (ambientD−image(hd)) ∪ range(map(hd,bd))`;
- `hd` preserves node everywhere and edge off `bd`;
- `hr` preserves edge everywhere and node off `br`.

Together with map validity and the two injective carrier maps these specify
the partition, overlap and seam. Agreement of colors on the overlap gives
direct coloring gluing. In the trace interface the compatibility is
`traceR = rot(1,reverse(traceD))`, not mere equality; a global palette shift
aligns the actual seam colors. Reuse the existing trace/palette lemmas.
Proving this conditional gluing law does not require constructing the patch
from an occurrence, or running the surgery sequence backwards.

The reflection checker states, on equal finite dart ordinals:
`e'=e`, `f'∘f=id`, `n'(e(n(i)))=e(i)`, and
`r'=map(e,reverse(r))`, with bounds and lengths.
For valid plain maps this is `f'=f⁻¹`, `n'=e∘n⁻¹∘e`.
Prove this **actual** mirror convention; the reference mirror uses a different
dart labeling. Check both directions and transport occurrence as well as
colorings and minimality. The final native claim is
`reflectionCheck(p,q) ⇒ (configurationExcluded(p) ⇒ configurationExcluded(q))`.
Exclusion quantifies over minimal ambient maps and occurrence witnesses;
colorability transport alone cannot prove it.

No contraction-label equality is required in this reflection conclusion:
[exclusion.c](../../definitions/four-color/exclusion.c) uses only the source
map and ring. Invalid raw inputs still require care: when transporting an
actual occurrence, derive the validity of its opposite raw map using the
checked equations; do not use normalization to discard that obligation.

## Cost and verification gates

The structural and encoding semantic adapters are each applied once per
graph; reflected exclusion once per reflected use. Their shared proofs may
have nontrivial mathematical preparation cost. They must not introduce another
per-dart or per-pair pass in the generator. Native row/count/lookups continue
to supply exactly their existing proved facts, with shared recipes.

Before integrating each replacement: validate its exact native equation,
check fresh/continuation/reuse, exercise dense/sparse/indexed and relevant
Euler/count alternatives, and compare identical small fixtures with both
checkers. Include malformed bounds, repeated cycle entries, bad ranks,
one-sided incidence, omitted/duplicate layout edges and mirror orientation.
This audit ran no proof generation: generated/exported steps and bytes are
unchanged; no numerical optimization result is claimed.

## Reference anchors

All reference inspection uses revision
`c1d6b1cd5288bea4b067aac13cdde3c18dffe018` of
[rocq-community/fourcolor](https://github.com/rocq-community/fourcolor/tree/c1d6b1cd5288bea4b067aac13cdde3c18dffe018/theories/proof).
The additional small sources are hash-pinned in `data/reference.sha256` and
available through `python3 prover/four-color/data/fetch-reference.py`.

| Source | Audited interface |
|---|---|
| `hypermap.v` | map product, Euler/genus definitions, finite `Jordan`, mirror convention |
| `walkup.v` | `skip`, `skip_edge1`, `WalkupE/N/F`, planar preservation |
| `jordan.v` | `planar_Jordan`, `Euler_tree`, `planarP` |
| `geometry.v` | `ucycle_planar_plain_quasicubic`, stronger simple-ring geometry, `rlink_connected` |
| `coloring.v` | `embeddable`, `preembedding`, `valid_contract`, exact radius and triad |
| `kempe.v` | `Kempe_map`, paired surgery, `h_s` and `invh_col_s` |
| `patch.v` | nine fields of `patch`, `colorable_patch` and trace orientation |
| `embed.v` | minimal-map hypotheses; `pre_embed_inj`, `embed_patch`, exterior construction |
| `contract.v` | minimal-map hypotheses; `contract_coloring` and double `WalkupF` |

Reference theorems are proof guidance, not imported Micromath evidence.
