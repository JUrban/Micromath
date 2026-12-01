# Finishing M4: execution guide for Sol

This guide records the M4 implementation and its original execution plan.
Read [Current.md](Current.md) first for the latest checked state. The stable stage
IDs and overall dependencies remain in [MathematicalStages.md](MathematicalStages.md)
and [mathematical-plan.json](mathematical-plan.json). The exact existing
consumer contracts are in [MapAudit.md](MapAudit.md).

**M4 is complete.** The two checkers accepted finite separation, perimeter
selection, and the selected-dart reduction in `m48b-verified`.

## How to use this handoff

Each numbered item below closes a particular interface. Work on one item at a
time, retaining its integration consumer. Some items may need several sessions;
the old estimates in stretches are not promises. In particular M4.6 and M4.8a
contain substantial mathematical arguments, not routine Boolean assembly.

Names below in mathematical notation are **proposed contracts**, unless linked
to an existing implementation. They are not registered theorem names. Before
coding an item:

1. Find the existing helpers and read their actual hypotheses. Write the exact
   challenge expression, including packed argument layout and binder depths.
2. Write the short mathematical proof and the next consumer call. If an item
   says “contract gate”, complete that gate before implementing its proof.
3. Add ordinary definitions, challenge/getter registration, and the builder.
   A missing prerequisite must fail construction, never dispatch to an admission.
4. Check the consumer through both checkers, then fresh finitary construction
   and saved-result reuse. Record costs and update Current.md. A new helper
   without its intended consumer is not completion of the item.

Do not add assumptions, change the kernel, change `implementations/`, or edit
Mathematics.md. Existing fixed admissions outside this task remain explicitly
admitted. Finishing M4 does not prove M5–M7 or the full four-color theorem.

### Implementation and proof discipline

- Prove semantic facts about finite maps, functions, orbits and colorings. Do
  not introduce a deletion-program trace and then prove its interpreter sound.
  Mathematical induction on a finite carrier or list is appropriate.
- Preserve the efficient native statements and their arguments. Global proof
  preparation is shared; its cost must not be regenerated per graph.
- Reuse `definition_require` / `lemma_require`. Prefer a small topic `.c`
  module over growing `map-foundation.c`. Candidate module boundaries are map
  transport, reflection, patch gluing, Walkup, and finite separation.
- Register through the current pattern in
  [finitary-challenges.c](../../definitions/four-color/finitary-challenges.c),
  [theorems.c](theorems.c), and
  [test-four-color-finitary.py](../../tests/test-four-color-finitary.py).
  Inspect their dispatch conventions before adding entries. Add needed objects
  to the relevant Makefile lists, including `FOUR_COLOR_STRUCTURAL_PROOFS` when
  a native provider calls them. Build only the affected targets.
- Prepare folded operation/context laws once. Use direct kernel equality for
  unconditional conversions; use the existing guarded machinery consistently
  for conditional ones. Do not unfold whole orbit or map definitions to fix a
  local mismatch.
- Keep named reusable results; release applications and binder-local facts
  through scratch scopes. Read [ProofDevelopment.md](../ProofDevelopment.md)
  for lifetimes and scoped budgets. Copy a `ThmBody` before kernel calls.

## Notation and traps shared by every item

Write a constructed raw map as `M=(D,(e,(n,f)))`. Composition is ordinary
right-to-left composition of graph functions. Raw validity requires finite D,
each permutation's domain and image exactly D, and `n(f(e(x)))=x` for x in D.
Public selectors use `toFiniteMap`; invalid inputs become the empty map.
Prove raw validity of a construction before simplifying its normalization.
Do not infer raw validity from the well-behaved normalized selectors.

`O(p,x)` denotes the finite orbit on its specified carrier. It is empty when
x is outside that carrier. `C(M,x)` denotes a component. Orbit laws for a
permutation need its domain/image hypotheses, even when the public operations
are total. Existing interfaces: [Orbits.md](Orbits.md), [orbits.c](orbits.c).

Let `L(M)=#D+2*#components` and
`R(M)=#edgeOrbits+#nodeOrbits+#faceOrbits`, using integer arithmetic on natural
cardinalities. Micromath planarity is **L=R**. The reference defines genus by
truncated subtraction and division. Translating `genus=0` to L=R requires the
Euler inequality; it is not a definitional rewrite.

`eligible` means planar, bridgeless, plain, precubic. It does not include
connectedness or cubicity. Empty maps are allowed. Those extra properties of
minimal counterexamples belong in M5. “Plain” includes a fixed-point-free edge
involution. Never use edge involution on an arbitrary valid hypermap.

A coloring is evaluated by `graphApply` and clamped to four colors. The input
object need not itself be a function. Use its finite function-graph restriction
when transporting it. Preserve this totalization rather than adding an
`isFunction(k)` hypothesis to the consumer.

A unique node-cycle perimeter and a configuration's face-simple ring are
different contracts. The Kempe perimeter is only the former. Preembeddings
are not assumed injective. An occurrence does not itself supply an ambient
disk/remainder partition.

## Execution order and deliverables

| Order | Work items | Result needed by the next consumer |
|---|---|---|
| 1 | M4.3.1–4 | Carrier, orbit, coloring and eligibility transport |
| 2 | M4.4.1–3 | Native mirror and cyclic boundary transport |
| 3 | M4.12b.1–3 | Exact reflection checker soundness; close M4.12 |
| 4 | M4.9.1–3 | Conditional semantic patch gluing |
| 5 | M4.5.1–3 | Coupled Walkup deletion with valid maps |
| 6 | M4.6.1–4 | Orbit/component accounting and Euler planarity |
| 7 | M4.7.1–3 | Perimeter reduction, assuming a suitable dart |
| 8 | M4.8a.1–4 | Euler planarity forbids finite crossing paths |
| 9 | M4.8b.1–2 | Suitable dart exists; close M4.8 |

These are 29 work packages, not 29 predicted sessions or 29 new theorems.
Reuse may merge packages; an unresolved reference case may require a further
split. M4.8 and M4.12 are aggregate completion gates, not extra proofs.

## M4.3 — Relabeling

Existing tools: [graphs.h](../sets/graphs.h) has `fun_conjugate`,
`fun_conjugate_function`, `fun_conjugate_domain`, `fun_conjugate_value`, and
round-trip interfaces. Inspect their guards. Cardinality transport belongs in
[cardinals.h](../sets/cardinals.h), not a parallel map-cardinality theory.

### M4.3.1 — Conjugated map is valid

Input: valid M and a bijection h with domain D and image D'. Output: a valid
map `H=(D',(h e h^-1,(h n h^-1,h f h^-1)))`, and its three value equations
`p_H(h x)=h(p_M x)` for x in D. A useful layout is X=(M,h), Y=x; derive D'
as image(h), so it is not a redundant parameter.

First prove any missing conjugate image/permutation fact in the function
library. The triple-product proof is three value rewrites followed by the
original map equation. Finite image gives finite D'. Use constructed-map field
equations and function extensionality; do not expand the orbit machinery.
Exit: validity and value challenges pass, including empty D and identity h.

The relabeling operation takes `(M,h)` as its two arguments and conjugates
the raw fields of M. The validity challenge uses `X=(M,h)` and requires
`isFiniteMap(M) ∧ (injective(h) ∧ domain(h)=p0(M))`. Its conclusion is
`isFiniteMap(relabel(M,h))` together with the four public selector equations.
The pointwise challenge adds `Y∈p0(M)` and concludes the edge, node and face
value equations at `h(Y)`. The identity quantifier in the validity proof
binds a dart of `image(h)`. All map and graph arguments are lifted once
under that binder.

For a target dart y, take x=h⁻¹(y). The inverse graph has domain image(h)
and gives h(x)=y. Conjugation takes h(x) to h(p(x)). Injectivity follows by
canceling h and then p. Its image is image(h), since p is onto the source
and p⁻¹ picks a preimage of x. Apply this argument to each raw permutation.
Finiteness follows from the finite-image theorem applied to h on its domain.
Apply the three value equations in edge, face, node order to transport the
original map identity. Raw validity then yields the selector equations via
the normalization identity. The pointwise challenge consumes those equations.
The orbit transport proof will use the pointwise challenge for closure and
the selector equations for the new carrier and permutations.

### M4.3.2 — Orbits and components transport

Prove `O(p_H,h x)=image(h,O(p_M,x))` for x in D. Forward inclusion follows
from leastness: the image contains h x and is closed under p_H. Obtain the
reverse inclusion by inverse relabeling, not a new traversal of an orbit.
Use the same argument with all three closure laws for components.

Lift to families of orbits/components: image under `S ↦ image(h,S)` is the
new family. Injectivity follows by inverse image. Nonempty orbit representatives
are in D; do not apply the member theorem to an arbitrary empty orbit.
Exit: family bijections and their cardinality equations, including empty maps.

The permutation-level pointwise challenge uses `X=(h,p)` and root `Y`.
Its premises are `injective(h)`, `permutationOn(domain(h),p)` and
`Y∈domain(h)`. With `q=conjugate(h,p)`, it concludes
`O(q,h(Y))=image(O(p,Y), x ↦ h(x))`. The two orbits use `image(h)` and
`domain(h)` as their respective carriers. The image body binds one dart.
This statement needs only the closure and leastness laws, so it applies
without a finiteness premise. Its map consumers will supply the permutation
premises using the relabeling selector equations.

In each direction, the image of a closed subset is closed for the conjugated
permutation. A member of the image supplies a source point in that subset.
Apply closure and the pointwise intertwining equation at that point.
Monotonicity of image gives the carrier bound. Apply orbit leastness toward
the image of the source orbit. In the reverse direction use the inverse
bijection to put the source orbit inside the inverse image of the target
orbit, then apply h to each witnessed point to get the other inclusion.
Inverse relabeling here works on the carrier and permutations. An arbitrary
raw map can have the right projections without being their constructed pair.

The component challenge uses `X=(M,h)`, root `Y` and the map-value guard
from M4.3.1. It concludes `C(relabel(M,h),h(Y))=image(C(M,Y), x ↦ h(x))`.
Apply the same leastness argument with all three closure clauses. The map
value theorem supplies the intertwining equations. The selector equations
convert between each public dart carrier and the domain or image of h.

The family challenges use the same `X` layouts with the root premise removed.
For source family A and target family B, they conclude
`B=image(A,S ↦ image(S,x ↦ h(x)))` and `card(B)=card(A)`. Under the inner
image binder, h is lifted twice and S is the surrounding bound argument.
A representative of an orbit in either family gives a representative in
the other via h or its inverse. The pointwise transport equation identifies
the two sets and proves the family equality by extensionality, including
when the carrier is empty. The function graph on A of the image operation is injective
because every member of A is a subset of the source carrier. If two images
agree, a member on either side has an equal-image witness on the other.
Cancel h and apply extensionality. The graph's domain and image equations
then give the cardinality equality for the eligibility consumer.

### M4.3.3 — Coloring and eligibility transport

First establish the reusable clamped finite-coloring replacement noted above.
Transport by `k'(h x)=clamp(k(x))`. Face invariance and edge inequality follow
from the three value equations; reverse by h^-1. Prove colorability equivalence.
Then transport plainness, bridgelessness, node-orbit size, components and Euler
counts, yielding eligibility equivalence. Avoid a second proof of orbit counts.
Exit: eligibility and colorability consumers, not merely pointwise equations.

The finite replacement assigns `k_f=functionGraph(mapDarts(M), x ↦
toColor(graphApply(k,x)))`. The value challenge uses `X=(M,k)`, `Y=x`,
and dart membership as its only premise. It concludes
`toColor(graphApply(k_f,x))=toColor(graphApply(k,x))` by graph evaluation
and stability of an already clamped value. The consumer uses `X=M`, `Y=k`.
It proves that `k_f` is a finite function with domain `mapDarts(M)` and
that it colors M whenever k does. The normalized carrier is finite and closed
under the edge and face permutations. Evaluate the value theorem at x and
its two neighbors to transport both coloring clauses. The color input k is
unrestricted. Its only appearance under the graph body binder is lifted once.

The colorability challenge takes `X=(M,h)` with the validity guard from
M4.3.1 and concludes equality of `mapColorable(M)` and
`mapColorable(relabel(M,h))`. In each direction choose a source coloring
from the existential predicate and use its finite replacement `k_f`.
For destination map B take
`functionGraph(mapDarts(B), y ↦ graphApply(k_f,j(y)))` as the witness,
where j is h⁻¹ for transport to the relabeled map and h for the converse.
The graph body binds one destination dart. The inverse point law follows
by evaluating the forward law at h⁻¹(y) and canceling h on the image of
the source permutation. Carrier closure makes that cancellation valid.
These equations transfer the two color constraints at every destination
dart, including the vacuous case of an empty carrier.

The Euler consumer takes the same validity guard and concludes
`natCard(D')=natCard(D)` and `mapPlanar(M')=mapPlanar(M)`.
Use h itself for dart cardinality, the component-family theorem for
component counts, and the orbit-family theorem three times. Convert each
cardinality equality to the naturalized count by applying toNat. Then apply
congruence to the integer sums in the two Euler equations. This works even
when both maps are empty or disconnected.

The other geometric consumers each use the same validity guard and assert
equality of the corresponding map predicates. At x and h(x), the local
plainness tests agree by injectivity applied to x, e(x) and e(e(x)).
For bridgelessness, transport the face orbit at x as a set. Membership of
e(x) in that orbit agrees with membership of h(e(x)) in its image because
the orbit lies in the carrier and h is injective there. For precubicity,
restrict the carrier bijection to the node orbit and compare its cardinality
with the four-element ordinal. The reverse readback of h supplies a source
dart for every destination dart. Quantify these equivalences over the two
carriers, then combine the four map predicates in the eligibility theorem.

### M4.3.4 — Minimality and public wrappers

Minimality transfers because both maps have the same dart cardinality and
eligibility/colorability agree; its quantification over smaller maps is unchanged.
Package useful normalized-map wrappers without removing h's bijection premise.
Exit: minimality transport plus fresh/reuse verification of the chain. No new
per-graph work should be introduced by this global library.

The minimality challenge uses the validity guard and concludes
`minimal(M')=minimal(M)`. Under the final universal binder the compared
map is bound, and the size of M or M' is lifted. Apply congruence to
this threshold using the dart-count theorem. Combine the result with
eligibility and the negation of colorability. The normalized entry point
starts with arbitrary map data M and requires an injective h with
domain `mapDarts(M)`. It relabels `toFiniteMap(M)` and supplies its
validity and eligibility, colorability and minimality transport equations.
The right-hand predicates in this wrapper are evaluated on `toFiniteMap(M)`.

## M4.4 — Mirror and boundary order

### M4.4.1 — Native mirror equations and involution

For a valid plain map the native reflection is
`e*=e`, `n*=e n^-1 e`, `f*=f^-1` on the same D.
This differs from the reference's dart labeling. In particular
`f=n^-1 e` and `f^-1=e n`; do not reverse these compositions.
Define a total operation, prove its raw validity under plainness, its field
equations, and double-mirror equality on valid plain maps.

Reuse inverse permutations and conjugation. Prove triple-product equality
algebraically. Exit: a checked mirror map, not just three plausible functions.

The inverse-value challenge takes `X=M`, `Y=x` under raw validity and
`x∈D`. It gives `n⁻¹(x)=f(e(x))` from the product equation at x and
`f⁻¹(x)=e(n(x))` from that equation at n(x) and cancellation of n.
The raw mirror node-value challenge adds plainness and gives
`(e n⁻¹ e)(x)=e(f(x))`. Apply conjugation at e(x), then use e²=id
and the inverse-node equation at e(x).

For mirror validity the quantifier binds one dart x of D. Inverse and
conjugated permutations have exact domain and image D. The new product
reduces by the node-value equation to
`e(f(f⁻¹(e(x))))=e(e(x))=x`. The public field equations follow from
raw validity, and they give plainness since the edge and carrier agree.

For the involution, apply the node-value theorem to the mirrored map.
Its result is `n**(x)=e(f⁻¹(x))=e(e(n(x)))=n(x)`. Recover the graph
by function extensionality. The face graph is recovered by inverse
involution, and the edge and carrier are unchanged. The exact equality
is `mirror(mirror(M))=(D,(e,(n,f)))` for arbitrary valid plain M.
For a constructed record this is equality with M. For general raw M
the recovered record has the four original projections, which determine
the semantic map interfaces.

### M4.4.2 — Mirror properties and colorings

Inverse permutation has the same orbits; n* has node orbits transported by e.
The components coincide by closure under the generators and their inverses.
Derive planarity and eligibility with those facts. The **same** clamped k colors
the mirror: e is unchanged and face invariance reverses through f^-1.
Conclude colorability and minimality equivalence.
Exit: these equations are usable without unfolding mirror inside consumers.

The inverse-closure challenge uses `X=(D,p)`, `Y=S`, with D finite, p a
permutation of D, S a subset of D and S closed under p. Its conclusion is
closure under p⁻¹. The closed restriction of p onto S is surjective by
M4.2. A preimage witness within that restriction identifies p⁻¹(x) for
each x in S, by the inverse value law of p. Apply this in both directions
to the two orbits, then use leastness. Roots outside D give two empty orbits.
For the family equality, reuse the same dart representatives in both
directions. These results also support component closure under inverse
generators and the node and face orbit counts in the mirror Euler equation.

The coloring challenge uses `X=M`, `Y=k` under raw validity and plainness.
It compares `mapColoring(mirror(M),k)` with `mapColoring(M,k)`.
The arbitrary object k and its clamped values are the same on both sides.
In the forward direction use face invariance at f⁻¹(x) and
`f(f⁻¹(x))=x`. In the reverse direction use invariance at f(x) and
`f⁻¹(f(x))=x`. The edge clause is unchanged. The colorability consumer
chooses the same witness on the other side of the existential binder.

For component transport the closure challenge takes `X=M`, `Y=Ssubseteq D`
under the mirror guard. Edge closure is shared. The face closure transfers
by inverse closure on a finite subset. The new node is e after f, and the
old node is e after f⁻¹, so each node closure follows from the other map's
edge and face closure. This gives equality of the two closed-set predicates.
For `Y=x∈D`, apply component leastness in both directions. Family equality
then uses the same representative x and its equal component on either side.

The Euler challenge compares the mirror to M. The dart and edge counts
use their shared fields. The component and face counts use the two family
equations, and the node count uses relabeling by e of the inverse node
permutation. For the precubic predicate, the individual orbit size at
e(x) in the mirror agrees with that at x in M. Every target dart has this
form by plainness. For bridgelessness use equality of the face orbits at
the same dart and equality of the edge values. Combining these equations
with plainness gives eligibility, and the threshold of the minimality
quantifier is unchanged because the dart carrier is unchanged.

### M4.4.3 — Ring reversal and rerooting

Native mirror ring is `r*=map(e,reverse(r))`. Prove node-cycle/uniqueness
transport with explicit list indexing; then the face-orbit size/simplicity
properties needed by embeddability. Prove rotation invariance of the required
perimeter predicates and the trace rotation law, reusing the list and palette
libraries. Empty lists and singleton cases must be handled by the actual guard.
Exit: mirror/reroot interfaces used in M4.12b and M4.7. Do not prove all possible
dihedral list identities merely because they are available in the reference.

Both checkers accepted the mirror ring laws and the rotation laws for one
cyclic shift. M4.7 still needs to select a cut at a chosen dart. See
[the measurements](ContinuationHistory.md#m443-completed-2026-11-28).

For a natural length n, write R(i) for the existing reverse index and
S(i) for the cyclic successor used by `mapSimpleRing`. The arithmetic
challenges prove `R(R(i))=i` and `S(R(S(i)))=R(i)` on bounded indices.
The latter takes a list and an index to reuse the list's cyclic bound.
The partition law says `succ(i)+R(i)=n`. Involution follows by commuting
the two contributions and canceling the common successor. At an interior
index compare the partitions at i and succ(i), which gives
`succ(R(succ(i)))=R(i)` in the carrier. At the last index R(i)=0 and
`succ(R(0))=n`, so both cyclic steps use the wrap case. The empty list
has no bounded index and the singleton falls in the last-index case.

The reflected ring is a function graph on `listLength(toList(r))`. Its
entry at i is `e(r[R(i)])`, with both the edge and normalized ring lifted
into the graph body. The length and entry challenges have layouts
`X=M,Y=r` and `X=(M,r),Y=i`, respectively. The list graph shape law
gives validity and length. Reverse-index involution makes the index
reversal surjective, so the range is the e-image of the original dart range.
The unique perimeter predicate includes the carrier bound, injectivity of
the normalized ring, and the cyclic node equation. It is used independently
of the face-simple ring predicate.

For the local step theorem, `X=(M,r)`, `Y=i∈length(r)`. Its ring premise
requires the carrier bound and cyclic node equation. Put j=R(i) and
k=R(S(i)), so S(k)=j. The source cycle gives n(r[k])=r[j].
The inverse-node equation gives f(e(r[j]))=r[k]. Therefore the reflected
node, which acts as e after f, sends the reflected entry at i to the
reflected entry at S(i). The two conclusions are retained separately
for cycle transport and face-orbit transport. The universal node-cycle
consumer adds the reflected carrier bound. The unique perimeter consumer
uses injectivity of e, the original ring and reverse-index involution.
The face-orbit equation at a mirrored entry follows by first removing
the mirror from the face orbit, then moving one source face step.
The successor theorem only requires raw validity and dart membership.
The result identifies the mirrored face at i with the original face
at k=R(S(i)), so it gives arity transport and face-simple injectivity.

For face simplicity, equality of the two reflected face entries gives
equality of the original entries at k and k'. The source ring's face
graph is injective. From k=k', apply S to derive R(i)=R(i'), then apply
R once more to get i=i'. The arity proof chooses the index of a dart
in the mirrored range and compares its face cardinality with the
source entry at k. Its premises are node-cycle geometry and the
original arity bounds.

The band and kernel equations use `X=M,Y=r` with raw validity,
plainness and the node-ring predicate. The face at mirrored position i
equals the old face at K(i)=R(S(i)). Since S(K(i))=R(i), K is its own
inverse. Thus each original boundary face also occurs in the mirrored
band. The equal bands and common carrier yield equal kernels. This is
the kernel interface for transporting a reflected occurrence.

For cyclic rerooting the inverse index is B(i)=R(S(R(i))). Both
`S(B(i))=i` and `B(S(i))=i` follow from the bounded reversal equations.
They give the bijection of indices for a one-step rotation. The
rotated list reads position S(i) of the original list, and its
successor reads position S(S(i)). These are the two positions used
in both the node-cycle equation and the cyclic color difference.
The rotated range is equal to the original range. For node-cycle and
injectivity transport in either direction, use S or B to match positions
and the cyclic successors of those positions. This works for the list
entries and for their face-orbit graph. The quasicubic predicate uses
only the range of the ring. On a color word, rotation preserves the
range of colors, and the two pointwise trace expressions both take
the XOR of the entries at S(i) and S(S(i)).

## M4.12b — Reflected occurrence and exclusion

The exact native target is
`reflectionCheck(p,q) → (configurationExcluded(p) → configurationExcluded(q))`.
Read [reflection.c](../../definitions/four-color/reflection.c) and
[exclusion.c](../../definitions/four-color/exclusion.c). The check constrains
permutation lists and reversed ring only. It does not include structureCheck,
raw validity, contraction labels, or a successful occurrence.

### M4.12b.1 — Recover valid semantic reflection from the native check

Extract universal row equations from the existing conjunction folds once:
equal lengths/bounds, e'=e, e²=id, f' f=id, n' e n=e, and the ring equation.
Do not replay the concrete rows in a new proof algorithm.

The checked `embedding-patch-valid` law obtains a dart from the radius-two
witness. The law `embedding-dart-valid` rules out the empty map produced by
normalizing an invalid raw object. Combine raw validity and plainness of q
with the table equations. Source and target edge graphs agree by readback
on the common domain. Cancellation in the target face gives the inverse
face of q, and cancellation in its node gives the inverse node conjugated
by the common edge. Reverse the ring equation using the reverse index and
edge involutions.
Exit: the exact conditional reflection identities needed from an occurrence.

`reflection-patch` is checked and supplies both identities from one
embeddability premise. The ring identity uses `toList(p.ring)`; the
occurrence consumer must transport the ring predicates through normalization.

### M4.12b.2 — Transport an occurrence

Input: the reflection relation, an eligible ambient A, and an occurrence of q
in A through h. Output: an occurrence of p in mirror(A), with a proved witness.
Check each conjunct of preembedding/embeddability in
[embedding.c](../../definitions/four-color/embedding.c).

The checked ring theorem gives the same kernel in both orientations.
Off the ring, the reflected node orbit at e(x) has the original node
size at x. The reflected ring range is the edge image of the original
range, so off-ring cubicity transports by the edge involution.

Face orbits at every dart agree. Face adjacency therefore keeps the same
witness, as does an R-link with the unchanged edge. The radius center and
its intermediate hops stay in the same region. R-link connectivity starts
at `n(f(x))=e(x)`, by applying the map triple identity at e(x), so its
path witness can also stay fixed.

With the same carrier and edge, preembedding typing and central darts
agree. Face closure and orbit cardinalities agree by the face-orbit law.
The kernel is a union of faces, since its complement within the carrier
is the ring face band. For a kernel dart x, instantiate the old face
equation at `f^-1(x)`. The typed image and ambient face inverse law then
give `h(f^-1(x))=f_A^-1(h(x))`. This argument uses the same h for all five
clauses and needs no injectivity of h.
Exit: a checked occurrence-transport theorem with the actual witness formula.

The checked `embedding-mirror-occurrence` theorem gives this result
for any valid plain ambient map. An occurrence supplies its own ambient
raw validity through preembedding typing of the source radius witness.

### M4.12b.3 — Exclusion and native integration

Assume a minimal A with an occurrence of q. Mirror minimality and M4.12b.2
produce an occurrence of p in a minimal map, contradicting excluded(p).
Close the quantified pair (ambient,h), then the original implication.
Wire the ordinary theorem into the reflection family's `checker-soundness`
provider in [structure-proof.cpp](experiment/structure-proof.cpp); inspect the
family dispatch so another family's same local schema name is not replaced.

Extend the existing reflection regressions in
[test-four-color-structure-assembly.py](../../tests/test-four-color-structure-assembly.py):
valid mirrors, reversed direction, malformed row/ring witnesses, and missing
source exclusion. Update admission counts only when the actual provider is
replaced. Exit: both checkers pass, fixed inventory loses this admission, and
the native consumer statement/layout is unchanged. This closes M4.12.

`reflection-soundness` now provides the native implication. The assembly
suite accepts both fixture graphs with zero reflection admissions and
checks malformed and reversed requests. See
[the measurements](ContinuationHistory.md#m412b-reflected-occurrence-and-exclusion-2026-11-28).

## M4.9 — Conditional patch gluing

### M4.9.1 — Define the semantic patch relation and derive the seam

Inputs: maps Md, Mr, A; injections hd,hr of their carriers into A; boundaries
bd,br. Use a packed record with named projections, not repeated long tuples.
Follow the exact patch premises in [MapAudit.md](MapAudit.md#gluing-and-reflection):
bd simple edge-cycle, br unique node-cycle,
`map(hr,br)=reverse(map(hd,bd))`,
`image(hr)=(D_A−image(hd)) ∪ range(map(hd,bd))`, hd preserving node everywhere
and edge off bd, hr preserving edge everywhere and node off br.
Derive carrier cover, exact overlap, and face equations on and off the seam.
Exit: these are proved consequences of explicit premises; no assumed patch
extraction from a minimal counterexample.

`patch-cover-overlap`, both seam membership laws, `patch-seam`, and
the three face equations through `patch-mixed-face` are checked.
See [the verification record](ContinuationHistory.md#m491-seam-and-face-transport-2026-11-28).

The patch record is `(A,((Md,(hd,bd)),(Mr,(hr,br))))`. The disk cycle uses
the edge permutation and injectivity of its index-to-face-orbit graph.
Both boundary lists are interpreted through `toList`. The injections have
domain equal to their whole side carrier and image contained in the ambient
carrier. There is no plainness assumption on any of the three maps.

First show that the range of a mapped boundary is the image of its
original range under the injection, and that reversal preserves list range.
The disk boundary image B is contained in image(hd). The remainder image
equation then gives cover of the ambient darts and overlap exactly B.
Use injective image membership to turn these statements into seam tests on
either side. On the boundary, let x be disk entry i and y the remainder
entry matched to the disk successor. The reverse-index cyclic law gives
`hd(edge_d(x))=hr(y)` and `hd(x)=hr(node_r(y))`. Off the boundary each
comparison is false by closure of the boundary cycles and the seam tests.
This proves the equivalence of those equations for arbitrary typed x,y.

For a valid map, `node(face(x))=edge^-1(x)` on its carrier. Off the disk
boundary, edge commutation at the inverse edge and node commutation at the
face yield disk face commutation by ambient node cancellation. On the
remainder the same argument uses full edge commutation and requires the
remainder face of x to be off the boundary. Applying the ambient node to
the mixed face equation reduces it to the seam equivalence. The exact
mixed result is `hd(face_d(x))=face_A(hr(y))` iff `hd(x)=hr(face_r(y))`.

### M4.9.2 — Restrict and glue colorings

**Checked.** `patch-restrict-colorings` and `patch-glue-coloring` have
both passed fresh finitary construction, continuation, and saved-result
reuse with both checkers.

Prove restriction using the derived permutation equations. Construct the glued
finite coloring by cases on image(hd), with inverse injections selecting values;
overlap agreement makes the choice harmless. Prove all face/edge obligations,
separating seam darts once. Keep the seam-agreement hypothesis explicit.
Exit: a conditional semantic gluing theorem, with no trace interpreter.

For restriction to the disk, at a boundary dart x use its disk face orbit.
Within that orbit, the boundary meets only x by face simplicity. The set
of orbit darts with a different pulled-back color is off the seam.
Forward face commutation there makes that set closed under the face step.
If the successor of x had a different color, orbit leastness and equality
of the successor's orbit with x's would put x in the different-color set.
Disk edge separation then follows
from full node commutation and the two maps' face invariance, including on
the seam. On the remainder, the mixed face equation and disk face invariance
cover the case when the remainder face lands on its boundary.

For gluing, define the clamped finite graph on ambient darts using a
carrier-image test and inverse readback. Overlap agreement makes its
readback valid from either side. The ambient edge step comes from the
remainder by full edge commutation whenever that image contains the dart,
and from the disk otherwise. The disk case for face also stays off the
seam. In the remainder face case, if y's next face lies on the seam,
choose x with `hd(x)=hr(face_r(y))` and use the mixed face equation.
Disk face invariance, seam agreement and remainder face invariance then
give equal ambient colors at the step's endpoints.

### M4.9.3 — Trace interface

**Checked.** `patch-colorability` gives the conditional equivalence
between ambient colorability and the existence of two side colorings
with compatible traces. Both checkers accepted fresh, continuation and
reuse certificates. The exact trace condition is
`traceR = rotateOnce(reverse(traceD))`.

Use existing trace/palette laws to show that the seam condition follows from
`traceR=rotate1(reverse(traceD))` with the appropriate palette shift. Check the
orientation against `colorable_patch` in the reference, not a guessed reversal.
Package the theorem for M5/M6. Exit: the trace-based consumer and raw gluing
both pass fresh/reuse; the absent patch-construction theorem remains in M5/M6.

For a bounded index i the reversed trace uses the original edge with
start `R(S(i))`. Its two colors appear in the opposite order, so XOR
commutativity gives the right one-step rotation of the reversed trace.
Choose the uniform XOR shift that aligns the heads of the reversed disk
color word and the remainder color word. Equality of adjacent XORs then
propagates equality of colors through the whole word. Empty boundary lists
give an empty seam and need no head color.

## M4.5 — Coupled deletion

### M4.5.1 — Skip a permutation

**Checked.** The value, closure, left cancellation, permutation, inverse,
and surviving orbit laws passed both checkers, including singleton,
fixed-dart and bypass cases.

For p a permutation of finite D, z∈D, define on `D'=D\{z}`:
`skip(p,z)(x)=if p(x)=z then p(z) else p(x)`.
Build its function graph, prove carrier/inverse equations, and inverse equal
to skip(p^-1,z). Prove the surviving orbit equation
`O(skip(p,z),x)=O(p,x)\{z}` for x∈D'. Use leastness and closure/inverse laws.
Exit: permutation plus orbit equation; total behavior outside D' is not used
as a premise. Include singleton D and fixed/nonfixed z tests.

The local skip input is `(D,(p,z))` with a second argument x for a dart
reading. The function-graph reading only needs x∈D'. Carrier closure and
left cancellation by `skip(p^-1,z)` additionally need `permutationOn(D,p)`
and z∈D. If p(x)=z then p(z)≠z by injectivity and
`p^-1(p(z))=z`, so the inverse skip bypasses z and returns x. Otherwise
`p^-1(p(x))=x≠z` and the inverse skip reads x directly. Left cancellation
proves injectivity. Finite endomorphism surjectivity then gives the exact
image D', and inverse readback identifies the inverse graph pointwise.

For the orbit equation, the old orbit minus z is skip-closed by one or
two forward steps. Conversely, extend the new orbit by including z
exactly when p(z) is in the new orbit. This remains a subset of D and is
p-closed. A surviving point whose next value is z has skip value p(z),
which justifies including z. If z is included, its next value is already
in the new orbit. Old orbit leastness followed by taking out z gives the
opposite inclusion.

### M4.5.2 — WalkupE validity and pointwise equations

**Checked.** `map-walkup-e-edge-value`, `map-walkup-e-step` and
`map-walkup-e-valid` passed both checkers. The step law gives the
coupled inverse equation, carrier closure and triple product. The
validity law exposes all four normalized selectors of the raw record.

On D', skip n and f, but use this coupled edge function, in this branch order:

```
if e(z)=z:       e(x)
else if f(e(x))=z: e(z)
else if e(x)=z:  e(n(z))
else:           e(x)
```

Prove closure and the triple-product equation; finite injectivity/cancellation
then supplies the missing permutation facts. Read `skip_edgeK` in walkup.v
before coding case splits. Package exceptional and ordinary pointwise laws.
Never skip all three independently: even a three-dart example breaks validity.
Exit: constructed WalkupE is raw valid with D' as exact carrier.

For x∈D' put t=f(e(x)). If t=z, then x=n(z). When e(z)=z the
edge stays e(x), the face skip gives f(z), and n(f(z))=z forces the
node skip to return x. When e(z)≠z the edge becomes e(z), and
f(e(z))=n^-1(z)≠z since n(z)=x. The face then stays at n^-1(z)
and the node skip returns x. If t≠z and e(x)=z, injectivity gives
e(z)≠z and e(n(z))≠z. The new face of e(n(z)) bypasses z to f(z)=t.
The new node then returns n(f(z))=x. If t≠z and e(x)≠z,
every step is unchanged. This proves the triple product in the same
cases that prove edge closure.

The inverse equations also give a direct proof of the coupled formula.
At a surviving x, `skip(n^-1,z)(x)` is `f(e(z))` when `f(e(x))=z`,
and `f(e(x))` otherwise. Applying `skip(f^-1,z)` reads respectively
the edge of z or x, with a bypass to `e(n(z))` whenever that edge is
z. In the first case with e(z)=z, n(z)=x, so the bypass equals e(x).
In the second case, e(x)=z forces e(z)≠z by injectivity. Thus the
forward coupled formula equals the composition of the two inverse
skips. Their closure and inverse readbacks give edge closure and the
triple product. The existing `map-from-functions` theorem then
validates the constructed raw record on D'.

### M4.5.3 — Cyclic variants and surviving inclusions

**Checked.** `map-cycle-valid`, `map-cycle-orbits`, the three Walkup
validity and pointwise laws, and `delete-dart-carrier-size` passed both
checkers in continuation, fresh finitary construction and reuse.

Define WalkupN/F through cyclic permutation of (e,n,f), proving cyclic map
validity and its field/orbit correspondence first. Derive pointwise laws by
reuse of M4.5.2. Package the surviving inclusion, cardinal decrement, and
applicable unchanged-link facts. Exit: all three deletion interfaces available.
Keep Kempe's N-then-E separate from contraction's F-then-F.

Cycle once sends (e,n,f) to (n,f,e). The rotated product
`f(e(n(x)))=x` follows by evaluating the checked inverse-node equation
at n(x). Carrier and all three orbit descriptions then transport by
the field equations. WalkupN cycles once, applies WalkupE, and cycles
twice on the result. WalkupF cycles twice, applies WalkupE, and cycles
once on the result. The two unaffected graph fields in each case are
the ordinary skips of those fields. The coupled field uses the existing
four-branch pointwise equation on the rotated input.

For a finite carrier D and z∈D, D' is a finite subset of D. Reinsert
the singleton {z} to recover D, with z fresh for D'. Apply
`finite-insert` and the finite natural-cardinality equation to get
`successor(natCard(D'))=natCard(D)`. A surviving edge with neither
`e(x)=z` nor `f(e(x))=z` is unchanged in WalkupE, and the two skipped
fields are unchanged wherever their old targets survive. These facts
transport by the same field cycles.

## M4.6 — Orbit counts and Euler accounting

### M4.6.1 — Accounting contract gate and skipped orbit counts

**Checked.** `skip-orbit-family`, `skip-orbit-count` and
`map-walkup-e-skip-counts` passed both checkers in the finitary
fragment. Each skipped field loses exactly one orbit at a fixed
deleted dart.

Read `fcard_skip_edge`, `n_comp_glink_Walkup`, `Euler_lhs_WalkupE`,
`Euler_rhs_WalkupE`, and `even_genus_WalkupE` in walkup.v. Write a table of
degenerate, cross-edge, and component-splitting cases, translating the exact
reference predicates (`cross_edge`, `disconnected`, `n_comp_z`) to ours.
The expected accounting form is
`2*d + L(M')=L(M)+1`, `2*c + R(M')=R(M)+1`;
c,d are the translated correction quantities, **not assumed Boolean values**.
More explicitly, the reference uses:

- `cross := z ∈ O(e,n(z))` (equivalently n(z)∈O(e,z));
- `loop := e(z)=z or n(z)=z or f(z)=z`;
- `barb := e(z)=z and n(z)=z and f(z)=z`;
- `disconnected :=` more than one surviving component in the part of the
  original component of z; formally the reference's `z_comp` is the clink
  closure, in the deleted map, of surviving clink neighbors of z;
- `t(b) := if loop then 1+[barb] else [not b]`, where brackets are 0/1;
  `c=t(cross)` and `d=t(disconnected)`.

Prove the identification of `z_comp` with the surviving old component before
using the informal description. The reference proves
`not cross → not disconnected`; hence d≥c. If loop holds, c=d is 1 or 2.
Otherwise the feasible (cross,disconnected) pairs are (false,false),
(true,false), (true,true), giving (c,d)=(1,1),(0,1),(0,0).
Check this translation against the chosen component definitions before coding.

The reference's `clinkP` has successors n^-1(z) and f(z).
Use the union of the reduced components of those two successors,
with the component of a removed point empty, for `z_comp`. On a
finite subset, closure under n and f implies closure under their
inverses. Since e=f^-1 n^-1 on the carrier, this is equivalent to
closure under all three fields. Thus clink gives the same components
as the existing least closed carrier subsets. The surviving
n^-1(z) and n(z) are in the same new component by the node skip.
One can consequently use the surviving n(z) and f(z) as roots to
prove the identification with the old component minus z.

Write `K` for the component count, `E,N,F` for the three orbit counts,
`L=|D|+2K` and `R=E+N+F`. The reference gives the following cases.
Each change is new minus old. In the second row exactly one of e, n,
f fixes z, since the triple product makes any two fixed fields imply
the third.

| Case | Change in K | Change in R | Change in L | c | d |
|---|---:|---:|---:|---:|---:|
| All three fields fix z | −1 | −3 | −3 | 2 | 2 |
| Exactly one field fixes z | 0 | −1 | −1 | 1 | 1 |
| No fixed field, distinct old edge orbits, one affected new component | 0 | −1 | −1 | 1 | 1 |
| No fixed field, same old edge orbit, one affected new component | 0 | +1 | −1 | 0 | 1 |
| No fixed field, same old edge orbit, two affected new components | +1 | +1 | +1 | 0 | 0 |

With a fixed field, WalkupE's edge equals ordinary edge skip. When
no field fixes z, use the old edge skip p on D'. The two surviving
inputs a=e^-1(z)=n(f(z)) and b=n(z) are distinct. The coupled edge
swaps their two outputs p(a)=e(z) and p(b)=e(n(z)). The old edge
orbits of a and b before this swap coincide exactly when cross holds.
The two cases therefore reduce to a successor swap in a permutation.

Prove the easy skipped n/f orbit counts first: each loses one orbit exactly
when z is fixed. Use the orbit restriction equation and family bijections.
Exit: a reviewed exact case table and checked skipped-orbit count consumers.

For the generic count, map each old orbit A to A\{z}. Equal
nonempty images share a dart, so the orbit equality law gives
injectivity there. Both empty images must come from the singleton
{z}. The exact surviving orbit law supplies every new orbit by
one of its roots. The image is the new orbit family plus one
empty set precisely when p(z)=z. Use finite insertion of that
extra set to get the successor equation. New orbit-family
members are nonempty.

### M4.6.2 — Coupled edge and component count changes

Both checkers accepted `map-walkup-e-edge-count`,
`map-walkup-e-component-region`, `map-walkup-e-clink-region`, and
the component partition and cardinality laws. Counting the
partition gives K = succ(#U) and K' = #U + #A, where U is the
unchanged component family and A is the affected new component
family. The three affected counts 0, 1, 2 come from the surviving
seed classes. Count 2 implies a crossed edge with no fixed field.
The accounting gate is complete. Both checkers accepted
`map-walkup-e-dart-count`, `map-walkup-e-euler-left`, and
`map-walkup-e-euler-right`. They give the exact one-dart decrease,
`2*d + L'=L+1`, `2*c + R'=R+1`, and `c<=d`.

Prove unchanged orbits outside the affected region, then the affected-region
merge/split laws. Count by disjoint unions and explicit bijections; do not
enumerate all darts. Do the analogous component-region argument. The
reference's `same_cskip_edge`, `cskip_edge_merge`, and component-preimage proof
give the partition to use. Exit: the two accounting equations above, including
isolated darts and loops. Each case's hypotheses must be represented in the
kernel; a C decision about symbolic equality is not evidence.

For the successor swap, use the least forward-closed orbit of the
auxiliary step that agrees with p away from a,b and fixes both a and b.
Its roots p(a),p(b) give the two segments. Any forward orbit of a
function has comparable reachable points. Indeed
`O(y) = {y} union O(h(y))` on a closed carrier, and the set of
points comparable with a fixed reachable point is forward closed.
Hence a segment has at most one of the two absorbing endpoints. It
must have one, since otherwise it is p-closed and contains p(a) or
p(b), whose old orbit contains its cut dart. When the cuts are on
the same old orbit, the segment from p(a) ends at b. Ending at a
would make it p-closed and force b into it as well. The segment from
p(b) ends at a. These are the two new edge orbits, since the swapped
step closes each segment from its endpoint to its start. On distinct
old orbits, the segments end at their own cuts, and the swapped
step joins them into one. The unaffected old edge orbits are closed
under both steps and unchanged.

For components, the union of the new components at the surviving
n(z) and f(z) is contained in the old component of z. Adding z
back makes it closed under n and f. This proves the converse
inclusion by old component leastness. Other old components avoid z
and both skips act there as their original steps, so those components
are unchanged. If e(z)=z and either seed survives, the new node
links f(z) to n(z). A fixed node or face leaves at most one seed.
In the nondegenerate case with distinct old edge orbits the merge
puts a=n(f(z)) and b=n(z) in the same new component. The surviving
node step at f(z) reaches a, so both seeds are connected. This proves
that two affected new components imply cross.

### M4.6.3 — Euler inequality without a separation circularity

**Checked.** Both checkers accepted `map-euler-inequality` on
arbitrary valid finite maps. The proof uses the exact
`map-euler-empty` base and `map-walkup-e-euler-order` step.

Prove `R(M)≤L(M)` for every finite valid map by induction on #D using the
deletion accounting and d≥c. Write the integer defect as Δ=L−R. The exact
equations give `Δ(M)=Δ(M')+2*(d−c)`. Thus nonnegativity for the smaller map
implies nonnegativity for M. Empty carrier is the base.
The reference proves the stronger `even_genusP` by this induction, before
`planar_Jordan`. Prefer the weaker inequality if it suffices; if integer
nonnegativity cannot be recovered directly, formalize the even-defect argument.
Do not assume planar separation or M4.8 in this proof.
Exit: checked inequality on arbitrary finite maps, including nonplanar ones.

Use natural induction on the exact cardinal n, with predicate
`all M. (valid(M) && |D(M)| = n) -> R(M) <= L(M)`. A finite set
of cardinal zero is empty by strict cardinality of a proper finite
superset of the empty set. Empty carriers have empty orbit and
component families. At a successor cardinal the carrier is nonempty.
Choose a dart and use successor injectivity on the exact deletion
equation to supply the induction hypothesis. Add the inequalities
`R' <= L'` and `2*c <= 2*d`, substitute the two correction equations,
and cancel the common addition of one with integer order translation.

### M4.6.4 — Planarity preservation

**Checked.** Both checkers accepted `map-walkup-e-planar`,
`map-walkup-n-planar`, and `map-walkup-f-planar`.
`map-planarity-euler` connects the named Euler sides to the
existing planarity predicate. `map-cycle-planar` uses equality
of the component family and cyclic transport of orbit counts.

Combine Δ(M)=0, `Δ(M)=Δ(M')+2*(d−c)`, and nonnegativity of both summands to
prove Δ(M')=0, hence L(M')=R(M'). Derive N/F variants by cyclic
transport. This is where the reference's truncated-genus argument must be
translated, not merely renamed. Exit: the exact Euler-planarity theorem needed
by M4.7 and M4.8a, with no hidden connectedness/plainness hypothesis.

For the preservation step, `R=L` gives `2*c + R' = 2*d + L'`.
Since `2*c <= 2*d`, order translation gives
`2*c + L' <= 2*c + R'`, then `L' <= R'`. The universal Euler
inequality at the smaller map gives the reverse inequality. Cyclic
transport uses that permuting the three closure predicates preserves
their conjunction and permutes the three orbit-family summands.

## M4.7 — Perimeter reduction assuming a selected dart

### M4.7.1 — Contract and surviving perimeter

Input: valid planar plain M, unique node-cycle r, cubic off r, and z∈range(r)
with `f(z)=z` or `f(z)∉range(r)`. The coloring consumer may additionally supply
a coloring; use it to exclude fixed node darts when needed. Do not infer that
exclusion from plainness alone. Rotate so `rotate1(r)=[z,n(z)]++p1`.

The reference uses WalkupN(z), then WalkupE of the **original** e(z) in that
reduced map. Prove the composite inclusion's image is D\{z,e(z)}. The new
perimeter, viewed through that inclusion, is p1 when f(z)=z, otherwise
`[n(e(z)),f(z),n(z)]++p1`. Verify all these entries survive before indexing.
Exit: exact perimeter and carrier equations in both cases.

The paired deletion reuses the original dart objects. Its inclusion is the
identity on the twice-clipped carrier. Write e, n, f for the original
steps and e1, n1 for the steps after the first deletion. Plainness
gives e(e(z))=z and e(z)!=z, so e1(e(z))=e(z) by edge skip.
If x survives both deletions, e1(x)=e(x) and the fixed edge at
e(z) makes the coupled edge of the second deletion agree there.
For the node formula use the two explicit hypotheses n(z)!=z
and n(e(z))!=e(z). The first WalkupN changes a target e(z) to
n(z) and a target z to e(z). In the latter case injectivity gives
n(e(z))!=z, so the second skip replaces e(z) by n(e(z)).
In the former case n(z)!=e(z) follows from injectivity and x!=z.
Thus the final node replaces a target z by n(e(z)) and a target
e(z) by n(z). The other targets retain their values.

Both checkers accepted `map-paired-walkup-valid`,
`map-paired-walkup-size`, `map-paired-walkup-edge`,
`map-paired-walkup-node`, and `map-paired-walkup-plain`.
For rerooting, `listRotateBy(r,i)` iterates one-step rotation.
The checked list recurrences permit one step either before or
after the remaining rotations. Under a bounded index, induction
using the first-step recurrence identifies the new head with r[i].
The last-step recurrence preserves the range, perimeter and
quasicubic predicates. Use an actual image witness to pick i for z.
Both checkers accepted `ring-reroot-at`. It supplies an in-range
rotation index, a valid tail p1 and the exact two-head decomposition,
with perimeter, cubicity and range preserved.

For later coloring transport, on a valid plain map the face
condition is equivalent to k(x)=k(e(n(x))) on the carrier.
Use n(f(y))=e(y) and bijectivity of f. The proper edge condition
then excludes every fixed node, giving the two hypotheses
needed by the exact node formula.

### M4.7.2 — Geometric properties of the reduced map

Reuse deletion planarity, then prove plainness, unique node-cycle and cubicity
off the updated perimeter from the exceptional-dart equations. Do not add
face simplicity, connectedness or bridgelessness. Package strict size decrease.
Exit: the reduced map satisfies the hypotheses needed by the later Kempe
induction, under the actual premises of M4.7.1.

The perimeter range is the node orbit of its head. Closure follows
from the cyclic successor equation and bounded next index. For the
converse, `orbit-sequence-reachable` follows the exact nonwrapping
successor equations up to each listed position. If f(z)=z, then
e(z)=n(z). Remove the two opening entries. The old closing step
into z becomes a step to n(e(z)), which is the first remaining entry
when the tail is nonempty. A tail of length zero gives an empty
perimeter.

If f(z) is outside the old perimeter, it lies on a three-element
node orbit by cubicity. That orbit is `{f(z),e(z),n(e(z))}`
because n(f(z))=e(z). Its other two members are outside the old
perimeter too. After deleting e(z), prepend n(e(z)) and f(z)
before n(z) and the old tail. The two new opening steps are
n(e(z)) to f(z) and f(z) to n(z). The old closing step into z
goes to n(e(z)). When the tail is empty, n(z) itself makes the
closing step. The old tail adjacencies stay in the surviving
part of the original orbit in either case.

For cubicity, every surviving dart outside the new perimeter
lies outside the old node orbit of z and outside the old node
orbit of e(z). Its old node orbit is contained in the reduced
carrier and the new node step agrees on that orbit. Show equality
of the two orbits by closed-set leastness in both directions,
then transport the old size-three equation.

Both checkers accepted `map-paired-perimeter-vertices` and
`map-paired-perimeter-geometry`. The shared list facts are
`list-path-cons`, `list-cycle-path`, `list-last-or-cons`,
`list-last-or-member`, and `list-cons-injective`. The geometry uses
`map-node-perimeter-orbit`, `permutation-orbit-three`, and
`map-paired-walkup-node-orbit` for the two affected old orbits.

### M4.7.3 — Coloring lift and trace equations

Write C for the clamped input, K for the clamped reduced coloring, and
H for the paired Walkup. Use the equivalent node form
`C(e(n(x)))=C(x)` together with the edge inequality. For restriction the
same coloring object works on H. At a surviving x whose old node target
is z, apply the node form to x and e(z). When its old target is e(z),
apply the form to x and z. Every other surviving node target stays put.

For lifting choose `C(e(z))=K(e(n(e(z))))` and keep K on all survivors.
If `n(e(z))=z`, the node equality at e(z) is reflexive even though this
reduced lookup is outside the reduced carrier. In the fixed-face case set
`C(z)=d XOR C(e(z))`, where d is a normalized nonzero color. In the
external case set `C(z)=K(f(z))`; the reduced node equality at f(z)
identifies this with `K(e(n(z)))`. The two deleted darts form a single
edge. In the external case the old terminal dart l of the original
perimeter survives and `N_H(l)=n(e(z))`, so the reduced coloring gives
`K(l)=C(e(z))`. Distinct first two incoming deltas
`K(l) XOR K(n(e(z)))` and `K(n(e(z))) XOR K(f(z))` ensure a proper edge.
These entries are the final and first entries of the native forward trace.

The reference `invh_col_s` and `trace_r` use the incoming trace of the
list starting at z, which equals the native trace of its one-place right
rotation. In the fixed case its exact value is `[d,d] ++ incoming(p1)`.
When p1 is nonempty, its last color agrees with `C(e(z))` by the old
closing link and the node form. When p1 is empty the two previous
colors used in the cyclic trace are C(z) and C(e(z)). In the external
case the reduced incoming trace is `[a XOR b,b XOR c] ++ rest` with
`a=K(l)`, `b=K(n(e(z)))`, and `c=K(f(z))`. The original incoming trace
is `[a XOR c] ++ rest`. The remaining incoming differences start
with the adjacency from the dart colored c to n(z), followed by the
adjacencies into and along p1. This calculation also covers the empty tail.

Both checkers accepted `map-coloring-node`, `map-coloring-node-nonfixed`,
`map-paired-coloring-restrict`, the two `map-paired-coloring-lift-*` witnesses,
and the two `map-paired-trace-*` equations. `color-incoming-trace-forward`
connects the incoming equations to the native trace by one left rotation.
Exit: both conditional lift/trace theorems. M4.8b supplies the suitable dart.

## M4.8a — Finite separation

This is the least routine branch. A proof of continuous Jordan already in the
repository does not close it in the finitary fragment.

### M4.8a.1 — Path contracts and complete case plan

Read the definitions of `clink`, `Moebius_path`, `Jordan`, and ordered occurrence
`mem2`, then the whole reference `planar_Jordan` proof. Here
`clink(x,y)` means `x=n(y)` or `f(x)=y`. A forbidden path `[x]++p` is unique,
follows clink, and has the reference's ordered occurrence of
`n^-1(last(x,p))` and `n(x)` in p. Two independent membership facts are weaker.

Use inclusive order on actual bounded indices. On a list q, `ordered(q,a,b)`
means witnesses i,j in its length with i subset j and q[i]=a, q[j]=b.
An equal index witnesses the case a=b. This is MathComp's `mem2`, which
looks for b starting at the first occurrence of a.
[MathComp path library](https://math-comp.github.io/htmldoc_2_5_0/mathcomp.boot.path.html)

Write the nonempty path `[x,y,z,w] ++ p` with as many opening entries as
are available, `l` for its last dart, and `t` for the old node predecessor
of l. The order witness is `t ⪯ n(x)` in the tail after x. The empty-tail
case has no witnesses. A singleton tail `[y]` would give `t=n(x)=y` and
`l=y=n(t)`, contradicting injectivity of n at x and y. Every deletion
below uses its exact one-dart size law and preserves planarity. As the
surviving darts are the same objects, the displayed shortened lists are
already the lists in the smaller maps. Use their normalized ranges for
membership and injectivity.

| Branch condition | Deleted dart and shortened path | Node predecessor and ordered occurrence |
| --- | --- | --- |
| A dart u is outside the whole path | WalkupE(u), keep the whole path. Both endpoints of any old clink link survive, so the necessary step skips nothing. | t and n(x) are in the tail, while l and x survive. Both relevant node values stay. Thus the ordered witness stays. This forces the original path to cover the carrier. |
| `n(y)=x` | WalkupE(x), keep `[y,z] ++ p`. Existing links in this tail survive. | Since `l≠x`, t differs from y. The occurrence condition drops y and keeps t followed by n(x). The new `n(y)=n(x)` by skip, and the predecessor of l stays t. This forces `f(x)=y`. |
| `n(z)=y`, with `f(x)=y` | WalkupF(y), keep `[x,z] ++ p`. Here `f(e(y))=z`, the coupled-face exceptional target. It is absent from p by uniqueness, so links in `[z] ++ p` survive. The old face x→y becomes x→z. | If `t=y`, new `n(z)=n(y)=l` by skip, so take z as predecessor. If `t≠y`, keep t. The old n(x) differs from y by injectivity at x and z, so it stays. Dropping y keeps the order, or when `t=y` the new z is first and n(x) is in `[z] ++ p`. This forces `f(y)=z`. |
| `t≠y`, with `f(x)=y` and `f(y)=z` | WalkupE(y), keep `[x,z] ++ p`. The consecutive face links bypass y by skip. | The predecessor stays t. Dropping y when t differs from y keeps the order and implies n(x) differs from y. Thus the new n(x) is unchanged. This forces `t=y`. |
| `n(x)≠y`, with `t=y` | WalkupN(y), keep `[x,z] ++ p`. The exceptional node argument `f(y)=z` is absent from p, so links in `[z] ++ p` survive. Face skip gives x→z. | The coupled node sends z to `n(y)=l`, while n(x) is unchanged. The old order starts at y and puts n(x) in `[z] ++ p`; z as first dart witnesses the new order. This forces `n(x)=y`. |
| Only x,y,z remain | There is no further path shortening. Both n and f send x→y→z, hence must close the three-cycle by injectivity and the carrier coverage. The product relation makes e the same three-cycle. | The three orbit-family cardinalities and component cardinality are all one. The two Euler sides are 5 and 3, contradicting planarity. |
| `f(z)=w`, with an additional dart w | WalkupE(z), keep `[x,y,w] ++ p`. Face skip preserves x→y and bypasses z between y and w. | The new n(x)=y and n(y)=l both stay. The first tail index of y witnesses both occurrences. This forces `n(w)=z`. |
| `n(w)=z` | WalkupF(z), keep `[x,y,w] ++ p`. The coupled-face exceptional target is `f(e(z))=w`, absent after w. The face x→y survives and the face y→z becomes y→w. | As in the E branch, n(x)=y and n(y)=l survive, and the first tail index witnesses both occurrences. |

Maintain a single cardinal-induction consumer of these branches. Its local
hypothesis provides exclusion of `mapMoebiusPath` on any valid planar map of
smaller dart cardinality. Each shortening gives a concrete application of
one of the E/N/F size, validity, and planarity laws to that hypothesis.

Represent paths with existing finite lists. Record the exact orientation,
empty/singleton cases, and a branch table for the reference's deletion choices:
for each branch, chosen E/N/F deletion, shortened path, removed darts, ordered
occurrence preservation, and strictly smaller induction measure. This table is
the implementation gate. Do not claim this branch is ready merely because
Walkup planarity is available.

### M4.8a.2 — List/path surgery interfaces

Prove only the splitting, shortening, injection transport and ordered-occurrence
lemmas required by that table. Place general finite-list facts in the list
library. Prove clink transport under each relevant deletion with its precise
exception set (E/N/F differ). Exit: every branch names concrete path transport
getters, and no branch relies on informal removal of a duplicate.

### M4.8a.3 — Forbidden path reduction

Implement the table's branches as reusable semantic implications. Each takes
a forbidden path in M and produces one in an appropriate smaller planar map,
or contradicts a proved small-cardinality/endpoint fact. Use a single case
split lemma where several branches share it. Reference planar_Jordan's small
three-dart case uses Euler arithmetic, not induction on a nonexistent survivor.
Exit: a complete reduction theorem whose finite branch coverage is proved.

### M4.8a.4 — Cardinal induction

Apply natural strong induction on #D to M4.8a.3. Supply all smaller maps through
the same induction interface; do not prove independent E/N/F inductions.
Conclude that Euler-planar finite maps admit no forbidden path. Exit: fresh
finitary/reuse checking of the full separation consumer, with all prerequisites
ordinary proofs. Keep the unused reverse direction of `planarP` out of scope.

Both checkers accepted `map-planar-jordan`. Its `mapJordanBelow` hypothesis
at each size supplies all smaller valid planar maps to
`map-planar-jordan-step`. The latter uses `map-moebius-covers-if-minimal`,
`map-three-dart-nonplanar`, the three `map-walkup-*-clink-path` laws, and
the two coupled exceptional link equations. The finite path predicate takes
its head and tail as a pair, with an explicit list premise on the tail.

## M4.8b — Selection and final M4 integration

### M4.8b.1 — The required Euler-tree consequence

**Checked.** `map-perimeter-select` uses `map-planar-jordan` on the cyclic
map. It applies to any nonempty unique node perimeter of a valid plain
Euler-planar map.

Read reference `Euler_tree`: a chosen edge orbit meets the set defined there
by a clink loop or absence of cross_edge. Its proof selects paths simple in
face orbits, then builds a forbidden path if no such dart exists. Translate
only the consequence needed under cyclic permutation to select a perimeter
dart; decide explicitly whether the generic Euler_tree lemma reduces duplicate
work. Use finite orbit/list selection, not a new well-ordering infrastructure.

In this specialization the cyclic map H has edge s equal to the original
node permutation, node n equal to the original face permutation, and
face π equal to the original plain edge involution. If every original face
successor stays in the perimeter S, then π=S→S by `s(n(x))=π(x)` for
original dart x. Both π and n have no fixed points on S under the
negated selection hypothesis. The cyclic product identities in H give
`n(π(s(x)))=x` and `n(π(y))=s^-1(y)`.

Choose a nonwrapping segment starting at u and ending at v=π(u), with
the list L of entries after u up to v containing no whole π pair.
Take a last suffix of the original node-cycle word still containing a
pair, then the prefix of its tail ending at the mate of its head. Equivalently
use list structural induction to find such a suffix. The successor x=s(u)
is the first member of L and differs from v because n has no fixed point.
Let U be the range of L. Each old inverse edge step from U goes to U or u.

Expand L to a clink path Q by replacing each entry a before v by
`[π(a),a]` and replacing v by `[u]`. Cons induction verifies uniqueness,
the carrier bound, and the clink links `π(a)→a` and `a→π(s(a))`.
Q starts at b=π(x), ends at u=n(b), and b differs from u. Its range
also satisfies `v∉Q`, `b∉U`, and all darts of Q other than u have their
π mate in Q. The pairless premise on L supplies all three assertions.

Let C be the darts outside Q reached by an injective clink extension
of Q ending at that dart. Extending by a new dart appends it. Extending
to a dart already visited outside Q cuts at its existing occurrence
and retains the prefix Q. A backward-node link from a dart d in C to
an element y of Q would yield a forbidden path on the existing extension.
The root b cannot be y since n(b)=u differs from d. Any other y occurs no
later than u in the extension's tail, and u=n(b). This includes y=u,
where the ordered witness uses one index twice. Thus C is closed under
inverse node, and finite permutation closure gives closure under node.

The dart v=π(u) lies in C by the first forward-face extension of Q.
If d∈C and d≠v, its face successor π(d) is outside Q by involution and
the π-pair property. Consequently s^-1(d)=n(π(d)) lies in C. The set
`{u} ∪ U ∪ C` stays inside S and is closed under s^-1. At u use v∈C
and node closure. At v use the predecessor in U or u. At every other
point use its U or C law. The set contains u, so it contains the entire
edge orbit S. This contradicts b∈S, because b∈Q, b≠u, and b∉U.

The extension uses a bounded prefix with exact indexed values, snoc laws
for path and injectivity, and transport of ordered occurrence from a prefix.
`map-clink-extend` provides one existential tail for either a fresh append
or a cut at an earlier visit outside the original prefix.
`map-face-pair-seed-exists` finds a suffix whose head has its face mate in
the pairless tail. `map-face-pair-segment-exists` constructs the support U
and the clink path Q together. The support contract supplies the endpoint,
the range bound, and the predecessor law. The Q contract supplies its exact
terminal dart, its avoidance of v, and the mate relation of its entries.
Exit: the selection theorem follows from M4.8a's separation with its exact
hypotheses and the reference's ordered-path argument.

### M4.8b.2 — Perimeter specialization and integration gate

**Checked.** `map-perimeter-selected-reduction` supplies either the empty
perimeter case or a selected dart, its rotation index, and the rerooted
tail. The same witness gives the twice-clipped valid plain planar map,
the reduced perimeter and cubicity off that perimeter, the strict dart
count decrease, and restriction of the source coloring. The two M4.7
trace theorems remain available for the fixed and external cases.

In the cyclically permuted map, a nonempty unique node-cycle r of a planar
plain map is the required orbit. Derive
`exists z∈range(r). f(z)=z or f(z)∉range(r)`.
The intended Kempe consumer also assumes cubicity off r; do not require extra
connectedness, face simplicity or a coloring for the selection theorem unless
the formal argument actually needs it. Retain the empty perimeter base case
separately. Feed the witness into the conditional M4.7 results.

Exit: the selected-dart reduction consumer is checked and the M4.8 aggregate
closes. M5 still owns the Kempe closure/minimal-counterexample argument; M6
still owns patch extraction/contraction applications. Do not mark them complete.

## Reference and source navigation

The pinned source is `build/four-color/reference/`, revision
`c1d6b1cd5288bea4b067aac13cdde3c18dffe018`; hashes and retrieval instructions
are in [data/reference.sha256](data/reference.sha256) and
[data/NOTICE.md](data/NOTICE.md). Search by lemma name, not hard-coded line
number. The reference is a mathematical guide, never kernel evidence.

| Task | Reference anchors |
|---|---|
| Transport/mirror | hypermap.v: mirror, cnode_mirror, cface_mirror, gcomp_mirror; geometry.v: plain_mirror, precubic_mirror; coloring.v: coloring_mirror, minimal_counter_example_mirror |
| Gluing | patch.v: patch relation, face_d, face_r, colorable_patch; embed.v: embed_patch is later extraction, not a new M4.9 prerequisite |
| Deletion | walkup.v: skip, fconnect_skip, fcard_skip, skip_edgeK, WalkupE/N/F, same_cskip_edge, cskip_edge_merge |
| Euler | walkup.v: fcard_skip_edge, n_comp_glink_Walkup, Euler_lhs_WalkupE, Euler_rhs_WalkupE, even_genus_WalkupE; jordan.v: even_genusP |
| Perimeter | kempe.v: Kempe_map and its local invh_col_s; do not search for a separate kempe_map.v |
| Separation | hypermap.v: Moebius_path/Jordan; jordan.v: planar_Jordan, Euler_tree |

Useful discovery commands (search failure is not proof of absence):

```sh
python3 tools/proof-search.py conjugate --kind theorem
python3 tools/proof-search.py orbit --family four-color-finitary --kind theorem
rg -n 'conjugate|inverse|restrict' prover/sets/graphs.h
rg -n 'rotate|reverse|path|extensional' prover/lists
rg -n 'trace|palette' prover/four-color/{palette*,trace*,path-trace.c}
```

## Verification, costs, and handoff after each item

Locate the current theory rather than assuming an old retained dump exists:

```sh
python3 tools/proof-dev.py latest four-color-finitary
du -sh . build
```

After registering a new challenge, replace `NEW-CHALLENGE` and `STATE.umd`
below with the actual identifier and saved state (these are placeholders):

```sh
python3 tools/proof-dev.py four-color-finitary NEW-CHALLENGE \
  --state STATE.umd --fragment finitary --profile
python3 tools/proof-dev.py four-color-finitary NEW-CHALLENGE \
  --fragment finitary --mode verify --profile
```

The second command tests fresh construction and saved-result reuse as well as
continuation according to the runner's verify mode. Consult its help for state
selection if using an explicitly preloaded baseline. Keep output in the managed
`build/proof-dev` tree. Do not run the catalog's 633 coloring proofs for a global
lemma. Run the affected native regression only when replacing its provider.

Record generated calls, exported steps/bytes, generation time, and target versus
named preparation. Compare the same starting theory. Do not add overlapping
fresh totals or promise constant application cost before measuring it. A global
lemma can be more expensive to prepare if it avoids repeated work; no hidden
per-graph regeneration is acceptable. Fix runaway unfolding before raising a
budget. Use `--debug --profile` and named-builder diagnostics; native structural
diagnostics can be enabled with `MM4CT_PROFILE=1`.

Update Current.md with: exact completed consumer, checked report/state, next
item, and any unresolved contract. Add implemented builders to the obligation
DAG only under their actual metadata names. Contract-only aggregate nodes can
still make the plan tool say BLOCKED; that is not a failed proof of a separately
checked theorem. Never change a node to checked based only on its registration.

### Copyable assignment for Sol

> Read prover/four-color/Current.md and the next incomplete numbered item in
> prover/four-color/M4-Sol.md. Complete that item's consumer with ordinary
> finitary proofs. First inspect the named library interfaces and write the
> exact guarded statement and short argument; for a contract-gate item, finish
> that audit before coding. Preserve native consumers and their efficient
> layouts. Do not add assumptions or import universes. Do not modify kernel,
> implementations, axioms, or Mathematics.md. Verify through both checkers,
> fresh construction and reuse; measure generated/exported steps and bytes.
> Update Current.md with the checked result and exact next obligation. If the
> planned implication has a genuine gap, identify the precise missing premise
> or lemma, repair the plan without weakening the target, and distinguish that
> open work from completed proofs. Avoid unrelated optimization and large runs.

### Final completion checklist

- Reflected exclusion has the exact original native statement and a proved
  provider; malformed inputs do not bypass its semantic argument.
- Relabeling, mirror, gluing, Walkup, Euler accounting, separation and perimeter
  reduction have callable checked interfaces and no hidden admitted prerequisite.
- The appropriate native admission inventories and small regression suites are
  updated, including corrupt witnesses; existing dense/indexed consumers pass.
- M4.8 and M4.12 close through their constituent proofs. M5–M7 admissions remain
  listed explicitly. A full new multi-gigabyte certificate is not a prerequisite
  for this local milestone and must not be generated casually.
- Report the remaining hardest mathematical obligations honestly; helper counts,
  a passing host check, and a reference proof are not substitutes for completion.
